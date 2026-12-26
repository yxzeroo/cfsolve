//! Recognizes VM structure in script syntax: the dispatch class, constructor, opcode handlers,
//! helper functions, state fields, and program runner. [`super::session`] evaluates what this
//! module finds.

use std::ptr;

use anyhow::{Context, Result, bail, ensure};
use oxc::ast::AstKind;
use oxc::ast::ast::{
    ArrowFunctionExpression, AssignmentExpression, AssignmentTarget, BindingIdentifier,
    BindingPattern, CallExpression, Class, ClassElement, Expression, FormalParameters, Function,
    FunctionBody, IdentifierReference, MemberExpression, MethodDefinitionKind, NewExpression,
    Statement, SwitchStatement,
};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::{ScopeFlags, SymbolId};
use oxc::span::GetSpan;
use oxc::syntax::operator::AssignmentOperator;

use super::output::Position;
use super::{HashMap, convert};
use crate::candidates;
use crate::js::ast::{self, Binding, Script};

/// The VM as the program runner (see [`Runner`]) reveals it.
pub(super) struct Found<'a> {
    /// The function body declaring the class, the run function, and the handlers.
    pub body: &'a FunctionBody<'a>,
    pub class: &'a Class<'a>,
    /// The run function, called with a new machine, the entry position, and the cells.
    pub run: &'a Function<'a>,
    /// Where the runner starts a program.
    pub entry: Position,
}

/// Finds the VM from its one program runner: the class the runner constructs, the run function
/// it starts, and the function body declaring both.
pub(super) fn find<'a>(script: Script<'a>) -> Result<Found<'a>> {
    let runner = candidates::exactly_one(runners(script), "program runner")?;
    let functions = functions(&runner.body.statements);
    let pc = convert::position(runner.pc).context("the runner starts at no program position")?;
    let key = convert::byte(runner.key).context("the runner starts with no dispatch key")?;
    Ok(Found {
        body: runner.body,
        class: runner.class,
        run: unwrapped(script, &functions, runner.run),
        entry: Position::new(pc, key),
    })
}

/// Follows functions that only pass their parameters on, such as one that swaps the current
/// machine around the call: `function enter(m, pc, key, cells) { ... return run(m, pc, key,
/// cells); ... }`.
fn unwrapped<'a>(
    script: Script<'a>,
    functions: &HashMap<SymbolId, &'a Function<'a>>,
    mut function: &'a Function<'a>,
) -> &'a Function<'a> {
    // Each step moves to another function, so more steps than functions would be a cycle.
    for _ in 0..functions.len() {
        let Some(parameters) = parameters(&function.params) else {
            break;
        };
        let mut calls = Calls::of(script, function);
        calls.retain(|call| {
            call.arguments.len() == parameters.len()
                && call
                    .arguments
                    .iter()
                    .zip(&parameters)
                    .all(|(argument, parameter)| {
                        let argument = ast::argument_expression(argument);
                        script.refers_to(argument, parameter.symbol_id())
                    })
        });
        let [call] = calls[..] else {
            break;
        };
        let Some(&inner) = callee(script, call).and_then(|symbol| functions.get(&symbol)) else {
            break;
        };
        function = inner;
    }
    function
}

/// The binding `call` calls by name.
fn callee(script: Script<'_>, call: &CallExpression<'_>) -> Option<SymbolId> {
    match call.callee.without_parentheses() {
        Expression::Identifier(name) => script.symbol(name),
        _ => None,
    }
}

/// The calls a function contains, including those in nested functions, in source order.
struct Calls<'a> {
    script: Script<'a>,
    found: Vec<&'a CallExpression<'a>>,
}

impl<'a> Calls<'a> {
    fn of(script: Script<'a>, function: &'a Function<'a>) -> Vec<&'a CallExpression<'a>> {
        let mut calls = Self {
            script,
            found: Vec::new(),
        };
        calls.visit_function(function, ScopeFlags::Function);
        calls.found
    }
}

impl<'a> Visit<'a> for Calls<'a> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        self.found
            .push(self.script.lend(call, AstKind::as_call_expression));
        walk::walk_call_expression(self, call);
    }
}

/// A step of the code that runs before the VM's scope is entered.
#[derive(Clone, Copy)]
pub(crate) enum Prelude<'a> {
    Statement(&'a Statement<'a>),
    /// Binds a parameter of an enclosing function that is called where it is written, as in
    /// `(function(parameter) { ... })(argument)`.
    Parameter(&'a BindingIdentifier<'a>, &'a Expression<'a>),
}

/// Collects what runs before the VM's scope is entered, both at script level and in each
/// enclosing function: at each level, the function's parameters, then the statements before the
/// one containing `body`.
pub(super) fn prelude<'a>(script: Script<'a>, body: &'a FunctionBody<'a>) -> Vec<Prelude<'a>> {
    let mut enclosing: Vec<(Option<&'a Function<'a>>, &'a [Statement<'a>])> = script
        .nodes
        .ancestor_kinds(body.node_id.get())
        .filter_map(|kind| match kind {
            AstKind::Function(function) => Some((function, function.body.as_deref()?)),
            _ => None,
        })
        .filter(|(_, enclosing)| !ptr::eq(*enclosing, body))
        .map(|(function, enclosing)| (Some(function), &enclosing.statements[..]))
        .collect();
    enclosing.push((None, &script.program.body));
    let mut prelude = Vec::new();
    for (function, statements) in enclosing.into_iter().rev() {
        prelude.extend(function.into_iter().flat_map(|function| {
            called_in_place(script, function)
                .into_iter()
                .flat_map(|call| call.arguments.iter().enumerate())
                .filter_map(|(index, argument)| {
                    let parameter = parameter(&function.params, index)?;
                    Some(Prelude::Parameter(parameter, argument.as_expression()?))
                })
        }));
        let Some(index) = statements
            .iter()
            .position(|statement| statement.span().contains_inclusive(body.span))
        else {
            break;
        };
        prelude.extend(statements[..index].iter().map(Prelude::Statement));
    }
    prelude
}

/// The call of a function expression that is called where it is written.
fn called_in_place<'a>(
    script: Script<'a>,
    function: &'a Function<'a>,
) -> Option<&'a CallExpression<'a>> {
    let mut ancestors = script.nodes.ancestor_kinds(function.node_id.get());
    let call = ancestors.find(|kind| !matches!(kind, AstKind::ParenthesizedExpression(_)))?;
    let AstKind::CallExpression(call) = call else {
        return None;
    };
    matches!(call.callee.without_parentheses(),
        Expression::FunctionExpression(callee) if ptr::eq(&**callee, function))
    .then_some(call)
}

/// Functions declared beside the class: handlers and their helpers.
pub(super) fn functions<'a>(
    statements: &'a [Statement<'a>],
) -> HashMap<SymbolId, &'a Function<'a>> {
    statements
        .iter()
        .filter_map(|statement| match statement {
            Statement::FunctionDeclaration(function) => {
                Some((function.id.as_ref()?.symbol_id(), &**function))
            }
            _ => None,
        })
        .collect()
}

/// Every parameter, if each is a plain identifier: no pattern, default, or rest.
pub(super) fn parameters<'a>(
    parameters: &'a FormalParameters<'a>,
) -> Option<Vec<&'a BindingIdentifier<'a>>> {
    if parameters.rest.is_some() {
        return None;
    }
    (0..parameters.items.len())
        .map(|index| parameter(parameters, index))
        .collect()
}

/// The parameter at `index`, if it is a plain identifier.
pub(super) fn parameter<'a>(
    parameters: &'a FormalParameters<'a>,
    index: usize,
) -> Option<&'a BindingIdentifier<'a>> {
    let parameter = parameters.items.get(index)?;
    match &parameter.pattern {
        BindingPattern::BindingIdentifier(name) if parameter.initializer.is_none() => Some(name),
        _ => None,
    }
}

/// Every parameter with its default value, if each is a plain identifier: no pattern or rest.
pub(super) fn defaulted_parameters<'a>(
    parameters: &'a FormalParameters<'a>,
) -> Option<Vec<(&'a BindingIdentifier<'a>, Option<&'a Expression<'a>>)>> {
    if parameters.rest.is_some() {
        return None;
    }
    parameters
        .items
        .iter()
        .map(|parameter| match &parameter.pattern {
            BindingPattern::BindingIdentifier(name) => {
                Some((&**name, parameter.initializer.as_deref()))
            }
            _ => None,
        })
        .collect()
}

/// The number of parameters, including a rest parameter.
pub(super) fn parameter_count(parameters: &FormalParameters<'_>) -> usize {
    parameters.items.len() + usize::from(parameters.rest.is_some())
}

/// The constructor's statements.
pub(super) fn constructor<'a>(class: &'a Class<'a>) -> Result<&'a [Statement<'a>]> {
    class
        .body
        .body
        .iter()
        .find_map(|element| match element {
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                Some(&method.value.body.as_deref()?.statements[..])
            }
            _ => None,
        })
        .context("the VM class has no constructor")
}

/// What a local of the run function holds.
#[derive(Clone)]
enum Source {
    Parameter(usize),
    /// `<machine>.<name>`.
    Field(String),
    /// Register read as `<read>(<registers>, <index>)`. Both the register file and index come
    /// from fields.
    Register {
        registers: String,
        index: String,
        read: SymbolId,
    },
}

/// Register layout and state setup recovered from the run function.
pub(super) struct RunFunction<'ast> {
    /// Field containing the register file. Fields on that file identify the program counter and
    /// dispatch key registers.
    pub registers: String,
    /// Fields containing the cells and program register indices.
    pub cells: String,
    pub program: String,
    pub accessors: Accessors<'ast>,
    pub dispatch: DispatchLoop<'ast>,
}

/// An opcode's handler, called with the machine.
#[derive(Clone, Copy)]
pub(crate) enum Handler<'ast> {
    Function(&'ast Function<'ast>),
    /// `(machine) => { ... }`, which handlers that read no `this` or `arguments` can use.
    Arrow(&'ast ArrowFunctionExpression<'ast>),
    /// The statements of a case in the dispatch loop, which takes the machine first.
    Case {
        dispatch: &'ast Function<'ast>,
        statements: &'ast [Statement<'ast>],
    },
}

/// The register file's reader, `read(registers, index)`, and writer,
/// `write(registers, index, value)`, which the run function calls.
#[derive(Clone, Copy)]
pub(crate) struct Accessors<'ast> {
    pub read: &'ast Function<'ast>,
    pub write: &'ast Function<'ast>,
}

/// Dispatch function declared beside the class and called by the run function with the machine.
/// Both dispatch loops dispatch the same handlers.
pub(crate) struct DispatchLoop<'ast> {
    pub function: &'ast Function<'ast>,
    /// Argument values passed by the run function, in parameter order.
    pub arguments: Vec<Argument>,
}

/// Argument passed from the run function to a dispatch loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Argument {
    Machine,
    Registers,
    Program,
    Other,
}

impl DispatchLoop<'_> {
    /// The parameter receiving the machine.
    fn machine(&self) -> Option<SymbolId> {
        let position = self
            .arguments
            .iter()
            .position(|argument| *argument == Argument::Machine)?;
        Some(parameter(&self.function.params, position)?.symbol_id())
    }
}

/// The locals of the run function and what they hold.
struct Locals<'a> {
    script: Script<'a>,
    /// The parameter receiving the machine.
    machine: SymbolId,
    sources: HashMap<Binding<'a>, Source>,
}

/// Tracks assignments in `run(machine, pc, key, cells)`, including copies of register fields and
/// indices, program counter and key setup, storing the cells argument in its register, reading
/// the program register, and calling dispatch loops. An unsupported assignment clears the known
/// value of its local.
pub(super) fn run_function<'a>(
    script: Script<'a>,
    functions: &HashMap<SymbolId, &'a Function<'a>>,
    run: &'a Function<'a>,
) -> Result<RunFunction<'a>> {
    let body = run
        .body
        .as_deref()
        .context("the run function has no body")?;
    let machine = parameter(&run.params, 0)
        .context("the run function takes no machine")?
        .symbol_id();
    let sources = (1..run.params.items.len())
        .filter_map(|index| {
            let name = parameter(&run.params, index)?;
            Some((Binding::Symbol(name.symbol_id()), Source::Parameter(index)))
        })
        .collect();
    let mut locals = Locals {
        script,
        machine,
        sources,
    };
    let mut cells = None;
    let mut loaded = Vec::new();
    for statement in &body.statements {
        let Statement::ExpressionStatement(statement) = statement else {
            continue;
        };
        let expressions: Vec<&Expression<'a>> = match &statement.expression {
            Expression::SequenceExpression(sequence) => sequence.expressions.iter().collect(),
            expression => vec![expression],
        };
        for expression in expressions {
            if let Some((write, arguments)) = locals.call(expression)
                && let [
                    Some(Source::Field(registers)),
                    Some(Source::Field(index)),
                    Some(Source::Parameter(3)),
                ] = &arguments[..]
            {
                cells = Some((registers.clone(), index.clone(), write));
                continue;
            }
            let Expression::AssignmentExpression(assignment) = expression else {
                continue;
            };
            let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left else {
                continue;
            };
            let value = match assignment.operator {
                AssignmentOperator::Assign => locals.source(&assignment.right),
                _ => None,
            };
            if let Some(Source::Register {
                registers,
                index,
                read,
            }) = &value
            {
                loaded.push((registers.clone(), index.clone(), *read));
            }
            let binding = script.binding(name);
            match value {
                Some(value) => locals.sources.insert(binding, value),
                None => locals.sources.remove(&binding),
            };
        }
    }
    let (registers, cells, write) =
        cells.context("the run function writes its cells argument to no register")?;
    loaded.retain(|(file, index, _)| *file == registers && *index != cells);
    loaded.sort();
    loaded.dedup();
    let [(_, program, read)] = &loaded[..] else {
        bail!(
            "the run function loads {} registers besides its arguments",
            loaded.len()
        );
    };
    let program = program.clone();
    let declared = |symbol: SymbolId, what: &str| {
        functions
            .get(&symbol)
            .copied()
            .with_context(|| format!("the register {what} is not declared beside the VM class"))
    };
    let accessors = Accessors {
        read: declared(*read, "reader")?,
        write: declared(write, "writer")?,
    };
    let mut calls = DispatchCall {
        script,
        functions,
        machine,
        found: None,
    };
    calls.visit_function_body(body);
    let (function, call) = calls
        .found
        .context("the run function calls no dispatch loop with the machine")?;
    let arguments = call
        .arguments
        .iter()
        .map(|argument| match ast::argument_expression(argument) {
            Expression::Identifier(name) if script.symbol(name) == Some(machine) => {
                Argument::Machine
            }
            Expression::Identifier(name) => match locals.sources.get(&script.binding(name)) {
                Some(Source::Field(field)) if *field == registers => Argument::Registers,
                Some(Source::Register { index, .. }) if *index == program => Argument::Program,
                _ => Argument::Other,
            },
            _ => Argument::Other,
        })
        .collect();
    Ok(RunFunction {
        registers,
        cells,
        program,
        accessors,
        dispatch: DispatchLoop {
            function,
            arguments,
        },
    })
}

/// Finds the first call in the run function whose first argument is the machine and whose target
/// calls handlers.
struct DispatchCall<'functions, 'a> {
    script: Script<'a>,
    functions: &'functions HashMap<SymbolId, &'a Function<'a>>,
    machine: SymbolId,
    found: Option<(&'a Function<'a>, &'a CallExpression<'a>)>,
}

impl<'a> Visit<'a> for DispatchCall<'_, 'a> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if self.found.is_none()
            && call.arguments.first().is_some_and(|first| {
                self.script
                    .refers_to(ast::argument_expression(first), self.machine)
            })
            && let Expression::Identifier(callee) = &call.callee
            && let Some(symbol) = self.script.symbol(callee)
            && let Some(&function) = self.functions.get(&symbol)
            && dispatched(function).is_some()
        {
            self.found = Some((
                function,
                self.script.lend(call, AstKind::as_call_expression),
            ));
        }
        walk::walk_call_expression(self, call);
    }
}

impl<'a> Locals<'a> {
    /// Resolves `<callee>(<arguments>)` for a callee the script declares, including the values
    /// of the arguments.
    fn call(&self, expression: &Expression<'a>) -> Option<(SymbolId, Vec<Option<Source>>)> {
        let (callee, arguments) = ast::direct_call(expression)?;
        let arguments = arguments
            .iter()
            .map(|argument| self.source(ast::argument_expression(argument)))
            .collect();
        Some((self.script.symbol(callee)?, arguments))
    }

    fn source(&self, expression: &Expression<'a>) -> Option<Source> {
        match expression {
            Expression::Identifier(name) => self.sources.get(&self.script.binding(name)).cloned(),
            Expression::ParenthesizedExpression(paren) => self.source(&paren.expression),
            Expression::CallExpression(_) => {
                let (read, arguments) = self.call(expression)?;
                let [Some(Source::Field(registers)), Some(Source::Field(index))] = &arguments[..]
                else {
                    return None;
                };
                Some(Source::Register {
                    registers: registers.clone(),
                    index: index.clone(),
                    read,
                })
            }
            expression => {
                let member = expression.as_member_expression()?;
                let field = ast::member_str(member)?;
                self.script
                    .refers_to(member.object(), self.machine)
                    .then(|| Source::Field(field.to_owned()))
            }
        }
    }
}

/// The field `this.<field>` reads.
pub(super) fn this_field<'a>(expression: &Expression<'a>) -> Option<&'a str> {
    let member = expression.as_member_expression()?;
    match member.object() {
        Expression::ThisExpression(_) => ast::member_str(member),
        _ => None,
    }
}

/// Finds the string decryption function the register reader `read(registers, index)` calls as
/// `decrypt(registers.<values>[index])`, or with a local holding that value.
pub(super) fn record_decoder<'a>(script: Script<'a>, read: &'a Function<'a>) -> Option<SymbolId> {
    /// Matches `<decoder>(<registers>.<values>[<index>])`.
    struct Decoders<'a> {
        script: Script<'a>,
        registers: SymbolId,
        index: SymbolId,
        /// Locals assigned `<registers>.<values>[<index>]`.
        values: Vec<Binding<'a>>,
        found: Vec<Binding<'a>>,
    }

    impl<'a> Decoders<'a> {
        /// Whether `expression` is `<registers>.<values>[<index>]`.
        fn is_value(&self, expression: &Expression<'a>) -> bool {
            let Some(MemberExpression::ComputedMemberExpression(member)) =
                expression.as_member_expression()
            else {
                return false;
            };
            self.script.refers_to(&member.expression, self.index)
                && member
                    .object
                    .as_member_expression()
                    .is_some_and(|values| self.script.refers_to(values.object(), self.registers))
        }
    }

    impl<'a> Visit<'a> for Decoders<'a> {
        fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
            if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left
                && self.is_value(&assignment.right)
            {
                self.values.push(self.script.binding(name));
            }
            walk::walk_assignment_expression(self, assignment);
        }

        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            if let Expression::Identifier(callee) = &call.callee
                && let [argument] = &call.arguments[..]
                && let argument = ast::argument_expression(argument)
                && (self.is_value(argument)
                    || argument
                        .get_identifier_reference()
                        .is_some_and(|name| self.values.contains(&self.script.binding(name))))
            {
                self.found.push(self.script.binding(callee));
            }
            walk::walk_call_expression(self, call);
        }
    }

    let mut decoders = Decoders {
        script,
        registers: parameter(&read.params, 0)?.symbol_id(),
        index: parameter(&read.params, 1)?.symbol_id(),
        values: Vec::new(),
        found: Vec::new(),
    };
    decoders.visit_function(read, ScopeFlags::Function);
    let [Binding::Symbol(decoder)] = decoders.found[..] else {
        return None;
    };
    Some(decoder)
}

/// Extracts each opcode's handler from the dispatch loop: from the array it indexes with the opcode,
/// `table = [<handler>, ...]`, where a handler is a function or names one declared beside the
/// class, or from the cases of its switch. Opcodes the build does not use share a function that
/// only throws; those are left out.
pub(super) fn handlers<'a>(
    script: Script<'a>,
    statements: &'a [Statement<'a>],
    functions: &HashMap<SymbolId, &'a Function<'a>>,
    dispatch: &DispatchLoop<'a>,
) -> Result<HashMap<u8, Handler<'a>>> {
    let dispatched = dispatched(dispatch.function).context("the dispatch loop calls no handler")?;
    let machine = dispatch
        .machine()
        .context("the dispatch loop takes no machine")?;
    match dispatched.handlers {
        Handlers::Table {
            table, argument, ..
        } => {
            ensure!(
                script.refers_to(argument, machine),
                "the dispatch loop does not pass its handlers only the machine"
            );
            table_handlers(script, statements, functions, table)
        }
        Handlers::Cases(switch) => {
            ensure!(
                dispatch.arguments.first() == Some(&Argument::Machine),
                "the dispatch loop does not take the machine first"
            );
            case_handlers(script, functions, dispatch.function, switch, machine)
        }
    }
}

fn table_handlers<'a>(
    script: Script<'a>,
    statements: &'a [Statement<'a>],
    functions: &HashMap<SymbolId, &'a Function<'a>>,
    table: &IdentifierReference<'a>,
) -> Result<HashMap<u8, Handler<'a>>> {
    let table = script.binding(table);
    let tables = statements.iter().filter_map(|statement| match statement {
        Statement::ExpressionStatement(statement) => match &statement.expression {
            Expression::AssignmentExpression(assignment)
                if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left
                    && script.binding(name) == table
                    && let Expression::ArrayExpression(table) = &assignment.right =>
            {
                Some(&**table)
            }
            _ => None,
        },
        _ => None,
    });
    let table = candidates::exactly_one(tables, "handler table")?;
    let mut handlers = HashMap::default();
    for (opcode, element) in table.elements.iter().enumerate() {
        let opcode = u8::try_from(opcode).context("the handler table has over 256 entries")?;
        let function = match element.as_expression() {
            Some(Expression::FunctionExpression(function)) => &**function,
            Some(Expression::ArrowFunctionExpression(arrow)) => {
                handlers.insert(opcode, Handler::Arrow(arrow));
                continue;
            }
            Some(Expression::Identifier(name)) => script
                .symbol(name)
                .and_then(|symbol| functions.get(&symbol).copied())
                .with_context(|| format!("no handler function {}", name.name))?,
            _ => bail!("handler {opcode} is not a function"),
        };
        if !only_throws(function) {
            handlers.insert(opcode, Handler::Function(function));
        }
    }
    Ok(handlers)
}

/// Reads `case <opcode>: <statements> break;`. A case that only calls a declared function with
/// the machine is that function.
fn case_handlers<'a>(
    script: Script<'a>,
    functions: &HashMap<SymbolId, &'a Function<'a>>,
    dispatch: &'a Function<'a>,
    switch: &'a SwitchStatement<'a>,
    machine: SymbolId,
) -> Result<HashMap<u8, Handler<'a>>> {
    let mut handlers = HashMap::default();
    for case in &switch.cases {
        let Some(test) = &case.test else { continue };
        let Expression::NumericLiteral(opcode) = test else {
            bail!("a dispatch case is not a number");
        };
        let opcode = convert::byte(opcode.value).context("a dispatch case is not an opcode")?;
        let statements = match &case.consequent[..] {
            [statements @ .., Statement::BreakStatement(jump)] if jump.label.is_none() => {
                statements
            }
            _ => bail!("dispatch case {opcode} does not end with a break"),
        };
        let called = match statements {
            [Statement::ExpressionStatement(statement)] => match &statement.expression {
                Expression::CallExpression(call)
                    if matches!(&call.arguments[..], [argument]
                        if script.refers_to(ast::argument_expression(argument), machine)) =>
                {
                    callee(script, call).and_then(|symbol| functions.get(&symbol).copied())
                }
                _ => None,
            },
            _ => None,
        };
        let handler = match called {
            Some(function) => Handler::Function(function),
            None => Handler::Case {
                dispatch,
                statements,
            },
        };
        let previous = handlers.insert(opcode, handler);
        ensure!(previous.is_none(), "opcode {opcode} has two dispatch cases");
    }
    Ok(handlers)
}

/// The numbers of the sandbox's operations that create array and object literals:
/// `sandbox[<number>] = function() { return create(<kind>); }`, with kind 0 for arrays, which
/// have a `length`, and 1 for objects. Returns each number with whether it creates an array.
pub(super) fn sandbox_literals(script: Script<'_>) -> HashMap<u32, bool> {
    script
        .nodes
        .iter()
        .filter_map(|node| {
            let assignment = node.kind().as_assignment_expression()?;
            let AssignmentTarget::ComputedMemberExpression(target) = &assignment.left else {
                return None;
            };
            let number = convert::position(ast::number(&target.expression)?)?;
            let Expression::FunctionExpression(function) = &assignment.right else {
                return None;
            };
            if parameter_count(&function.params) != 0 {
                return None;
            }
            let [Statement::ReturnStatement(returned)] = &function.body.as_deref()?.statements[..]
            else {
                return None;
            };
            let (_, [kind]) = ast::direct_call(returned.argument.as_ref()?)? else {
                return None;
            };
            match ast::number(ast::argument_expression(kind))? {
                0.0 => Some((number, true)),
                1.0 => Some((number, false)),
                _ => None,
            }
        })
        .collect()
}

/// Whether calling `function` can only throw.
fn only_throws(function: &Function<'_>) -> bool {
    function
        .body
        .as_deref()
        .is_some_and(|body| matches!(&body.statements[..], [Statement::ThrowStatement(_)]))
}

/// How a dispatch loop runs the handler of the opcode it decoded.
pub(super) struct Dispatched<'a> {
    /// The loop's statements before it, which decode the opcode and try the fast path.
    pub before: &'a [Statement<'a>],
    pub opcode: &'a Expression<'a>,
    pub handlers: Handlers<'a>,
}

pub(super) enum Handlers<'a> {
    /// `(0, <table>[<opcode>])(<argument>);`
    Table {
        call: &'a CallExpression<'a>,
        table: &'a IdentifierReference<'a>,
        argument: &'a Expression<'a>,
    },
    /// `switch (<opcode>) { case <number>: ... }`
    Cases(&'a SwitchStatement<'a>),
}

/// Finds the last handler call or switch in a `while` loop directly in the body of `function`.
pub(super) fn dispatched<'a>(function: &'a Function<'a>) -> Option<Dispatched<'a>> {
    let body = function.body.as_deref()?;
    body.statements.iter().find_map(|statement| {
        let Statement::WhileStatement(looping) = statement else {
            return None;
        };
        let Statement::BlockStatement(block) = &looping.body else {
            return None;
        };
        let (index, (opcode, handlers)) = block
            .body
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, statement)| Some((index, handler_call(statement)?)))?;
        Some(Dispatched {
            before: &block.body[..index],
            opcode,
            handlers,
        })
    })
}

fn handler_call<'a>(statement: &'a Statement<'a>) -> Option<(&'a Expression<'a>, Handlers<'a>)> {
    let statement = match statement {
        Statement::SwitchStatement(switch) => {
            return Some((&switch.discriminant, Handlers::Cases(switch)));
        }
        Statement::ExpressionStatement(statement) => statement,
        _ => return None,
    };
    let Expression::CallExpression(call) = &statement.expression else {
        return None;
    };
    let callee = match call.callee.without_parentheses() {
        Expression::SequenceExpression(sequence) => sequence.expressions.last()?,
        callee => callee,
    };
    let Expression::ComputedMemberExpression(handler) = callee else {
        return None;
    };
    let (Expression::Identifier(table), [argument]) = (&handler.object, &call.arguments[..]) else {
        return None;
    };
    let argument = ast::argument_expression(argument);
    let handlers = Handlers::Table {
        call,
        table,
        argument,
    };
    Some((&handler.expression, handlers))
}

/// The program runner, found from the one place that constructs the VM class and starts it:
///
/// ```js
/// <global>.<name> = (function(...) {
///     class Machine { ... }
///     function run(machine, pc, key, cells) { ... }
///     function launch(program, ...) {
///         machine = new Machine(program, ...);
///         ... run(machine, 0, 13, cells) ...
///     }
///     return function(program, ...) { return launch(program, ...); };
/// })(...);
/// ```
///
/// The launching function can also be the installed one itself.
struct Runner<'ast> {
    /// The global property the runner is installed under. The name is random.
    name: &'ast str,
    /// The function body declaring the class and the run function.
    body: &'ast FunctionBody<'ast>,
    run: &'ast Function<'ast>,
    class: &'ast Class<'ast>,
    /// Initial program counter from the source.
    pc: f64,
    /// Initial dispatch key from the source.
    key: f64,
}

impl<'ast> Runner<'ast> {
    fn constructing(
        script: Script<'ast>,
        machine: &'ast NewExpression<'ast>,
    ) -> impl Iterator<Item = Self> + use<'ast> {
        let found = || {
            let (AstKind::Class(class), AstKind::FunctionBody(body)) =
                declaration(script, machine.callee.get_identifier_reference()?)?
            else {
                return None;
            };
            let mut functions = script
                .nodes
                .ancestor_kinds(machine.node_id.get())
                .filter_map(|kind| kind.as_function());
            let launch = functions.next()?;
            let name =
                script
                    .nodes
                    .ancestor_kinds(launch.node_id.get())
                    .find_map(|kind| match kind {
                        AstKind::AssignmentExpression(assignment) => {
                            let target = assignment.left.as_member_expression()?;
                            (!matches!(target.object(), Expression::Super(_)))
                                .then(|| ast::member_str(target))?
                        }
                        _ => None,
                    })?;
            Some((class, body, launch, name))
        };
        found()
            .into_iter()
            .flat_map(move |(class, body, launch, name)| {
                Calls::of(script, launch)
                    .into_iter()
                    .filter_map(move |call| {
                        let [_, pc, key, _] = &call.arguments[..] else {
                            return None;
                        };
                        let (Expression::NumericLiteral(pc), Expression::NumericLiteral(key)) =
                            (ast::argument_expression(pc), ast::argument_expression(key))
                        else {
                            return None;
                        };
                        let callee = call.callee.get_identifier_reference()?;
                        let (AstKind::Function(run), AstKind::FunctionBody(beside)) =
                            declaration(script, callee)?
                        else {
                            return None;
                        };
                        ptr::eq(body, beside).then_some(Self {
                            name,
                            body,
                            run,
                            class,
                            pc: pc.value,
                            key: key.value,
                        })
                    })
            })
    }
}

/// The declaration of `reference` and its parent.
fn declaration<'a>(
    script: Script<'a>,
    reference: &IdentifierReference<'_>,
) -> Option<(AstKind<'a>, AstKind<'a>)> {
    let node = script.scoping.symbol_declaration(script.symbol(reference)?);
    Some((script.nodes.kind(node), script.nodes.parent_kind(node)))
}

/// Every program runner the script installs.
fn runners<'a>(script: Script<'a>) -> impl Iterator<Item = Runner<'a>> {
    script
        .nodes
        .iter()
        .filter_map(|node| node.kind().as_new_expression())
        .flat_map(move |machine| Runner::constructing(script, machine))
}

/// Returns the installed program runner's name if exactly one exists (see [`Runner`]).
pub(crate) fn runner_name(script: Script<'_>) -> Option<String> {
    let runner = candidates::exactly_one(runners(script), "program runner").ok()?;
    Some(runner.name.to_owned())
}

/// Whether `call` calls the runner `name` installs, as `name(...)` or `<global>.name(...)`.
pub(crate) fn calls_runner(call: &CallExpression<'_>, name: &str) -> bool {
    match call.callee.without_parentheses() {
        Expression::Identifier(callee) => callee.name == name,
        callee => callee.as_member_expression().is_some_and(|member| {
            !matches!(member.object(), Expression::Super(_))
                && ast::member_str(member) == Some(name)
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::ast::ParsedScript;

    fn entry_of(source: &str) -> Result<Position> {
        let parsed = ParsedScript::parse("t", source).expect("test script must parse");
        find(parsed.script()).map(|found| found.entry)
    }

    #[test]
    fn finds_the_entry_past_leftover_declarations() {
        let vm = |runner: &str| {
            format!(
                "function f(O) {{ class M {{}} function run(m, pc, key, cells) {{}} O.vlJM8 = function(p) {{ {runner} }}; }}"
            )
        };
        for runner in [
            "return run(new M(p), 0, 238, []);",
            "var a; var b, c; return run(new M(p), 0, 238, []);",
            "var a = g(); return run(new M(p), 0, 238, []);",
        ] {
            let source = vm(runner);
            assert_eq!(
                entry_of(&source).expect("expected a VM entry"),
                Position::new(0, 238),
                "{source}"
            );
        }
        assert!(
            entry_of(&vm("return run(new M(p), 0);")).is_err(),
            "a call without an entry is not the entry"
        );
        let source = "function f(O) { class M {} O.vlJM8 = function(p) { return run(new M(p), 0, 238, []); }; } function run(m, pc, key, cells) {}";
        assert!(
            entry_of(source).is_err(),
            "the run function is declared beside the class"
        );
    }

    #[test]
    fn names_the_runner_its_callers_call() {
        let parsed = ParsedScript::parse(
            "t",
            "(function () { class M {} function run(m, pc, key, cells) {} \
             O.vlJM8 = function(p) { return run(new M(p), 0, 238, []); }; \
             O.other = function(p) { return run(M(p), 0, 238, []); }; })(); \
             O.vlJM8('a'); vlJM8('b');",
        )
        .expect("test script must parse");
        let script = parsed.script();
        let name = runner_name(script).expect("expected a runner");
        assert_eq!(name, "vlJM8");
        let calls: Vec<&CallExpression<'_>> = script
            .program
            .body
            .iter()
            .filter_map(|statement| match statement {
                Statement::ExpressionStatement(statement) => match &statement.expression {
                    Expression::CallExpression(call) if !call.arguments.is_empty() => Some(&**call),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        assert_eq!(calls.len(), 2);
        assert!(calls.iter().all(|call| calls_runner(call, &name)));
    }
}
