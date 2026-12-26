//! Reconstructs `new Error()` stacks from the original script: the checkbox click's, the stack
//! probe's, and the challenge page's render call.
//!
//! The chain runs from the listener through the VM's runner and run function to the opcode
//! handler that constructs the error. Some builds use the runner directly as listener; others
//! add an arity-specific wrapper. Forwarders, helper-object methods, and selector-based
//! `Reflect.apply` helpers add their own frames. Recovery decodes only the string table,
//! preserving original positions and method keys.
//!
//! V8 names frames by call form, such as `Class.handler` or `HTMLInputElement.<anonymous>`, and
//! uses callee positions. JavaScriptCore names them by definition, leaving many methods
//! anonymous, uses the opening argument parenthesis, and includes native `Reflect.construct`
//! frames. The script is sloppy code, so JavaScriptCore does not eliminate tail calls.

mod callback;

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::thread::JoinHandle;

use anyhow::{Context, Result, bail};
use oxc::ast::AstKind;
use oxc::ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, ArrowFunctionExpression,
    AssignmentExpression, AssignmentTarget, BindingPattern, CallExpression, Class,
    ComputedMemberExpression, Expression, FormalParameter, Function, MemberExpression,
    MethodDefinition, NewExpression, ObjectExpression, ObjectProperty, ObjectPropertyKind,
    PropertyKind, Statement, SwitchStatement, ThrowStatement, VariableDeclarator,
};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::SymbolId;
use oxc::span::{GetSpan, Span};
use oxc::syntax::operator::{AssignmentOperator, BinaryOperator, UnaryOperator};
use oxc::syntax::scope::ScopeFlags;
use serde::{Deserialize, Serialize};

use super::syntax::{
    assigned_member, is_optional_call, member, plain_parameter, walk_method, walk_property,
};
use crate::deep_stack;
use crate::deobfuscate::{self, Deobfuscated};
use crate::engine::{self, Engine, Lines, StackFrame, V8_STACK_LIMIT};
use crate::js;
use crate::js::ast::{self, Binding, ParsedScript};
use crate::vm::Entered;

/// Where each call of a deobfuscated script is in the original, whose positions stacks report.
/// Deobfuscation preserves spans.
#[derive(Clone, Default)]
pub struct OriginalCalls {
    /// The decoded program, with the source it was decoded from, shared so that clones stay cheap.
    decoded: Option<Arc<Decoding>>,
    /// The deobfuscated script, and the original position of each of its calls, in the order a
    /// visitor reaches them.
    restored: Option<Arc<str>>,
    calls: Vec<Span>,
}

/// A script being decoded on its own thread. Only stacks need it, which are rebuilt later.
struct Decoding {
    thread: Mutex<Option<JoinHandle<Result<ParsedScript>>>>,
    script: OnceLock<Option<ParsedScript>>,
}

impl Decoding {
    fn start(source: String) -> Result<Self> {
        let thread = deep_stack::spawn("decoding", move || deobfuscate::decode(source))?;
        Ok(Self {
            thread: Mutex::new(Some(thread)),
            script: OnceLock::new(),
        })
    }

    /// Waits for the decoded script. Returns nothing if decoding it failed.
    fn script(&self) -> Option<&ParsedScript> {
        let decoded = self.script.get_or_init(|| {
            let mut thread = self.thread.lock().unwrap_or_else(PoisonError::into_inner);
            thread.take()?.join().ok()?.ok()
        });
        decoded.as_ref()
    }
}

/// Deobfuscates `source` and records the original positions of its calls.
pub fn deobfuscate_with_calls(source: String) -> Result<(Deobfuscated, OriginalCalls)> {
    let decoding = Decoding::start(source.clone())?;
    let (deobfuscated, calls) = deobfuscate::deobfuscate_reading(source, |program| {
        let mut calls = callback::CallSpans::default();
        calls.visit_program(program);
        calls.0
    })?;
    let original_calls = OriginalCalls {
        decoded: Some(Arc::new(decoding)),
        restored: Some(deobfuscated.text.as_str().into()),
        calls,
    };
    Ok((deobfuscated, original_calls))
}

/// Engine-specific function name and call position, measured from the script start in
/// zero-based lines and UTF-16 columns.
#[derive(Debug, Serialize)]
pub struct Frame {
    pub function: String,
    pub line: u32,
    pub column: u32,
}

/// The frames of a recovered stack, innermost first.
#[derive(Debug, Serialize)]
pub struct Geometry {
    /// Frame names and positions in V8 format.
    pub frames: Vec<Frame>,
    #[serde(skip)]
    pub jsc_frames: Vec<Frame>,
    /// Whether error construction uses `Reflect.construct`, which adds a JavaScriptCore frame.
    #[serde(skip)]
    pub reflected: bool,
}

/// Where the iframe script starts in its document, in zero-based lines and UTF-16 columns: the
/// origin of every frame's position.
pub struct ScriptPosition {
    pub url: String,
    pub line: u32,
    pub column: u32,
}

impl Geometry {
    /// Formats the stack of an `Error` created in the innermost frame for `engine`.
    #[must_use]
    pub fn format(&self, origin: &ScriptPosition, engine: Engine) -> String {
        let stack = engine.error_stack(self.placed(origin, engine));
        if engine == Engine::WebKit && self.reflected {
            return format!("construct@[native code]\n{stack}");
        }
        stack
    }

    /// The frames for `engine` in the script at `origin`, with one-based positions. Applies the
    /// script's column offset only on its first line.
    pub(crate) fn placed<'a>(
        &'a self,
        origin: &'a ScriptPosition,
        engine: Engine,
    ) -> impl Iterator<Item = StackFrame<'a>> {
        let frames = match engine {
            Engine::Chromium => &self.frames,
            Engine::WebKit => &self.jsc_frames,
        };
        frames.iter().map(|frame| {
            let column = frame.column + if frame.line == 0 { origin.column } else { 0 };
            StackFrame {
                function: &frame.function,
                url: &origin.url,
                line: (origin.line + frame.line + 1) as usize,
                column: (column + 1) as usize,
            }
        })
    }

    /// Returns frames adjusted for a script that starts `lines` lines into the source used for
    /// recovery.
    #[must_use]
    pub(crate) fn rebased(mut self, lines: u32) -> Self {
        let frames = self.frames.iter_mut().chain(&mut self.jsc_frames);
        for frame in frames {
            frame.line = frame.line.saturating_sub(lines);
        }
        self
    }
}

/// A VM function's method call: its opcode and its argument count.
#[derive(Clone, Copy, Debug)]
pub struct MethodCall {
    pub opcode: u8,
    pub passed: usize,
}

/// Call path to `new Error()` in the stack probe. The probe function calls a closure that
/// constructs the error.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
pub struct ProbeCalls {
    /// The opcode that constructs `new Error()`.
    pub construct: u8,
}

/// The callback that last resumed the VM before the stack probe, whose listener is the probe's
/// outermost frame. Chrome and Safari captures show both; a Worker message is more common.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resumption {
    /// A timer, whose callback receives no arguments. V8 leaves its listener anonymous.
    Timer,
    /// A Worker's message event, which passes the event. V8 names the listener by its
    /// receiver, `Worker.<anonymous>`.
    WorkerMessage,
}

/// Recovers the frames of the click handler's `new Error()`, which the opcode `construct` makes.
/// `guarded` tells whether the handler registers an exception handler.
pub fn recover(
    source: &str,
    original_calls: &OriginalCalls,
    construct: u8,
    guarded: bool,
) -> Result<Geometry> {
    placed(source, original_calls, |js| {
        let script = Script::new(js);
        let reached = callback::reach(
            &script,
            original_calls,
            callback::Instruction::closure(construct, guarded),
        )?;
        let handler = &reached.handler;
        let mut chain = script.construction(&handler.body, &handler.name)?;
        chain.frames.extend(reached.frames);
        let listener = reached
            .listener
            .context("the stack ends at a listener that was not found")?;
        chain
            .frames
            .extend(listener.frames(Name::anonymous("HTMLInputElement.<anonymous>".to_owned())));
        chain.frames.truncate(V8_STACK_LIMIT);
        Ok(chain)
    })
}

/// Recovers frames for the stack probe, run after `resumed`. The VM executes closures in its
/// dispatch loop without JavaScript calls, so frames stop at the listener that resumed it. V8
/// retains only the innermost ten frames.
pub fn recover_probe(
    source: &str,
    original_calls: &OriginalCalls,
    calls: ProbeCalls,
    resumed: Resumption,
) -> Result<Geometry> {
    placed(source, original_calls, |js| {
        let script = Script::new(js);
        // The probe registers an exception handler, so its instructions dispatch from the
        // guarded loop.
        let reached = callback::reach(
            &script,
            original_calls,
            callback::Instruction::closure(calls.construct, true),
        )?;
        let handler = &reached.handler;
        let mut chain = script.construction(&handler.body, &handler.name)?;
        chain.frames.extend(reached.frames);
        if chain.frames.len() < V8_STACK_LIMIT {
            let name = match resumed {
                Resumption::Timer => "",
                Resumption::WorkerMessage => "Worker.<anonymous>",
            };
            let listener = reached
                .listener
                .context("the stack ends at a listener that was not found")?;
            chain
                .frames
                .extend(listener.frames(Name::anonymous(name.to_owned())));
        }
        chain.frames.truncate(V8_STACK_LIMIT);
        Ok(chain)
    })
}

/// Recovers the frames outside a page's method that a returned program calls while it starts, from
/// the `apply` trap of the proxy through which the machine calls it. V8 keeps ten frames, of which
/// the method's own come first.
pub fn recover_program_call(
    source: &str,
    original_calls: &OriginalCalls,
    call: MethodCall,
) -> Result<Geometry> {
    placed(source, original_calls, |js| {
        let script = Script::new(js);
        let reached = callback::reach(
            &script,
            original_calls,
            callback::Instruction {
                opcode: call.opcode,
                entered: Entered::Start,
                // The program renders under its own exception handler.
                guarded: true,
                passed: Some(call.passed),
            },
        )?;
        let mut frames = reached.method;
        frames.extend(reached.frames);
        frames.truncate(V8_STACK_LIMIT);
        Ok(Chain {
            frames,
            reflected: false,
        })
    })
}

fn placed(
    source: &str,
    original_calls: &OriginalCalls,
    recover: impl for<'a> FnOnce(ast::Script<'a>) -> Result<Chain>,
) -> Result<Geometry> {
    // Reuse the program decoded for `original_calls` if it comes from the same source.
    let decoded = original_calls.decoded.as_ref();
    let Chain { frames, reflected } = match decoded.and_then(|decoding| decoding.script()) {
        Some(decoded) if decoded.script().source == source => recover(decoded.script())?,
        _ => recover(deobfuscate::decode(source.to_owned())?.script())?,
    };
    let frame = |function: String, at: u32| -> Result<Frame> {
        let prefix = source
            .get(..at as usize)
            .context("invalid source byte offset")?;
        let (line, column) = engine::line_and_column(prefix, Lines::Script);
        Ok(Frame {
            function,
            line,
            column,
        })
    };
    let mut geometry = Geometry {
        frames: Vec::new(),
        jsc_frames: Vec::new(),
        reflected,
    };
    for Call { name, site } in frames {
        geometry.frames.push(frame(name.v8, site.v8)?);
        geometry.jsc_frames.push(frame(name.jsc, site.jsc)?);
    }
    Ok(geometry)
}

/// Calls recovered from the innermost frame outward.
struct Chain {
    frames: Vec<Call>,
    /// Whether the error is built with `Reflect.construct`, which adds a JavaScriptCore frame.
    reflected: bool,
}

/// A function as each engine names its frame.
#[derive(Clone, Debug)]
struct Name {
    v8: String,
    jsc: String,
}

impl Name {
    fn same(name: String) -> Self {
        Self {
            v8: name.clone(),
            jsc: name,
        }
    }

    /// A function named by its call form in V8 and left anonymous in JavaScriptCore.
    fn anonymous(v8: String) -> Self {
        Self {
            v8,
            jsc: String::new(),
        }
    }
}

/// A call site's byte offset for each engine: see [`call_position`] and
/// [`arguments_position`].
#[derive(Clone, Copy, Debug)]
struct Site {
    v8: u32,
    jsc: u32,
}

impl Site {
    fn new(call: &CallExpression<'_>) -> Self {
        Self {
            v8: call_position(call),
            jsc: arguments_position(call),
        }
    }
}

#[derive(Clone, Debug)]
struct Call {
    name: Name,
    site: Site,
}

/// A function that call resolution identifies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Callee<'a> {
    /// A function or value held by a binding, or by a global.
    Binding(Binding<'a>),
    /// An original function extracted from a merged function, indexed into
    /// [`Appliers::originals`].
    Original(usize),
}

/// A function's parameters and statements. An original function extracted from a merged
/// function has the merged function's parameters after the selector and its case's statements.
#[derive(Clone, Copy)]
struct Body<'a> {
    parameters: &'a [FormalParameter<'a>],
    /// Whether a rest parameter follows `parameters`.
    rest: bool,
    /// Whether the body starts with a directive prologue, which no statement pattern accepts.
    prologue: bool,
    /// The statements, in two parts so that an original function can join its case block to the
    /// statements after it.
    head: &'a [Statement<'a>],
    tail: &'a [Statement<'a>],
}

impl<'a> Body<'a> {
    fn of(function: &'a Function<'a>) -> Self {
        let (prologue, head) = match &function.body {
            Some(body) => (!body.directives.is_empty(), &body.statements[..]),
            None => (false, &[][..]),
        };
        Self {
            parameters: &function.params.items,
            rest: function.params.rest.is_some(),
            prologue,
            head,
            tail: &[],
        }
    }

    /// The body of an arrow function. One that is an expression has no statements.
    fn of_arrow(function: &'a ArrowFunctionExpression<'a>) -> Self {
        let body = function.body.as_function_body();
        Self {
            parameters: &function.params.items,
            rest: function.params.rest.is_some(),
            prologue: body.is_some_and(|body| !body.directives.is_empty()),
            head: body.map_or(&[], |body| &body.statements),
            tail: &[],
        }
    }

    fn statements(&self) -> impl DoubleEndedIterator<Item = &'a Statement<'a>> + Clone + use<'a> {
        self.head.iter().chain(self.tail)
    }

    /// The statements of a body without a directive prologue.
    fn plain_statements(
        &self,
    ) -> Option<impl DoubleEndedIterator<Item = &'a Statement<'a>> + Clone + use<'a>> {
        (!self.prologue).then(|| self.statements())
    }

    /// The only statement after leading local declarations without initializers.
    fn only_statement(&self) -> Option<&'a Statement<'a>> {
        let mut rest = self.plain_statements()?.skip_while(|statement| {
            matches!(statement, Statement::VariableDeclaration(declaration)
                if !declaration.kind.is_using()
                    && declaration.declarations.iter().all(|declarator| declarator.init.is_none()))
        });
        let only = rest.next()?;
        rest.next().is_none().then_some(only)
    }

    /// The bindings of the parameters, if they are all plain names.
    fn parameters(&self) -> Option<Vec<SymbolId>> {
        if self.rest {
            return None;
        }
        self.parameters.iter().map(plain_parameter).collect()
    }

    fn visit(&self, visitor: &mut impl Visit<'a>) {
        for statement in self.statements() {
            visitor.visit_statement(statement);
        }
    }
}

/// Matches `(function(c) { return function(a, b) { return c(a, b); }; })(object.construct)` and
/// returns the frame of the anonymous closure, which both engines leave unnamed. The closure
/// passes its parameters on in order. `constructs` tells which other expressions read
/// `Reflect.construct`.
fn wrapped_construct<'a>(
    js: ast::Script<'a>,
    value: &'a Expression<'a>,
    constructs: impl Fn(&Expression<'a>) -> bool,
) -> Option<Call> {
    let Expression::CallExpression(outer) = value else {
        return None;
    };
    let [argument] = outer.arguments.as_slice() else {
        return None;
    };
    let argument = argument.as_expression()?.without_parentheses();
    if member(argument).and_then(ast::member_str) != Some("construct") && !constructs(argument) {
        return None;
    }
    let Expression::FunctionExpression(factory) = outer.callee.without_parentheses() else {
        return None;
    };
    let factory = Body::of(factory);
    let [held] = factory.parameters()?[..] else {
        return None;
    };
    let Statement::ReturnStatement(returned) = factory.only_statement()? else {
        return None;
    };
    let Expression::FunctionExpression(closure) = returned.argument.as_ref()?.without_parentheses()
    else {
        return None;
    };
    let closure = Body::of(closure);
    let parameters = closure.parameters()?;
    let Statement::ReturnStatement(returned) = closure.only_statement()? else {
        return None;
    };
    let Expression::CallExpression(call) = returned.argument.as_ref()?.without_parentheses() else {
        return None;
    };
    let forwards = js.refers_to(call.callee.without_parentheses(), held)
        && call.arguments.len() == parameters.len()
        && call
            .arguments
            .iter()
            .zip(&parameters)
            .all(|(argument, parameter)| {
                argument.as_expression().is_some_and(|argument| {
                    js.refers_to(argument.without_parentheses(), *parameter)
                })
            });
    forwards.then(|| Call {
        name: Name::same(String::new()),
        site: Site::new(call),
    })
}

/// The script's declared and assigned functions, and aliases for `Reflect.construct` and
/// `Reflect.apply`.
struct Script<'a> {
    /// Bindings holding `Reflect.construct`, each with the frame of the closure it is wrapped in,
    /// if any; see [`wrapped_construct`].
    constructs: Vec<(Callee<'a>, Option<Call>)>,
    /// Array slots holding `Reflect.construct`, indexed by array and slot, like `constructs`.
    construct_slots: Vec<((Binding<'a>, usize), Option<Call>)>,
    applies: Vec<Callee<'a>>,
    /// Array slots containing `Reflect.apply`, indexed by array and slot.
    apply_slots: Vec<(Binding<'a>, usize)>,
    appliers: Appliers<'a>,
}

/// An original function extracted from a merged function. See [`merged`].
struct Original<'a> {
    /// The merged function's name, which frames of the original use.
    name: &'a str,
    body: Body<'a>,
}

/// Call helpers indexed by callee, including selector-based helpers, merged functions, and
/// forwarders. Also records numeric constants used by selectors.
struct Appliers<'a> {
    helpers: HashMap<Callee<'a>, Selection<Site>>,
    /// Merged functions, selecting originals indexed into `originals`.
    merged: HashMap<Binding<'a>, Selection<usize>>,
    /// Original functions extracted from merged functions.
    originals: Vec<Original<'a>>,
    forwarders: Forwarders<'a>,
    constants: Constants<'a>,
}

/// Bindings assigned a numeric value once, such as a shared case-label mask, and the script
/// that binds them.
struct Constants<'a> {
    js: ast::Script<'a>,
    values: HashMap<SymbolId, f64>,
}

impl<'a> Constants<'a> {
    fn new(js: ast::Script<'a>) -> Self {
        let mut values = HashMap::new();
        let mut assigned = HashSet::new();
        for node in js.nodes.iter() {
            match node.kind() {
                AstKind::VariableDeclarator(declarator) => {
                    if let BindingPattern::BindingIdentifier(name) = &declarator.id
                        && let Some(value) = declarator
                            .init
                            .as_ref()
                            .and_then(|init| ast::fold_number(init, &|_| None))
                    {
                        values.insert(name.symbol_id(), value);
                    }
                }
                AstKind::AssignmentExpression(assignment) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left
                        && let Some(symbol) = js.symbol(name)
                    {
                        assigned.insert(symbol);
                    }
                }
                _ => {}
            }
        }
        values.retain(|symbol, _| !assigned.contains(symbol));
        Self { js, values }
    }

    /// The function or value `expression` names.
    fn binding(&self, expression: &Expression<'a>) -> Option<Binding<'a>> {
        match expression.without_parentheses() {
            Expression::Identifier(reference) => Some(self.js.binding(reference)),
            _ => None,
        }
    }
}

/// Functions that call their first parameter with the remaining parameters, as recorded by
/// [`Scope`].
#[derive(Default)]
struct Forwarders<'a> {
    /// Forwarders indexed by the binding holding their object and their property key.
    on_objects: HashMap<(Holder<'a>, &'a str), Forwarder>,
    /// Forwarders copied to bindings, as in `f = object.key`, with the frames produced when called
    /// through those bindings.
    held: HashMap<Holder<'a>, Vec<Call>>,
}

impl<'a> Forwarders<'a> {
    /// Keeps only forwarders whose object bindings are assigned once, so their values are known.
    fn retain_assigned_once(&mut self, assigned: &HashMap<Holder<'a>, usize>) {
        let once = |holder: &Holder| assigned.get(holder).is_none_or(|&count| count == 1);
        self.on_objects.retain(|(holder, _), _| once(holder));
        self.held.retain(|holder, _| once(holder));
    }
}

impl<'a> Appliers<'a> {
    fn new(js: ast::Script<'a>, functions: &[(Binding<'a>, Body<'a>)]) -> Self {
        let constants = Constants::new(js);
        let mut helpers: HashMap<Callee<'a>, Selection<Site>> = functions
            .iter()
            .filter_map(|(name, function)| {
                Some((Callee::Binding(*name), applier(function, &constants)?))
            })
            .collect();
        let mut merged_functions = HashMap::new();
        let mut originals = Vec::new();
        for (name, function) in functions {
            if !helpers.contains_key(&Callee::Binding(*name))
                && let Some(Selection { mask, cases }) = merged(function, &constants)
            {
                let mut indexed = Vec::new();
                for (label, body) in cases {
                    indexed.push((label, originals.len()));
                    originals.push(Original {
                        name: js.name(*name),
                        body,
                    });
                }
                merged_functions.insert(
                    *name,
                    Selection {
                        mask,
                        cases: indexed,
                    },
                );
            }
        }
        // A merged function may hold call helpers.
        for (index, original) in originals.iter().enumerate() {
            if let Some(helper) = applier(&original.body, &constants) {
                helpers.insert(Callee::Original(index), helper);
            }
        }
        let mut appliers = Self {
            helpers,
            merged: merged_functions,
            originals,
            forwarders: Forwarders::default(),
            constants,
        };
        appliers.forwarders = forwarders(&appliers);
        appliers
    }

    fn js(&self) -> ast::Script<'a> {
        self.constants.js
    }

    /// The name of `callee` in the source. An original function has its merged function's name.
    fn name(&self, callee: Callee<'a>) -> &'a str {
        match callee {
            Callee::Binding(binding) => self.js().name(binding),
            Callee::Original(index) => self.originals[index].name,
        }
    }

    /// Evaluates `operand` using numeric literals and known constants.
    fn number(&self, operand: Operand<'a>) -> Option<f64> {
        match operand {
            Operand::Expression(expression) => number(expression, &self.constants),
            Operand::Resolved(Callee::Binding(Binding::Symbol(symbol))) => {
                self.constants.values.get(&symbol).copied()
            }
            Operand::Resolved(_) => None,
        }
    }
}

/// Collects forwarders from each function via [`Scope`]. Keeps only those whose object bindings are
/// assigned once.
fn forwarders<'a>(appliers: &Appliers<'a>) -> Forwarders<'a> {
    struct Collect<'a, 's> {
        appliers: &'s Appliers<'a>,
        found: Forwarders<'a>,
        assigned: HashMap<Holder<'a>, usize>,
    }
    impl<'a> Visit<'a> for Collect<'a, '_> {
        fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
            let function = self.appliers.js().lend(function, AstKind::as_function);
            let scope = Scope::new(&Body::of(function), self.appliers);
            self.found.on_objects.extend(scope.forwarders.on_objects);
            self.found.held.extend(scope.forwarders.held);
            for (holder, count) in scope.assigned {
                *self.assigned.entry(holder).or_default() += count;
            }
            walk::walk_function(self, function, flags);
        }
        fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
            walk_property(self, property);
        }
        fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
            walk_method(self, method);
        }
    }
    let mut collect = Collect {
        appliers,
        found: Forwarders::default(),
        assigned: HashMap::new(),
    };
    collect.visit_program(appliers.js().program);
    collect.found.retain_assigned_once(&collect.assigned);
    collect.found
}

/// Evaluates `expression` using literals and `constants`.
fn number<'a>(expression: &Expression<'a>, constants: &Constants<'a>) -> Option<f64> {
    ast::fold_number(expression, &|leaf| match leaf {
        Expression::Identifier(reference) => constants
            .values
            .get(&constants.js.symbol(reference)?)
            .copied(),
        _ => None,
    })
}

impl<'a> Script<'a> {
    fn new(js: ast::Script<'a>) -> Self {
        // Semantic analysis gives equal names in different lexical scopes distinct bindings,
        // while frame names keep their original spelling.
        let functions: Vec<(Binding<'a>, Body<'a>)> = js
            .named_functions()
            .into_iter()
            .map(|(name, function)| (name, Body::of(function)))
            .collect();
        let appliers = Appliers::new(js, &functions);
        let mut script = Self {
            constructs: Vec::new(),
            construct_slots: Vec::new(),
            applies: Vec::new(),
            apply_slots: Vec::new(),
            appliers,
        };
        for node in js.nodes.iter() {
            if let AstKind::AssignmentExpression(assignment) = node.kind() {
                script.assignment(assignment);
            }
        }
        script
    }

    fn js(&self) -> ast::Script<'a> {
        self.appliers.js()
    }

    /// Tracks `Reflect.construct` and `Reflect.apply` in bindings or array slots, including
    /// indirect references to `Reflect`. Each assignment in a chain records its own target.
    fn assignment(&mut self, assignment: &'a AssignmentExpression<'a>) {
        let js = self.js();
        let mut value = &assignment.right;
        while let Expression::AssignmentExpression(inner) = value.without_parentheses() {
            value = &inner.right;
        }
        let value = value.without_parentheses();
        let wrapper = wrapped_construct(js, value, |held| match held {
            Expression::Identifier(name) => {
                let held = Callee::Binding(js.binding(name));
                self.constructs
                    .iter()
                    .any(|(callee, wrapper)| *callee == held && wrapper.is_none())
            }
            Expression::ComputedMemberExpression(member) => {
                self.array_slot(member).is_some_and(|held| {
                    self.construct_slots
                        .iter()
                        .any(|(slot, wrapper)| *slot == held && wrapper.is_none())
                })
            }
            _ => false,
        });
        let method = match wrapper {
            Some(_) => Some("construct"),
            None => member(value).and_then(ast::member_str),
        };
        if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left {
            let name = Callee::Binding(js.binding(name));
            match method {
                Some("construct") => self.constructs.push((name, wrapper.clone())),
                Some("apply") => self.applies.push(name),
                _ => {}
            }
        }
        if let Some(MemberExpression::ComputedMemberExpression(slot)) =
            assigned_member(&assignment.left)
            && let Some(slot) = self.array_slot(slot)
        {
            match method {
                Some("construct") => self.construct_slots.push((slot, wrapper)),
                Some("apply") => self.apply_slots.push(slot),
                _ => {}
            }
        }
    }

    /// Returns the frames of a handler's object construction: `function`'s, named `frame`, and
    /// those of helpers. Uses the single construction site, preferring `Reflect.construct` over
    /// `new` without arguments.
    fn construction(&self, function: &Body<'a>, frame: &Name) -> Result<Chain> {
        let scope = Scope::new(function, &self.appliers);
        let mut found = Vec::new();
        for call in calls_of(self.js(), function) {
            let target = scope.target(call)?;
            // Find `Reflect.construct` in a binding or array slot, called directly or through a
            // helper.
            let script = self;
            let named = script
                .constructs
                .iter()
                .find(|(callee, _)| target.callee == Some(*callee));
            let slotted = script
                .construct_slots
                .iter()
                .find(|(slot, _)| target.slot == Some(*slot));
            let wrapper = named.map(|(_, wrapper)| wrapper);
            if let Some(wrapper) = wrapper.or(slotted.map(|(_, wrapper)| wrapper)) {
                // A forwarding closure adds its frame above the handler's call.
                let mut frames: Vec<Call> = wrapper.iter().cloned().collect();
                frames.extend(target.frames(frame.clone()));
                found.push(frames);
            }
        }
        let reflected = !found.is_empty();
        if !reflected {
            #[derive(Default)]
            struct News(Vec<Site>);
            impl<'a> Visit<'a> for News {
                fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
                fn visit_class(&mut self, _: &Class<'a>) {}
                fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
                    walk_property(self, property);
                }
                // Ignore guard exceptions; they do not produce the handler's constructed value.
                fn visit_throw_statement(&mut self, _: &ThrowStatement<'a>) {}
                fn visit_new_expression(&mut self, construction: &NewExpression<'a>) {
                    if construction.arguments.is_empty() {
                        self.0.push(Site {
                            v8: construction.span.start,
                            jsc: construction.callee.span().end,
                        });
                    }
                    walk::walk_new_expression(self, construction);
                }
            }
            let mut news = News::default();
            function.visit(&mut news);
            for site in news.0 {
                found.push(vec![Call {
                    name: frame.clone(),
                    site,
                }]);
            }
        }
        if found.len() > 1 {
            bail!("a constructor handler constructs in several places");
        }
        let Some(frames) = found.pop() else {
            bail!("the handler {} constructs nothing", frame.v8);
        };
        Ok(Chain { frames, reflected })
    }

    /// Reads `array[index]` with a constant index.
    fn array_slot(&self, member: &ComputedMemberExpression<'a>) -> Option<(Binding<'a>, usize)> {
        let Expression::Identifier(array) = &member.object else {
            return None;
        };
        let index = number(&member.expression, &self.appliers.constants)?;
        Some((self.js().binding(array), ast::array_index(index)?))
    }
}

/// A call argument as call resolution reads it.
#[derive(Clone, Copy)]
enum Operand<'a> {
    Expression(&'a Expression<'a>),
    /// A function resolved without an expression that names it: a binding a forwarder reads back
    /// from an array copy, or an original function selected from a merged function.
    Resolved(Callee<'a>),
}

impl<'a> Operand<'a> {
    /// The function or value the operand names.
    fn callee(self, constants: &Constants<'a>) -> Option<Callee<'a>> {
        match self {
            Self::Expression(expression) => constants.binding(expression).map(Callee::Binding),
            Self::Resolved(callee) => Some(callee),
        }
    }
}

/// A call's arguments. In a forwarder, `copies` resolves arguments read back from array copies,
/// at the top level and in array literals.
#[derive(Clone, Copy)]
struct Arguments<'a, 'c> {
    list: &'a [Argument<'a>],
    copies: Option<&'c Copies<'a, 'c>>,
}

impl<'a, 'c> Arguments<'a, 'c> {
    /// Reads an argument, resolving it through the copies unless it is an array literal.
    fn argument(&self, argument: &'a Argument<'a>) -> Operand<'a> {
        let expression = ast::argument_expression(argument);
        if let Some(copies) = self.copies
            && !matches!(
                expression.without_parentheses(),
                Expression::ArrayExpression(_)
            )
            && let Some(binding) = copies.resolve(expression)
        {
            return Operand::Resolved(Callee::Binding(binding));
        }
        Operand::Expression(expression)
    }

    /// Reads an array element, or `None` for a hole.
    fn element(&self, element: &'a ArrayExpressionElement<'a>) -> Option<Operand<'a>> {
        let expression = element_expression(element)?;
        Some(
            match self.copies.and_then(|copies| copies.resolve(expression)) {
                Some(binding) => Operand::Resolved(Callee::Binding(binding)),
                None => Operand::Expression(expression),
            },
        )
    }
}

/// The expression an array element holds, ignoring a spread, or `None` for a hole.
fn element_expression<'b, 'a>(
    element: &'b ArrayExpressionElement<'a>,
) -> Option<&'b Expression<'a>> {
    match element {
        ArrayExpressionElement::SpreadElement(spread) => Some(&spread.argument),
        ArrayExpressionElement::Elision(_) => None,
        element => Some(element.to_expression()),
    }
}

/// An array literal, possibly parenthesized.
fn array<'b, 'a>(expression: &'b Expression<'a>) -> Option<&'b ArrayExpression<'a>> {
    match expression.without_parentheses() {
        Expression::ArrayExpression(array) => Some(array),
        _ => None,
    }
}

/// Returns the arguments a call forwards to the callee identified by `target`. Skips leading
/// selectors, callee, and receiver. The forwarded arguments are either the trailing call arguments
/// or the trailing elements of an apply-helper argument list.
fn handed<'a>(arguments: Arguments<'a, '_>, target: &Invocation<'a>) -> Option<Vec<Operand<'a>>> {
    let operands: Vec<Operand<'a>> = if target.listed {
        let list = array(ast::argument_expression(arguments.list.last()?))?;
        list.elements
            .iter()
            .map(|element| arguments.element(element))
            .collect::<Option<_>>()?
    } else {
        arguments
            .list
            .iter()
            .map(|argument| arguments.argument(argument))
            .collect()
    };
    let start = operands.len().checked_sub(target.passed?)?;
    Some(operands[start..].to_vec())
}

/// Arrays a function fills with names before reading them back, such as `g = [f, a]` read as
/// `g[0]` and `g[1]`.
struct Copies<'a, 'c> {
    arrays: HashMap<Binding<'a>, Vec<Binding<'a>>>,
    /// Known constants used to evaluate array indices.
    constants: &'c Constants<'a>,
}

impl<'a, 'c> Copies<'a, 'c> {
    fn new(constants: &'c Constants<'a>) -> Self {
        Self {
            arrays: HashMap::new(),
            constants,
        }
    }

    /// Records `expression` if it is `array = [name, ...]`.
    fn record(&mut self, expression: &Expression<'a>) -> Option<()> {
        let Expression::AssignmentExpression(assignment) = expression else {
            return None;
        };
        let AssignmentTarget::AssignmentTargetIdentifier(array) = &assignment.left else {
            return None;
        };
        let Expression::ArrayExpression(list) = &assignment.right else {
            return None;
        };
        let names: Option<Vec<Binding<'a>>> = list
            .elements
            .iter()
            .map(|element| self.constants.binding(element_expression(element)?))
            .collect();
        self.arrays.insert(self.constants.js.binding(array), names?);
        Some(())
    }

    /// The binding `expression` reads, directly or through an element of a copied array.
    fn resolve(&self, expression: &Expression<'a>) -> Option<Binding<'a>> {
        match expression.without_parentheses() {
            Expression::Identifier(name) => Some(self.constants.js.binding(name)),
            Expression::ComputedMemberExpression(member) => {
                let Expression::Identifier(array) = &member.object else {
                    return None;
                };
                let index = ast::array_index(number(&member.expression, self.constants)?)?;
                self.arrays
                    .get(&self.constants.js.binding(array))?
                    .get(index)
                    .copied()
            }
            _ => None,
        }
    }

    /// The binding `operand` reads. See [`Copies::resolve`].
    fn resolve_operand(&self, operand: Operand<'a>) -> Option<Binding<'a>> {
        match operand {
            Operand::Expression(expression) => self.resolve(expression),
            Operand::Resolved(Callee::Binding(binding)) => Some(binding),
            Operand::Resolved(Callee::Original(_)) => None,
        }
    }
}

/// JavaScriptCore's call position: the opening argument parenthesis, which in minified source
/// immediately precedes the first argument. Decoding may change the callee's parentheses but
/// preserves argument positions.
fn arguments_position(call: &CallExpression<'_>) -> u32 {
    match call.arguments.first() {
        Some(first) => first.span().start - 1,
        None => call.span.end - 2,
    }
}

/// V8's call position: the method or function name, else JavaScriptCore's position.
fn call_position(call: &CallExpression<'_>) -> u32 {
    match &call.callee {
        callee if let Some(member) = member(callee) => match member {
            MemberExpression::StaticMemberExpression(member) => member.property.span.start,
            _ => callee.span().end,
        },
        Expression::Identifier(_) | Expression::Super(_) => call.span.start,
        _ => arguments_position(call),
    }
}

/// Calls made by a function's own body, excluding nested functions.
struct Calls<'a> {
    js: ast::Script<'a>,
    found: Vec<&'a CallExpression<'a>>,
}

impl<'a> Visit<'a> for Calls<'a> {
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        walk_property(self, property);
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !is_optional_call(call) {
            self.found
                .push(self.js.lend(call, AstKind::as_call_expression));
        }
        walk::walk_call_expression(self, call);
    }
}

/// Calls made by `statements`, excluding nested functions.
fn calls_in<'a>(
    js: ast::Script<'a>,
    statements: impl IntoIterator<Item = &'a Statement<'a>>,
) -> Vec<&'a CallExpression<'a>> {
    let mut calls = Calls {
        js,
        found: Vec::new(),
    };
    for statement in statements {
        calls.visit_statement(statement);
    }
    calls.found
}

fn calls_of<'a>(js: ast::Script<'a>, function: &Body<'a>) -> Vec<&'a CallExpression<'a>> {
    calls_in(js, function.statements())
}

/// A call's target, resolved through helper functions.
struct Invocation<'a> {
    callee: Option<Callee<'a>>,
    /// Whether it invokes `callee.call(receiver, ...)`.
    method: bool,
    /// Intermediate helper frames, innermost first.
    helpers: Vec<Call>,
    site: Site,
    /// Argument count passed to `callee`, if statically known.
    passed: Option<usize>,
    /// Whether the final argument is an array literal containing the arguments passed to `callee`.
    listed: bool,
    /// The array slot the called function is read from, if any.
    slot: Option<(Binding<'a>, usize)>,
}

impl Invocation<'_> {
    /// An unresolved call at `site`.
    fn at(site: Site) -> Self {
        Self {
            callee: None,
            method: false,
            helpers: Vec::new(),
            site,
            passed: None,
            listed: false,
            slot: None,
        }
    }

    /// The frames of the call made from `caller`, innermost first.
    fn frames(&self, caller: Name) -> Vec<Call> {
        let mut frames = self.helpers.clone();
        frames.push(Call {
            name: caller,
            site: self.site,
        });
        frames
    }
}

/// A `switch (selector ^ mask)` whose case labels each select a `T`.
struct Selection<T> {
    mask: f64,
    cases: Vec<(f64, T)>,
}

impl<T: Copy> Selection<T> {
    /// The case `selector` selects.
    fn select(&self, selector: f64) -> Option<T> {
        let chosen = f64::from(js::int32(self.mask) ^ js::int32(selector));
        self.cases
            .iter()
            .find(|(label, _)| *label == chosen)
            .map(|&(_, case)| case)
    }
}

/// Recovers the `Reflect.apply` call site of each case of a selector-based helper. Calls can use
/// `Reflect.apply(f, _, list)` or `f(a, b)` with later parameters forwarded in order.
///
/// Handles copied selectors such as `(s = [selector], mask ^ s[0])`, indirect references to
/// `apply`, copied arguments such as `(g = [f, a], (0, g[0])(g[1]))`, and masks or labels computed
/// from constants.
fn applier<'a>(function: &Body<'a>, constants: &Constants<'a>) -> Option<Selection<Site>> {
    let parameters = function.parameters()?;
    let [selector, applied, rest @ ..] = parameters.as_slice() else {
        return None;
    };
    let (mask, switch, copies) = selection(function, *selector, constants)?;
    let is = |binding: Option<Binding<'a>>, parameter: &SymbolId| {
        binding == Some(Binding::Symbol(*parameter))
    };
    // Match `f(a, b)` when arguments follow parameter order.
    let passes_on = |call: &CallExpression<'a>| {
        let (callee, _) = undetached(&call.callee, constants);
        is(copies.resolve(callee), applied)
            && call.arguments.len() <= rest.len()
            && call
                .arguments
                .iter()
                .zip(rest)
                .all(|(argument, parameter)| match argument {
                    Argument::SpreadElement(_) => false,
                    argument => is(copies.resolve(argument.to_expression()), parameter),
                })
    };
    let applies = |call: &CallExpression<'a>| {
        let [first, _, third] = &call.arguments[..] else {
            return false;
        };
        member(call.callee.without_parentheses()).is_some()
            && is(copies.resolve(ast::argument_expression(first)), applied)
            && rest
                .first()
                .is_some_and(|list| is(copies.resolve(ast::argument_expression(third)), list))
    };
    let cases: Vec<(f64, Site)> = switch
        .cases
        .iter()
        .filter_map(|case| {
            let label = number(case.test.as_ref()?, constants)?;
            let [Statement::ReturnStatement(returned)] = &case.consequent[..] else {
                return None;
            };
            let Expression::CallExpression(call) =
                returned.argument.as_ref()?.without_parentheses()
            else {
                return None;
            };
            (applies(call) || passes_on(call)).then(|| (label, Site::new(call)))
        })
        .collect();
    // Other cases may call more helpers. Selectors routed there have no case in this helper.
    (!cases.is_empty()).then_some(Selection { mask, cases })
}

/// Extracts the mask and switch from a function containing `switch (selector ^ mask)`, with
/// optional leading local declarations. Also tracks arrays used to copy selector names, as in `(s =
/// [selector], mask ^ s[0])`.
fn selection<'a, 'c>(
    function: &Body<'a>,
    selector: SymbolId,
    constants: &'c Constants<'a>,
) -> Option<(f64, &'a SwitchStatement<'a>, Copies<'a, 'c>)> {
    let Statement::SwitchStatement(switch) = function.only_statement()? else {
        return None;
    };
    let mut discriminant = switch.discriminant.without_parentheses();
    let mut copies = Copies::new(constants);
    if let Expression::SequenceExpression(sequence) = discriminant {
        let (last, before) = sequence.expressions.split_last()?;
        for expression in before {
            copies.record(expression);
        }
        discriminant = last.without_parentheses();
    }
    let Expression::BinaryExpression(xor) = discriminant else {
        return None;
    };
    if xor.operator != BinaryOperator::BitwiseXOR {
        return None;
    }
    let is_selector =
        |expression: &Expression<'a>| copies.resolve(expression) == Some(Binding::Symbol(selector));
    let mask = match (
        xor.left.without_parentheses(),
        xor.right.without_parentheses(),
    ) {
        (other, mask) | (mask, other) if is_selector(other) => number(mask, constants)?,
        _ => return None,
    };
    Some((mask, switch, copies))
}

/// Recovers the original functions of a function that combines several, selected by its first
/// parameter:
///
/// ```js
/// function merged(selector, a) { switch (selector ^ mask) { case 1: { <original> } return; } }
/// ```
///
/// Both V8 and JavaScriptCore name every original function's frame after the merged function.
/// Each original keeps the merged function's other parameters.
fn merged<'a>(function: &Body<'a>, constants: &Constants<'a>) -> Option<Selection<Body<'a>>> {
    let selector = plain_parameter(function.parameters.first()?)?;
    let (mask, switch, _) = selection(function, selector, constants)?;
    let mut cases = Vec::new();
    for (at, case) in switch.cases.iter().enumerate() {
        let label = case.test.as_ref().and_then(|test| number(test, constants));
        // Labels sharing a body fall through to it.
        let body = switch.cases[at..]
            .iter()
            .map(|case| &case.consequent)
            .find(|body| !body.is_empty());
        let (Some(label), Some(body)) = (label, body) else {
            continue;
        };
        let (mut head, mut tail): (&[Statement], &[Statement]) = match &body[..] {
            [Statement::BlockStatement(original), rest @ ..] => (&original.body[..], rest),
            body => (body, &[]),
        };
        let last = if tail.is_empty() {
            &mut head
        } else {
            &mut tail
        };
        if let [statements @ .., Statement::ReturnStatement(returned)] = *last
            && returned.argument.is_none()
        {
            *last = statements;
        }
        let body = Body {
            parameters: &function.parameters[1..],
            rest: function.rest,
            prologue: false,
            head,
            tail,
        };
        cases.push((label, body));
    }
    (!cases.is_empty()).then_some(Selection { mask, cases })
}

/// Storage location in a scope: a binding or a constant array slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Holder<'a> {
    Name(Binding<'a>),
    Slot(Binding<'a>, usize),
}

/// A function's local aliases, string constants, and forwarders.
struct Scope<'a, 's> {
    appliers: &'s Appliers<'a>,
    forwarders: Forwarders<'a>,
    /// Assignment count for each storage location. Only values assigned once are known.
    assigned: HashMap<Holder<'a>, usize>,
    aliases: HashMap<Binding<'a>, Binding<'a>>,
    strings: HashMap<Binding<'a>, &'a str>,
}

/// Frames for an object function that forwards its first parameter with the remaining arguments.
/// Stores frames innermost first for each call form.
struct Forwarder {
    /// Frames for a method call. V8 adds the computed key: `object.<computed> [as key]`.
    method: Vec<Call>,
    /// Frames for a call through a copied binding or a detached call such as `(0, object.key)(f)`.
    plain: Vec<Call>,
}

impl<'a, 's> Scope<'a, 's> {
    fn new(function: &Body<'a>, appliers: &'s Appliers<'a>) -> Self {
        let mut scope = Self {
            appliers,
            forwarders: Forwarders::default(),
            assigned: HashMap::new(),
            aliases: HashMap::new(),
            strings: HashMap::new(),
        };
        function.visit(&mut scope);
        scope.forwarders.retain_assigned_once(&scope.assigned);
        scope
    }

    fn js(&self) -> ast::Script<'a> {
        self.appliers.js()
    }

    fn target(&self, call: &'a CallExpression<'a>) -> Result<Invocation<'a>> {
        self.resolve(call, None)
    }

    /// Resolves `call`, reading arguments through `copies` when given.
    fn resolve(
        &self,
        call: &'a CallExpression<'a>,
        copies: Option<&Copies<'a, '_>>,
    ) -> Result<Invocation<'a>> {
        let site = Site::new(call);
        let arguments = Arguments {
            list: &call.arguments,
            copies,
        };
        let (callee, detached) = undetached(&call.callee, &self.appliers.constants);
        // Resolve the function called by `target`.
        if let Expression::Identifier(name) = callee {
            let binding = self.js().binding(name);
            if let Some((original, arguments)) = self.merged_call(binding, arguments) {
                // The original function uses the merged function's frame at this call site.
                let original = Callee::Original(original);
                return self.named(original, Operand::Resolved(original), arguments, site);
            }
            return self.named(
                Callee::Binding(binding),
                Operand::Expression(callee),
                arguments,
                site,
            );
        }
        let mut target = Invocation::at(site);
        let count = arguments.list.len();
        let function = match member(callee) {
            // Some builds keep the key in a local: `handler[c](this)` with `c = "call"`.
            Some(member)
                if !detached
                    && matches!(member.object(), Expression::Identifier(_))
                    && self.key(member) == Some("call") =>
            {
                target.method = true;
                target.passed = Some(count.saturating_sub(1));
                Some(Operand::Expression(member.object()))
            }
            // The first argument to a forwarder is the function it calls.
            Some(member) if let Some(forwarder) = self.member_forwarder(member) => {
                target.helpers = if detached {
                    forwarder.plain.clone()
                } else {
                    forwarder.method.clone()
                };
                target.passed = Some(count.saturating_sub(1));
                arguments
                    .list
                    .first()
                    .map(|first| arguments.argument(first))
            }
            // Resolve an array-stored function, as in `(0, slots[i])(f, a)`.
            Some(member) if self.slot(member).is_some() => {
                target.passed = Some(count);
                Some(Operand::Expression(callee))
            }
            _ => None,
        };
        Ok(self.finish(target, function, arguments))
    }

    /// Resolves a call to the function `callee`, read as `operand`, directly or through a call
    /// helper.
    fn named(
        &self,
        callee: Callee<'a>,
        operand: Operand<'a>,
        arguments: Arguments<'a, '_>,
        site: Site,
    ) -> Result<Invocation<'a>> {
        let (target, function) = match self.applier_call(callee, arguments, site)? {
            Some(applied) => applied,
            None => {
                let mut target = Invocation::at(site);
                target.passed = Some(arguments.list.len());
                (target, operand)
            }
        };
        Ok(self.finish(target, Some(function), arguments))
    }

    /// Follows stored forwarders from `function`, then records the resolved callee and slot.
    fn finish(
        &self,
        mut target: Invocation<'a>,
        mut function: Option<Operand<'a>>,
        arguments: Arguments<'a, '_>,
    ) -> Invocation<'a> {
        // A stored forwarder calls its first argument with the remaining arguments.
        while let Some(operand) = function
            && let Some(frames) = self.held_by(operand)
            && let Some(first) =
                handed(arguments, &target).and_then(|handed| handed.first().copied())
        {
            function = Some(first);
            target.helpers = frames.iter().cloned().chain(target.helpers).collect();
            target.passed = target.passed.map(|passed| passed - 1);
        }
        target.callee = function.and_then(|function| function.callee(&self.appliers.constants));
        target.slot = function.and_then(|function| match self.holder(function)? {
            Holder::Slot(array, index) => Some((array, index)),
            Holder::Name(_) => None,
        });
        target
    }

    /// Resolves `merged(selector, a, b)` to the selected original function and the arguments
    /// `a, b`.
    fn merged_call<'c>(
        &self,
        callee: Binding<'a>,
        arguments: Arguments<'a, 'c>,
    ) -> Option<(usize, Arguments<'a, 'c>)> {
        let merged = self.appliers.merged.get(&callee)?;
        let (selector, rest) = arguments.list.split_first()?;
        let original = merged.select(self.appliers.number(arguments.argument(selector))?)?;
        Some((
            original,
            Arguments {
                list: rest,
                copies: arguments.copies,
            },
        ))
    }

    /// Resolves `applier(selector, f, [args])` or `applier(selector, f, a, b)` through a call
    /// helper. Also returns the called function `f`.
    fn applier_call(
        &self,
        callee: Callee<'a>,
        arguments: Arguments<'a, '_>,
        site: Site,
    ) -> Result<Option<(Invocation<'a>, Operand<'a>)>> {
        let (Some(applier), [selector, function, passed @ ..]) =
            (self.appliers.helpers.get(&callee), arguments.list)
        else {
            return Ok(None);
        };
        let Some(selector) = self.appliers.number(arguments.argument(selector)) else {
            return Ok(None);
        };
        let name = self.appliers.name(callee);
        let inner = applier
            .select(selector)
            .with_context(|| format!("{name} has no case for selector {selector}"))?;
        let (passed, listed) = match passed {
            [list] if let Some(list) = array(ast::argument_expression(list)) => {
                (list.elements.len(), true)
            }
            passed => (passed.len(), false),
        };
        let mut invocation = Invocation::at(site);
        invocation.helpers = vec![Call {
            name: Name::same(name.to_owned()),
            site: inner,
        }];
        invocation.passed = Some(passed);
        invocation.listed = listed;
        Ok(Some((invocation, arguments.argument(function))))
    }

    /// Resolves a member key from a literal or a local string binding.
    fn key(&self, member: &MemberExpression<'a>) -> Option<&'a str> {
        match member {
            MemberExpression::ComputedMemberExpression(computed)
                if let Expression::Identifier(name) = &computed.expression =>
            {
                self.strings.get(&self.js().binding(name)).copied()
            }
            member => ast::member_str(member),
        }
    }

    /// Finds the forwarder read by `object.key`.
    fn member_forwarder(&self, member: &'a MemberExpression<'a>) -> Option<&Forwarder> {
        let key = (
            self.holder(Operand::Expression(member.object()))?,
            self.key(member)?,
        );
        self.forwarders
            .on_objects
            .get(&key)
            .or_else(|| self.appliers.forwarders.on_objects.get(&key))
    }

    /// Returns frames for the stored forwarder read by `operand`.
    fn held_by(&self, operand: Operand<'a>) -> Option<&Vec<Call>> {
        let holder = self.holder(operand)?;
        self.forwarders
            .held
            .get(&holder)
            .or_else(|| self.appliers.forwarders.held.get(&holder))
    }

    /// Resolves the value read by `operand`, following local aliases. An original function is
    /// never stored.
    fn holder(&self, operand: Operand<'a>) -> Option<Holder<'a>> {
        match operand {
            Operand::Expression(expression) => match expression.without_parentheses() {
                Expression::Identifier(name) => {
                    Some(Holder::Name(self.object(self.js().binding(name))))
                }
                expression => self.slot(member(expression)?),
            },
            Operand::Resolved(Callee::Binding(binding)) => Some(Holder::Name(self.object(binding))),
            Operand::Resolved(Callee::Original(_)) => None,
        }
    }

    /// Resolves `array[index]` when the index is constant.
    fn slot(&self, member: &MemberExpression<'a>) -> Option<Holder<'a>> {
        let MemberExpression::ComputedMemberExpression(member) = member else {
            return None;
        };
        let Expression::Identifier(array) = &member.object else {
            return None;
        };
        let index = number(&member.expression, &self.appliers.constants)?;
        Some(Holder::Slot(
            self.object(self.js().binding(array)),
            ast::array_index(index)?,
        ))
    }

    /// Resolves the object held by `name` through local copies.
    fn object(&self, name: Binding<'a>) -> Binding<'a> {
        let mut name = name;
        for _ in 0..self.aliases.len() {
            match self.aliases.get(&name) {
                Some(&original) => name = original,
                None => break,
            }
        }
        name
    }

    /// Records the value stored by assigning `value` to `holder`.
    fn bind(&mut self, holder: Holder<'a>, value: &'a Expression<'a>) {
        *self.assigned.entry(holder).or_default() += 1;
        // Chained assignments store the innermost value in each target.
        let mut value = value.without_parentheses();
        while let Expression::AssignmentExpression(inner) = value
            && inner.operator == AssignmentOperator::Assign
        {
            value = inner.right.without_parentheses();
        }
        let forwarder = match member(value) {
            Some(member) if let Some(forwarder) = self.member_forwarder(member) => {
                Some(forwarder.plain.clone())
            }
            _ => self.held_by(Operand::Expression(value)).cloned(),
        };
        if let Some(frames) = forwarder {
            self.forwarders.held.insert(holder, frames);
            return;
        }
        match (holder, value) {
            (Holder::Name(name), Expression::Identifier(original)) => {
                self.aliases.insert(name, self.js().binding(original));
            }
            (holder, Expression::ObjectExpression(object)) => self.literal(holder, object),
            (Holder::Name(name), value) => {
                if let Some(text) = ast::static_str(value) {
                    self.strings.insert(name, text);
                }
            }
            _ => {}
        }
    }

    /// Records forwarders defined by an object literal assigned to `holder`. V8 names functions
    /// by their property keys, including computed keys. JavaScriptCore leaves functions under
    /// computed keys anonymous: obfuscation computes them with string decoder calls.
    fn literal(&mut self, holder: Holder<'a>, object: &'a ObjectExpression<'a>) {
        // Matches `key: function` properties and methods, but not accessors.
        for property in &object.properties {
            if let ObjectPropertyKind::ObjectProperty(property) = property
                && let Expression::FunctionExpression(function) = &property.value
                && property.kind == PropertyKind::Init
                && let Some(key) = ast::static_key_str(&property.key, property.computed)
                && let Some(frames) = self.forwarder(
                    Body::of(function),
                    if property.computed {
                        Name::anonymous(key.to_owned())
                    } else {
                        Name::same(key.to_owned())
                    },
                )
            {
                let forwarder = Forwarder {
                    method: frames.clone(),
                    plain: frames,
                };
                self.forwarders.on_objects.insert((holder, key), forwarder);
            }
        }
    }

    /// Recovers frames, innermost first, for a function that calls its first parameter with
    /// later parameters. Accepts direct calls, array copies such as `(g = [f, b], (0, g[0])(a,
    /// g[1]))`, and call helpers. Extra parameters can act as locals. Allows local declarations
    /// before the call.
    fn forwarder(&self, function: Body<'a>, frame: Name) -> Option<Vec<Call>> {
        let constants = &self.appliers.constants;
        let parameters = function.parameters()?;
        let (first, rest) = parameters.split_first()?;
        let first = Binding::Symbol(*first);
        let mut arrays = Copies::new(constants);
        let Statement::ReturnStatement(returned) = function.only_statement()? else {
            return None;
        };
        let mut value = returned.argument.as_ref()?.without_parentheses();
        if let Expression::SequenceExpression(sequence) = value {
            let (last, before) = sequence.expressions.split_last()?;
            for expression in before {
                // Obfuscation leaves expressions that do nothing.
                if arrays.record(expression).is_none() && !is_inert(expression, constants) {
                    return None;
                }
            }
            value = last.without_parentheses();
        }
        // Forwarded arguments must match the parameters after the target function.
        let passes_on = |arguments: &[Operand<'a>]| {
            arguments.len() <= rest.len()
                && arguments.iter().zip(rest).all(|(argument, parameter)| {
                    arrays.resolve_operand(*argument) == Some(Binding::Symbol(*parameter))
                })
        };
        let Expression::CallExpression(call) = value else {
            return None;
        };
        let (callee, _) = undetached(&call.callee, constants);
        // A spread has no expression, so it rejects the call.
        let arguments: Vec<Operand<'a>> = call
            .arguments
            .iter()
            .map(|argument| argument.as_expression().map(Operand::Expression))
            .collect::<Option<_>>()?;
        if arrays.resolve(callee) == Some(first) && passes_on(&arguments) {
            return Some(vec![Call {
                name: frame,
                site: Site::new(call),
            }]);
        }
        // Resolve copied names passed through a call helper.
        let target = self.resolve(call, Some(&arrays)).ok()?;
        let copied = Arguments {
            list: &call.arguments,
            copies: Some(&arrays),
        };
        (!target.helpers.is_empty()
            && target.callee == Some(Callee::Binding(first))
            && passes_on(&handed(copied, &target)?))
        .then(|| target.frames(frame))
    }
}

/// Whether `expression` has no effect, such as obfuscation's `true`, constant comparisons and
/// `void` expressions, including those using numeric `constants`.
fn is_inert<'a>(expression: &Expression<'a>, constants: &Constants<'a>) -> bool {
    let inert = |expression: &Expression<'a>| is_inert(expression, constants);
    match expression.without_parentheses() {
        expression if expression.is_literal() => true,
        Expression::Identifier(name) => constants
            .js
            .symbol(name)
            .is_some_and(|symbol| constants.values.contains_key(&symbol)),
        Expression::BinaryExpression(binary) => inert(&binary.left) && inert(&binary.right),
        Expression::LogicalExpression(logical) => inert(&logical.left) && inert(&logical.right),
        Expression::UnaryExpression(unary) => {
            unary.operator != UnaryOperator::Delete && inert(&unary.argument)
        }
        Expression::ArrayExpression(array) => array
            .elements
            .iter()
            .all(|element| element_expression(element).is_none_or(inert)),
        _ => false,
    }
}

/// Resolves the function produced by `callee` and checks whether a side-effect-free first operand
/// detaches its receiver. For example, `(0, f)(a)` calls `f` without a receiver. Some builds
/// discard a read of a declared variable instead, as in `(local, f)(a)`.
fn undetached<'b, 'a>(
    callee: &'b Expression<'a>,
    constants: &Constants<'a>,
) -> (&'b Expression<'a>, bool) {
    let callee = callee.without_parentheses();
    let discardable = |discarded: &Expression<'a>| {
        is_inert(discarded, constants)
            || matches!(discarded.without_parentheses(), Expression::Identifier(name)
                if constants.js.symbol(name).is_some())
    };
    if let Expression::SequenceExpression(sequence) = callee
        && let [discarded, last] = &sequence.expressions[..]
        && discardable(discarded)
    {
        return (last.without_parentheses(), true);
    }
    (callee, false)
}

impl<'a> Visit<'a> for Scope<'a, '_> {
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        walk_property(self, property);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        let assignment = self
            .js()
            .lend(assignment, AstKind::as_assignment_expression);
        if assignment.operator == AssignmentOperator::Assign {
            if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left {
                self.bind(Holder::Name(self.js().binding(name)), &assignment.right);
            } else if let Some(member) = assigned_member(&assignment.left) {
                if let Some(slot) = self.slot(member) {
                    self.bind(slot, &assignment.right);
                } else if let Expression::FunctionExpression(function) = &assignment.right
                    && let Some(object) = self.holder(Operand::Expression(member.object()))
                    && let Some(name) = ast::member_str(member)
                {
                    let inferred = callback::inferred_name(self.appliers, function.node_id.get());
                    let method = if matches!(member, MemberExpression::ComputedMemberExpression(_))
                    {
                        format!("{inferred} [as {name}]")
                    } else {
                        inferred.clone()
                    };
                    let frames =
                        |name: String| self.forwarder(Body::of(function), Name::anonymous(name));
                    if let (Some(method), Some(plain)) = (frames(method), frames(inferred)) {
                        self.forwarders
                            .on_objects
                            .insert((object, name), Forwarder { method, plain });
                    }
                }
            }
        }
        walk::walk_assignment_expression(self, assignment);
    }

    fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
        let declarator = self.js().lend(declarator, AstKind::as_variable_declarator);
        if let BindingPattern::BindingIdentifier(name) = &declarator.id
            && let Some(init) = &declarator.init
        {
            self.bind(Holder::Name(Binding::Symbol(name.symbol_id())), init);
        }
        walk::walk_variable_declarator(self, declarator);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The program decoded beside the deobfuscation is there for stacks, from the same source.
    #[test]
    fn decodes_the_script_beside_its_deobfuscation() {
        let source = "function f() { return g('a' + 'b'); }".to_owned();
        let (_, original_calls) = deobfuscate_with_calls(source.clone()).unwrap();
        let decoding = original_calls.decoded.unwrap();
        for _ in 0..2 {
            assert_eq!(decoding.script().unwrap().script().source, source);
        }
    }

    #[test]
    fn appliers_may_copy_their_selector_and_name_apply_indirectly() {
        for source in [
            "function j(s,f,a){switch(5^s){case 6:return Reflect.apply(f,void 0,a)}}",
            "function j(s,f,a,e,c,n){switch(e={},c=`apply`,n=[s],5^n[0]){case 6:return Reflect[c](f,void 0,a)}}",
            "var j;j=function(s,f,a){switch(5^s){case 6:return Reflect.apply(f,void 0,a)}}",
        ] {
            with_script(source, |script| {
                let applier = &script.appliers.helpers[&binding(script, "j")];
                assert!(applier.select(3.0).is_some(), "{source}");
            });
        }
    }

    #[test]
    fn appliers_may_pack_what_they_apply_into_an_array() {
        let source = "function o(s,f,l){var m,p;switch(m='apply',p=[s,l,f],p[0]^5){case 6:return Reflect[m](p[2],void 0,p[1])}} function caller(){o(3,g,[1,2])}";
        with_script(source, |script| {
            let target = first_target(script, "caller");
            assert_eq!(script.appliers.name(target.callee.unwrap()), "g");
            assert_eq!(v8_names(&target.helpers), ["o"]);
        });
    }

    #[test]
    fn same_named_functions_resolve_to_the_called_binding() {
        let source = "function outer(){function h(){wrong()} h()} function h(){right()} function caller(){h()}";
        with_script(source, |script| {
            let target = first_target(script, "caller");
            let handler = function(script, target.callee.unwrap());
            let call = calls_of(script.js(), &handler)[0];
            let callee = Operand::Expression(&call.callee)
                .callee(&script.appliers.constants)
                .unwrap();
            assert_eq!(script.appliers.name(callee), "right");
        });
    }

    #[test]
    fn a_shadowed_applier_is_a_distinct_binding() {
        let source = "function j(s,f,a){switch(5^s){case 6:return Reflect.apply(f,void 0,a)}} function outer(){function j(){} j(3,f,[])}";
        with_script(source, |script| {
            let target = first_target(script, "outer");
            assert!(target.helpers.is_empty());
            assert_eq!(target.passed, Some(3));
            let callee = target.callee.expect("the call has a named callee");
            assert!(!script.appliers.helpers.contains_key(&callee));
        });
    }

    #[test]
    fn block_locals_do_not_replace_an_outer_objects_forwarder() {
        let source = "function F(){let o={},q=o,c='k';o.k=function(f,a){return f(a)};{let o={},q=o,c='other';o.k=function(f,a){return 0};}return q[c](target,1)}";
        with_script(source, |script| {
            let target = first_target(script, "F");
            assert_eq!(script.appliers.name(target.callee.unwrap()), "target");
            assert_eq!(target.helpers.len(), 1);
            assert_eq!(target.helpers[0].name.v8, "F.o.k");
        });
    }

    /// Decodes `source` and analyzes it.
    fn with_script<T>(source: &str, read: impl for<'a> FnOnce(&Script<'a>) -> T) -> T {
        let decoded = deobfuscate::decode(source.to_owned()).unwrap();
        read(&Script::new(decoded.script()))
    }

    /// The binding of the script function named `name`.
    fn binding<'a>(script: &Script<'a>, name: &str) -> Callee<'a> {
        let functions = script.js().named_functions();
        let (binding, _) = functions
            .into_iter()
            .find(|(binding, _)| script.js().name(*binding) == name)
            .unwrap();
        Callee::Binding(binding)
    }

    /// The function a call resolves to.
    fn function<'a>(script: &Script<'a>, callee: Callee<'a>) -> Body<'a> {
        match callee {
            Callee::Binding(binding) => script
                .js()
                .named_functions()
                .into_iter()
                .find(|(name, _)| *name == binding)
                .map(|(_, function)| Body::of(function))
                .unwrap(),
            Callee::Original(index) => script.appliers.originals[index].body,
        }
    }

    fn v8_names(calls: &[Call]) -> Vec<&str> {
        calls.iter().map(|call| call.name.v8.as_str()).collect()
    }

    /// Returns the target of the first call in the script function named `name`.
    fn first_target<'a>(script: &Script<'a>, name: &str) -> Invocation<'a> {
        let function = function(script, binding(script, name));
        let call = calls_of(script.js(), &function)[0];
        Scope::new(&function, &script.appliers)
            .target(call)
            .unwrap()
    }

    /// The selector chooses an original function, which runs in the merged function's frame. In
    /// this case, the original is an apply helper with its own selector.
    #[test]
    fn merged_functions_run_the_original_their_selector_picks() {
        let source = "var C=7;\
            function e(s,t,f,a){switch(s^C){case 1:{var y;switch(y=[a],5^t){case 6:return f(y[0])}}return;case 2:{h(a)}return}}\
            function caller(x){return e(6,3,g,x)}\
            function other(x){e(5,x)}";
        with_script(source, |script| {
            let target = first_target(script, "caller");
            assert_eq!(script.appliers.name(target.callee.unwrap()), "g");
            assert_eq!(v8_names(&target.helpers), ["e"]);
            assert_eq!(target.passed, Some(1));
            let original = first_target(script, "other").callee.unwrap();
            assert!(matches!(original, Callee::Original(_)));
            assert_eq!(script.appliers.name(original), "e");
            let function = function(script, original);
            let call = calls_of(script.js(), &function)[0];
            let callee = Operand::Expression(&call.callee)
                .callee(&script.appliers.constants)
                .unwrap();
            assert_eq!(script.appliers.name(callee), "h");
        });
    }

    /// V8 names a forwarder copied to a binding after its assignment target, without the property
    /// key used for method calls. This also applies when called through a helper.
    #[test]
    fn forwarders_held_in_names_add_their_inferred_frame() {
        let source = "var o,p,q;\
            function setup(){o={};o['k']=function(f,a,b){var c;return f(a,b)};p=o;q=p['k']}\
            function a(s,f,x,y,z){switch(s^5){case 6:return f(x,y,z)}}\
            function direct(m){return q(loop,m,1)}\
            function applied(m){return a(3,q,loop,m,1)}";
        with_script(source, |script| {
            for (caller, expected) in [
                ("direct", &["o.<computed>"][..]),
                ("applied", &["o.<computed>", "a"]),
            ] {
                let target = first_target(script, caller);
                assert_eq!(
                    script.appliers.name(target.callee.unwrap()),
                    "loop",
                    "{caller}"
                );
                assert_eq!(v8_names(&target.helpers), expected, "{caller}");
                assert_eq!(target.passed, Some(2), "{caller}");
            }
        });
    }

    #[test]
    fn a_call_key_kept_in_a_local_still_calls_the_handler() {
        let source = "function run(){var c='call';switch(o){case 1:h[c](this);break}}";
        with_script(source, |script| {
            let target = first_target(script, "run");
            assert_eq!(
                target.callee.map(|callee| script.appliers.name(callee)),
                Some("h")
            );
            assert!(target.method);
            assert_eq!(target.passed, Some(0));
        });
    }

    #[test]
    fn formats_frames_from_where_the_script_starts() {
        let frame = |function: &str, line, column| Frame {
            function: function.into(),
            line,
            column,
        };
        let geometry = Geometry {
            frames: vec![
                frame("a", 0, 10),
                frame("HTMLInputElement.<anonymous>", 2, 4),
            ],
            jsc_frames: vec![frame("a", 0, 11), frame("", 2, 7)],
            reflected: true,
        };
        let origin = ScriptPosition {
            url: "https://example.com/x".into(),
            line: 3,
            column: 100,
        };
        assert_eq!(
            geometry.format(&origin, Engine::Chromium),
            "Error\n    at a (https://example.com/x:4:111)\n    at HTMLInputElement.<anonymous> (https://example.com/x:6:5)",
            "the script's own first line is offset by its column in the page"
        );
        assert_eq!(
            geometry.format(&origin, Engine::WebKit),
            "construct@[native code]\na@https://example.com/x:4:112\n@https://example.com/x:6:8"
        );
    }

    /// Checks engine-specific frame names and positions. For apply helpers, V8 uses the helper
    /// name's position; JavaScriptCore uses the opening call parenthesis.
    #[test]
    fn jsc_frames_are_placed_at_their_arguments() {
        let source = "function a(s,f,l){switch(1^s){case 0:return Reflect.construct(f,void 0,l);case 3:return Reflect.apply(f,void 0,l)}}function h(){return a(1,Error,[])}";
        with_script(source, |script| {
            let target = first_target(script, "h");
            let frames = target.frames(Name::same("h".to_owned()));
            let names: Vec<_> = frames
                .iter()
                .map(|call| (call.name.v8.as_str(), call.name.jsc.as_str()))
                .collect();
            assert_eq!(names, [("a", "a"), ("h", "h")]);
            let at = |position: u32| &source[position as usize..][..2];
            let (applier, handler) = (&frames[0], &frames[1]);
            assert_eq!(at(handler.site.v8), "a(");
            assert_eq!(at(handler.site.jsc), "(1");
            assert_eq!(at(applier.site.jsc), "(f");
        });
    }

    /// A 9bc446e81c12-style alias holds `Reflect.construct` in a forwarding closure. Calls
    /// through it resolve to the alias, and the closure adds an anonymous frame at its own call.
    /// A closure that reorders its arguments is not a plain forwarder.
    #[test]
    fn construct_wrapped_in_a_forwarding_closure_adds_an_anonymous_frame() {
        let source = "var K,L;K=(function(a){return function(b,c){return a(b,c)}})(Reflect.construct);\
            L=(function(a){return function(b,c){return a(c,b)}})(Reflect.construct);\
            function h(f,l){return K(f,l)}";
        with_script(source, |script| {
            let [(callee, Some(frame))] = script.constructs.as_slice() else {
                panic!("one wrapped construct: {}", script.constructs.len());
            };
            assert!(frame.name.v8.is_empty() && frame.name.jsc.is_empty());
            let at = |position: u32| &source[position as usize..][..2];
            assert_eq!(at(frame.site.v8), "a(");
            assert_eq!(at(frame.site.jsc), "(b");
            let target = first_target(script, "h");
            assert_eq!(target.callee, Some(*callee));
        });
    }
}
