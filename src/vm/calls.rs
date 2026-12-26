//! The calls between a program's callback and an instruction's handler, in a deobfuscated script.
//!
//! A callback resumes the machine through functions declared beside its class:
//!
//! ```js
//! function resume(machine, closure, ...) {
//!     return machine.l[29](context, () => execute(machine, closure, ...));
//! }
//! function execute(machine, ...) { ... run(machine, ...) ... }     // possibly in several steps
//! function run(machine, ...) { try { if (dispatch(...)) return ...; } catch (error) { ... } }
//! function dispatch(machine, ...) { while (...) { ... (0, handlers[opcode])(machine); } }
//! ```

use std::collections::BTreeMap;
use std::ops::ControlFlow;

use anyhow::{Context, Result};
use oxc::ast::AstKind;
use oxc::ast::ast::{
    ArrowFunctionBody, ArrowFunctionExpression, AssignmentTarget, CallExpression, Expression,
    Function, Statement,
};
use oxc::semantic::{NodeId, SymbolId};

use super::extract::{self, Handler, Handlers};
use super::machine::Definition;
use crate::candidates;
use crate::js::ast::{self, Script};

/// The calls that reach an opcode's handler.
pub(crate) struct HandlerCalls<'a> {
    pub handler: Handler<'a>,
    /// The calls from the dispatch loop's out to the closure runner's, innermost first.
    pub calls: Vec<&'a CallExpression<'a>>,
    /// The closure runner's calls from the sloppy functions handed to the page, which pass on
    /// their `this`. The deobfuscated script can have copies of one function.
    pub listeners: Vec<&'a CallExpression<'a>>,
}

/// What runs an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Entered {
    /// The program, as the page starts it.
    Start,
    /// A closure the program handed to the page.
    Closure,
}

/// Finds the calls that reach the handler of `opcode` from `entered`. Code with an exception
/// handler is `guarded`: it runs in a dispatch loop called under a `catch`.
pub(crate) fn handler_calls<'a>(
    script: Script<'a>,
    opcode: u8,
    entered: Entered,
    guarded: bool,
) -> Result<HandlerCalls<'a>> {
    let definition = Definition::from_script(script)?;
    let handlers = extract::handlers(
        script,
        &definition.body.statements,
        &definition.functions,
        &definition.run.dispatch,
    )?;
    let handler = *handlers
        .get(&opcode)
        .with_context(|| format!("the machine has no opcode {opcode}"))?;
    let graph = Graph::new(script);
    let entry = [definition.entry.pc, definition.entry.key.into()].map(f64::from);
    // The machine hands the sandbox an arrow function that executes the code. To start a program,
    // that passes the entry position.
    let mut found = Vec::new();
    for node in script.nodes.iter() {
        let AstKind::ArrowFunctionExpression(arrow) = node.kind() else {
            continue;
        };
        let Some(execute) = returned_call(arrow) else {
            continue;
        };
        let Some(start) = callee(script, execute) else {
            continue;
        };
        let numbers: Vec<f64> = execute
            .arguments
            .iter()
            .filter_map(|argument| ast::number(argument.as_expression()?))
            .collect();
        if (numbers == entry) != (entered == Entered::Start) {
            continue;
        }
        let Some((run, number)) = sandboxed(script, node.id()) else {
            continue;
        };
        for mut calls in graph.paths(start, opcode, guarded) {
            calls.extend([execute, runner_call(script, number)?, run]);
            let resume = graph
                .enclosing(run)
                .context("the closure runner is not a declared function")?;
            let listeners = listeners(script, resume);
            found.push(HandlerCalls {
                handler,
                calls,
                listeners,
            });
        }
    }
    candidates::exactly_one(found, "path from a closure to its instructions' handlers")
}

/// The calls `return <resume>(machine, closure, ..., window === this ? undefined : this, ...)` of
/// sloppy function expressions. The machine makes strict ones too, which pass `this` as it is, but
/// next to none of a program's functions are strict.
fn listeners<'a>(script: Script<'a>, resume: SymbolId) -> Vec<&'a CallExpression<'a>> {
    let calls = script.nodes.iter().filter_map(|node| {
        let AstKind::CallExpression(call) = node.kind() else {
            return None;
        };
        if callee(script, call) != Some(resume) {
            return None;
        }
        let function = script
            .nodes
            .ancestor_kinds(node.id())
            .find_map(|kind| kind.as_function())?;
        let body = function.body.as_deref()?;
        let passes_this = call.arguments.iter().any(|argument| {
            matches!(argument.as_expression(), Some(Expression::ConditionalExpression(choice))
                if [&choice.consequent, &choice.alternate].into_iter().any(|value|
                    matches!(value.without_parentheses(), Expression::ThisExpression(_))))
        });
        (passes_this && !function.is_declaration() && body.directives.is_empty()).then_some(call)
    });
    calls.collect()
}

/// The call an arrow function returns, as `() => execute(...)`.
fn returned_call<'a>(arrow: &'a ArrowFunctionExpression<'a>) -> Option<&'a CallExpression<'a>> {
    let expression = match &arrow.body {
        ArrowFunctionBody::FunctionBody(body) => match &body.statements[..] {
            [Statement::ReturnStatement(returned)] => returned.argument.as_ref()?,
            _ => return None,
        },
        body => body.as_expression()?,
    };
    match expression.without_parentheses() {
        Expression::CallExpression(call) => Some(call),
        _ => None,
    }
}

/// The function a call calls by name.
fn callee(script: Script<'_>, call: &CallExpression<'_>) -> Option<SymbolId> {
    script.symbol(
        call.callee
            .without_parentheses()
            .get_identifier_reference()?,
    )
}

/// The call `<sandbox>[<number>](<context>, <arrow>)` that `arrow` is an argument of, and the
/// number.
fn sandboxed<'a>(script: Script<'a>, arrow: NodeId) -> Option<(&'a CallExpression<'a>, f64)> {
    let AstKind::CallExpression(call) = script.nodes.parent_kind(arrow) else {
        return None;
    };
    let Expression::ComputedMemberExpression(operation) = call.callee.without_parentheses() else {
        return None;
    };
    Some((call, ast::number(&operation.expression)?))
}

/// The call of its argument in the sandbox's operation `number`:
/// `<sandbox>[<number>] = function(context, run) { ... return run(); ... }`.
fn runner_call<'a>(script: Script<'a>, number: f64) -> Result<&'a CallExpression<'a>> {
    let calls = script.nodes.iter().filter_map(|node| {
        let AstKind::AssignmentExpression(assignment) = node.kind() else {
            return None;
        };
        let AssignmentTarget::ComputedMemberExpression(target) = &assignment.left else {
            return None;
        };
        if ast::number(&target.expression) != Some(number) {
            return None;
        }
        let function = match assignment.right.without_parentheses() {
            Expression::FunctionExpression(function) => &**function,
            Expression::Identifier(name) => {
                let declaration = script.scoping.symbol_declaration(script.symbol(name)?);
                script.nodes.kind(declaration).as_function()?
            }
            _ => return None,
        };
        let run = extract::parameter(&function.params, 1)?.symbol_id();
        script.nodes.iter().find_map(|node| {
            let AstKind::CallExpression(call) = node.kind() else {
                return None;
            };
            (callee(script, call) == Some(run) && call.arguments.is_empty()).then_some(call)
        })
    });
    candidates::exactly_one(calls, "sandbox operation that runs a closure")
}

/// A call from one declared function to another.
struct Edge<'a> {
    call: &'a CallExpression<'a>,
    to: SymbolId,
    /// Whether a `catch` of the calling function handles its exceptions.
    guarded: bool,
}

/// The calls between declared functions.
struct Graph<'a> {
    script: Script<'a>,
    functions: BTreeMap<SymbolId, &'a Function<'a>>,
    calls: BTreeMap<SymbolId, Vec<Edge<'a>>>,
}

/// The most functions between a closure's execution and its dispatch loop.
const DEPTH: usize = 6;

impl<'a> Graph<'a> {
    fn new(script: Script<'a>) -> Self {
        let functions = script
            .functions()
            .filter(|function| function.is_declaration())
            .filter_map(|function| Some((function.id.as_ref()?.symbol_id(), function)))
            .collect();
        let mut graph = Self {
            script,
            functions,
            calls: BTreeMap::new(),
        };
        for node in script.nodes.iter() {
            if let AstKind::CallExpression(call) = node.kind()
                && let Some(to) = callee(script, call)
                && graph.functions.contains_key(&to)
                && let Some(from) = graph.enclosing(call)
            {
                let guarded = graph.guarded(call);
                let edge = Edge { call, to, guarded };
                graph.calls.entry(from).or_default().push(edge);
            }
        }
        graph
    }

    /// The declared function whose own body makes `call`.
    fn enclosing(&self, call: &CallExpression<'a>) -> Option<SymbolId> {
        let mut functions = self
            .script
            .nodes
            .ancestor_kinds(call.node_id.get())
            .filter_map(|kind| match kind {
                AstKind::Function(function) => Some(Some(function)),
                AstKind::ArrowFunctionExpression(_) => Some(None),
                _ => None,
            });
        let function = functions.next()??;
        function
            .is_declaration()
            .then(|| Some(function.id.as_ref()?.symbol_id()))?
    }

    /// Whether `call` is in the block of a `try` statement with a `catch`.
    fn guarded(&self, call: &CallExpression<'a>) -> bool {
        let found = self
            .script
            .nodes
            .ancestor_kinds(call.node_id.get())
            .try_for_each(|kind| match kind {
                AstKind::TryStatement(attempt)
                    if attempt.handler.is_some()
                        && attempt.block.span.contains_inclusive(call.span) =>
                {
                    ControlFlow::Break(true)
                }
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                    ControlFlow::Break(false)
                }
                _ => ControlFlow::Continue(()),
            });
        found == ControlFlow::Break(true)
    }

    /// The call of `opcode`'s handler in `function`, if it is a dispatch loop.
    fn dispatch(&self, function: &'a Function<'a>, opcode: u8) -> Option<&'a CallExpression<'a>> {
        match extract::dispatched(function)?.handlers {
            Handlers::Table { call, .. } => Some(call),
            Handlers::Cases(switch) => {
                let case = switch.cases.iter().find(|case| {
                    let label = case.test.as_ref().and_then(ast::number);
                    label == Some(f64::from(opcode))
                })?;
                let Statement::ExpressionStatement(statement) = case.consequent.first()? else {
                    return None;
                };
                match statement.expression.without_parentheses() {
                    Expression::CallExpression(call) => Some(call),
                    _ => None,
                }
            }
        }
    }

    /// The calls leading from `start` to the handler of `opcode` through a dispatch loop called
    /// under a `catch`, or without one unless `guarded`, innermost first.
    fn paths(
        &self,
        start: SymbolId,
        opcode: u8,
        guarded: bool,
    ) -> Vec<Vec<&'a CallExpression<'a>>> {
        let mut found = Vec::new();
        self.follow(start, (opcode, guarded), &mut Vec::new(), &mut found);
        found
    }

    fn follow(
        &self,
        from: SymbolId,
        (opcode, guarded): (u8, bool),
        path: &mut Vec<(SymbolId, &'a CallExpression<'a>)>,
        found: &mut Vec<Vec<&'a CallExpression<'a>>>,
    ) {
        for edge in self.calls.get(&from).into_iter().flatten() {
            if let Some(call) = self.dispatch(self.functions[&edge.to], opcode) {
                if edge.guarded == guarded {
                    let mut calls = vec![call, edge.call];
                    calls.extend(path.iter().rev().map(|&(_, call)| call));
                    found.push(calls);
                }
            } else if path.len() < DEPTH && path.iter().all(|&(from, _)| from != edge.to) {
                path.push((from, edge.call));
                self.follow(edge.to, (opcode, guarded), path, found);
                path.pop();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::ast::ParsedScript;

    #[test]
    fn listeners_are_the_sloppy_functions_that_pass_their_receiver_on() {
        let source = "function resume(m, c, first, receiver) {}
            function closure(m, c, strict) {
                if (strict) return (function (a) { 'use strict'; return resume(m, c, true, this, a); });
                return function (a) { return resume(m, c, true, top === this ? undefined : this, a); };
            }
            function generator(m, c) { return function (a) { return resume(m, c, false, a); }; }";
        let parsed = ParsedScript::parse("t", source).expect("test script must parse");
        let script = parsed.script();
        let resume = script
            .functions()
            .find_map(|function| {
                let id = function.id.as_ref()?;
                (id.name == "resume").then(|| id.symbol_id())
            })
            .unwrap();
        let found = listeners(script, resume);
        assert_eq!(found.len(), 1);
        assert!(script.text(found[0]).contains("top === this"));
    }
}
