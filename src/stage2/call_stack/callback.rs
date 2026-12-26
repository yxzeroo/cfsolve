//! Rebuilds the frames between an instruction's handler and the callback that resumed the
//! machine.
//!
//! The deobfuscated script shows which calls lead there (see [`vm::handler_calls`]). Every one of
//! them keeps its position in the original script, where the call can go through helpers that add
//! frames of their own.

use std::collections::{BTreeSet, HashMap};

use anyhow::{Context, Result, ensure};
use oxc::ast::AstKind;
use oxc::ast::ast::{
    ArrowFunctionExpression, AssignmentTarget, BindingPattern, CallExpression, Expression, Function,
};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::NodeId;
use oxc::span::{GetSpan, Span};
use oxc::syntax::scope::ScopeFlags;

use super::{Appliers, Body, Call, Invocation, Name, OriginalCalls, Scope, Script, Site, calls_of};
use crate::candidates;
use crate::js::ast::{self, ParsedScript};
use crate::vm::{self, Entered, Handler, HandlerCalls};

/// The positions of a program's calls, in the order the program is visited.
#[derive(Default)]
pub(super) struct CallSpans(pub(super) Vec<Span>);

impl<'a> Visit<'a> for CallSpans {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        self.0.push(call.span);
        walk::walk_call_expression(self, call);
    }
}

/// The original calls that reach an opcode's handler, and the handler.
pub(super) struct Reached<'a> {
    /// The handler's function and frame name.
    pub handler: Enclosing<'a>,
    /// For a method call, the frames from the trap of the proxy it calls out to the handler's,
    /// innermost first.
    pub method: Vec<Call>,
    /// Frames from the dispatch loop's out to the closure runner's, innermost first.
    pub frames: Vec<Call>,
    /// The call of the closure runner from the function handed to the page.
    pub listener: Option<Listener<'a>>,
}

/// The call of the closure runner for a function handed to the page.
pub(super) struct Listener<'a> {
    call: Invocation<'a>,
    /// The name of the helper that makes the call for the function, if one does. The function's
    /// own frame, which would follow, is not found.
    helper: Option<Name>,
}

impl Listener<'_> {
    /// The frames from the closure runner's caller out. The page's function is named `name`.
    pub(super) fn frames(self, name: Name) -> Vec<Call> {
        self.call.frames(self.helper.unwrap_or(name))
    }
}

/// A function containing a call.
#[derive(Clone)]
pub(super) struct Enclosing<'a> {
    pub body: Body<'a>,
    pub name: Name,
    span: Span,
}

/// How the instruction that a stack is taken from runs.
#[derive(Clone, Copy)]
pub(super) struct Instruction {
    pub opcode: u8,
    /// What runs its code.
    pub entered: Entered,
    /// Whether its code has an exception handler.
    pub guarded: bool,
    /// For a method call, how many arguments it passes.
    pub passed: Option<usize>,
}

impl Instruction {
    /// An instruction of a closure that the program handed to the page.
    pub(super) fn closure(opcode: u8, guarded: bool) -> Self {
        Self {
            opcode,
            entered: Entered::Closure,
            guarded,
            passed: None,
        }
    }
}

/// Finds the frames that reach the handler of `instruction` in `script`.
pub(super) fn reach<'a>(
    script: &Script<'a>,
    original_calls: &OriginalCalls,
    instruction: Instruction,
) -> Result<Reached<'a>> {
    let Instruction {
        opcode,
        entered,
        guarded,
        passed,
    } = instruction;
    let text = original_calls
        .restored
        .as_deref()
        .context("the script was not deobfuscated")?;
    let restored = ParsedScript::parse("deobfuscated challenge.js", text)?;
    let restored = restored.script();
    let mut spans = CallSpans::default();
    spans.visit_program(restored.program);
    ensure!(
        spans.0.len() == original_calls.calls.len(),
        "the deobfuscated script has {} calls, not {}",
        spans.0.len(),
        original_calls.calls.len()
    );
    let originals: HashMap<Span, Span> = spans
        .0
        .into_iter()
        .zip(original_calls.calls.iter().copied())
        .collect();
    let js = script.js();
    // Calls by their start. Those that start together are callees of one another.
    let mut calls: HashMap<u32, Vec<(u32, NodeId)>> = HashMap::new();
    for node in js.nodes.iter() {
        if let AstKind::CallExpression(call) = node.kind() {
            let starting = calls.entry(call.span.start).or_default();
            starting.push((call.span.end, node.id()));
        }
    }
    // A call through helpers keeps the position of the original one, but not always its end.
    let found = |span: Span| {
        calls
            .get(&span.start)?
            .iter()
            .filter(|(end, _)| *end >= span.end)
            .min()
            .map(|&(_, call)| call)
    };
    let original = |call: &CallExpression<'_>| -> Result<NodeId> {
        let span = originals[&call.span];
        found(span).with_context(|| {
            let end = span.start as usize + 60;
            let shown = js.source.get(span.start as usize..end).unwrap_or_default();
            format!("no call at {span:?} in the original script: {shown}")
        })
    };
    let HandlerCalls {
        handler,
        calls: reaching,
        listeners,
    } = vm::handler_calls(restored, opcode, entered, guarded)?;

    // A function's calls are in the original one, but for those of helpers inlined into it.
    let original_function = |inside: CallSpans| -> Result<Enclosing<'a>> {
        let mut enclosing: Vec<(Enclosing<'a>, usize)> = Vec::new();
        for span in inside.0 {
            let Some(call) = found(originals[&span]) else {
                continue;
            };
            let function = enclosing_function(script, call)?;
            match enclosing
                .iter_mut()
                .find(|(seen, _)| seen.span == function.span)
            {
                Some((_, count)) => *count += 1,
                None => enclosing.push((function, 1)),
            }
        }
        // Of equally common ones, a helper is the shorter.
        let most = enclosing
            .into_iter()
            .max_by_key(|(function, count)| (*count, function.span.size()));
        Ok(most.context("a function of the machine makes no call")?.0)
    };
    let mut inside = CallSpans::default();
    match handler {
        Handler::Function(function) => inside.visit_function(function, ScopeFlags::Function),
        Handler::Arrow(arrow) => inside.visit_arrow_function_expression(arrow),
        Handler::Case { statements, .. } => {
            statements
                .iter()
                .for_each(|statement| inside.visit_statement(statement));
        }
    }
    let handler_span = match handler {
        Handler::Function(function) => function.span,
        Handler::Arrow(arrow) => arrow.span,
        Handler::Case { statements, .. } => Span::new(
            statements
                .first()
                .map_or(0, |statement| statement.span().start),
            statements
                .last()
                .map_or(0, |statement| statement.span().end),
        ),
    };
    let handler = original_function(inside)?;

    // The frames from the page's function in to the handler's, for a method call.
    let mut method = Vec::new();
    if let Some(passed) = passed {
        let restored_calls = [
            vec![trapped_call(restored)?],
            method_calls(restored, handler_span, passed)?,
        ];
        for (index, restored_call) in restored_calls.concat().into_iter().enumerate() {
            let node = original(restored_call)?;
            let AstKind::CallExpression(call) = js.nodes.kind(node) else {
                unreachable!("only calls were collected");
            };
            let caller = enclosing_function(script, node)?;
            let name = if index == 0 {
                trap_name()
            } else {
                caller.name.clone()
            };
            let scope = Scope::new(&caller.body, &script.appliers);
            method.extend(scope.target(call)?.frames(name));
        }
    }

    let mut frames = Vec::new();
    let sandboxed = reaching.len().checked_sub(2);
    for (index, restored_call) in reaching.into_iter().enumerate() {
        let node = original(restored_call)?;
        let AstKind::CallExpression(mut call) = js.nodes.kind(node) else {
            unreachable!("only calls were collected");
        };
        let mut caller = enclosing_function(script, node)?;
        // A helper may be inlined with the position of the call it makes. Find the helper's own
        // call in the function that the deobfuscated one stands for.
        let mut inside = CallSpans::default();
        if let Some(function) = declared_caller(restored, restored_call) {
            inside.visit_function(function, ScopeFlags::Function);
            // Deobfuscation keeps the names of functions. By its calls, a function that makes all
            // of them through one helper would be taken for the helper.
            let expected = match named_function(script, function) {
                Some(function) => function,
                None => original_function(inside)?,
            };
            if !expected.span.contains_inclusive(caller.span) {
                let site = Site::new(call).v8;
                let scope = Scope::new(&expected.body, &script.appliers);
                // The function may call several others through the same helper.
                let called = restored_call.callee.get_identifier_reference();
                let through = calls_of(js, &expected.body).into_iter().filter(|call| {
                    scope.target(call).is_ok_and(|target| {
                        let name = target.callee.map(|callee| script.appliers.name(callee));
                        target.helpers.iter().any(|helper| helper.site.v8 == site)
                            && called.is_none_or(|called| name == Some(called.name.as_str()))
                    })
                });
                call = candidates::exactly_one(through, "call of an inlined helper")?;
                caller = expected;
            }
        }
        let mut name = caller.name.clone();
        // The sandbox's operations are methods of an array.
        if Some(index) == sandboxed {
            name.v8 = format!("Array.{}", name.v8);
        }
        let scope = Scope::new(&caller.body, &script.appliers);
        frames.extend(scope.target(call)?.frames(name));
    }
    let mut listener = None;
    let mut found = BTreeSet::new();
    for copy in listeners {
        let node = original(copy)?;
        if !found.insert(js.nodes.kind(node).span().start) {
            continue;
        }
        let AstKind::CallExpression(call) = js.nodes.kind(node) else {
            unreachable!("only calls were collected");
        };
        let caller = enclosing_function(script, node)?;
        // The page's function passes its `this` on, which a helper has no use for.
        let of_page = js.nodes.iter().any(|node| {
            matches!(node.kind(), AstKind::ThisExpression(this)
                if caller.span.contains_inclusive(this.span))
        });
        listener = Some(Listener {
            call: Scope::new(&caller.body, &script.appliers).target(call)?,
            helper: (!of_page).then_some(caller.name),
        });
    }
    // Different functions would leave it open which one the page was handed.
    if found.len() > 1 {
        listener = None;
    }
    Ok(Reached {
        handler,
        method,
        frames,
        listener,
    })
}

/// The frame name of a proxy's `apply` trap.
fn trap_name() -> Name {
    Name {
        v8: "Object.apply".to_owned(),
        jsc: "apply".to_owned(),
    }
}

/// The function whose own code `node` is in.
fn function_of(js: ast::Script<'_>, node: NodeId) -> Option<Span> {
    js.nodes.ancestor_kinds(node).find_map(|kind| match kind {
        AstKind::Function(function) => Some(function.span),
        AstKind::ArrowFunctionExpression(arrow) => Some(arrow.span),
        _ => None,
    })
}

/// The call that the proxies around the page's functions make for the machine. Of the script's
/// `apply(target, receiver, list)` traps, theirs makes it as `try { ...(target, _, list) } finally
/// { ... }`, to undo what it changed for the call.
fn trapped_call<'a>(js: ast::Script<'a>) -> Result<&'a CallExpression<'a>> {
    let calls = js.nodes.iter().filter_map(|node| {
        let AstKind::CallExpression(call) = node.kind() else {
            return None;
        };
        let mut attempted = false;
        let trap = js
            .nodes
            .ancestor_kinds(node.id())
            .find_map(|kind| match kind {
                AstKind::TryStatement(attempt) => {
                    attempted |= attempt.finalizer.is_some()
                        && attempt.block.span.contains_inclusive(call.span);
                    None
                }
                AstKind::Function(function) => Some(function),
                _ => None,
            })?;
        let AstKind::ObjectProperty(property) = js.nodes.parent_kind(trap.node_id.get()) else {
            return None;
        };
        let parameter = |index: usize| {
            let parameter = trap.params.items.get(index)?;
            match &parameter.pattern {
                BindingPattern::BindingIdentifier(name) => Some(name.symbol_id()),
                _ => None,
            }
        };
        let [target, _, list] = &call.arguments[..] else {
            return None;
        };
        let passes = |argument, index| {
            parameter(index)
                .is_some_and(|symbol| js.refers_to(ast::argument_expression(argument), symbol))
        };
        (attempted
            && ast::static_key_str(&property.key, property.computed) == Some("apply")
            && passes(target, 0)
            && passes(list, 2))
        .then_some(call)
    });
    candidates::exactly_one(calls, "call of the page's function in a proxy's trap")
}

/// The calls from the handler at `handler` in to `<apply>(function, receiver, [...])` with
/// `passed` arguments, innermost first.
fn method_calls<'a>(
    js: ast::Script<'a>,
    handler: Span,
    passed: usize,
) -> Result<Vec<&'a CallExpression<'a>>> {
    const DEPTH: usize = 3;
    let calls: Vec<(NodeId, &'a CallExpression<'a>)> = js
        .nodes
        .iter()
        .filter_map(|node| match node.kind() {
            AstKind::CallExpression(call) => Some((node.id(), call)),
            _ => None,
        })
        .collect();
    let applies = |call: &CallExpression<'_>| match &call.arguments[..] {
        [_, _, list] => matches!(ast::argument_expression(list),
            Expression::ArrayExpression(list) if list.elements.len() == passed),
        _ => false,
    };
    // A handler can be a case of the dispatch loop, whose function has other handlers too.
    let mut paths = vec![(handler, None, Vec::new())];
    let mut found = Vec::new();
    while let Some((within, function, path)) = paths.pop() {
        for &(node, call) in &calls {
            if !within.contains_inclusive(call.span)
                || function.is_some_and(|function| function_of(js, node) != Some(function))
            {
                continue;
            }
            let mut path = path.clone();
            path.insert(0, call);
            if applies(call) {
                found.push(path);
            } else if path.len() < DEPTH
                && let Some(callee) = call.callee.get_identifier_reference()
                && let Some(symbol) = js.symbol(callee)
                && let Some(called) = js
                    .nodes
                    .kind(js.scoping.symbol_declaration(symbol))
                    .as_function()
            {
                paths.push((called.span, Some(called.span), path));
            }
        }
    }
    let shortest = found.iter().map(Vec::len).min();
    let nearest = found
        .into_iter()
        .filter(|path| Some(path.len()) == shortest);
    candidates::exactly_one(nearest, "way from the method call's handler to the call")
}

/// The declared function whose own body makes `call`, if one does.
fn declared_caller<'a>(js: ast::Script<'a>, call: &CallExpression<'a>) -> Option<&'a Function<'a>> {
    let kind = js.nodes.ancestor_kinds(call.node_id.get()).find(|kind| {
        matches!(
            kind,
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)
        )
    })?;
    kind.as_function()
        .filter(|function| function.is_declaration())
}

/// The original of `function`, if one declared function has its name.
fn named_function<'a>(script: &Script<'a>, function: &Function<'_>) -> Option<Enclosing<'a>> {
    let name = function.id.as_ref()?.name;
    let mut named = script.js().functions().filter(|original| {
        original.is_declaration() && original.id.as_ref().is_some_and(|id| id.name == name)
    });
    let (Some(original), None) = (named.next(), named.next()) else {
        return None;
    };
    Some(Enclosing {
        body: Body::of(original),
        name: function_name(&script.appliers, original.node_id.get(), original),
        span: original.span,
    })
}

/// The function whose body holds the node `inner`.
fn enclosing_function<'a>(script: &Script<'a>, inner: NodeId) -> Result<Enclosing<'a>> {
    let js = script.js();
    let node = js
        .nodes
        .ancestors(inner)
        .find(|node| {
            matches!(
                node.kind(),
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)
            )
        })
        .context("a call is outside every function")?;
    Ok(match node.kind() {
        AstKind::Function(function) => Enclosing {
            body: Body::of(function),
            name: function_name(&script.appliers, node.id(), function),
            span: function.span,
        },
        AstKind::ArrowFunctionExpression(arrow) => Enclosing {
            body: Body::of_arrow(arrow),
            name: arrow_name(&script.appliers, node.id(), arrow),
            span: arrow.span,
        },
        _ => unreachable!("only functions were found"),
    })
}

fn arrow_name(appliers: &Appliers<'_>, node: NodeId, _: &ArrowFunctionExpression<'_>) -> Name {
    assigned_name(appliers, node)
}

fn function_name(appliers: &Appliers<'_>, node: NodeId, function: &Function<'_>) -> Name {
    match &function.id {
        Some(id) => Name::same(id.name.to_string()),
        None => assigned_name(appliers, node),
    }
}

/// The name of an anonymous function: that of the variable or property it is assigned to, or
/// in V8 one inferred from the assignments around it.
fn assigned_name(appliers: &Appliers<'_>, node: NodeId) -> Name {
    let nodes = appliers.js().nodes;
    match nodes.parent_kind(node) {
        AstKind::AssignmentExpression(assignment) => {
            if let AssignmentTarget::AssignmentTargetIdentifier(name) = &assignment.left {
                return Name::same(name.name.to_string());
            }
        }
        AstKind::VariableDeclarator(declarator) => {
            if let BindingPattern::BindingIdentifier(name) = &declarator.id {
                return Name::same(name.name.to_string());
            }
        }
        AstKind::ObjectProperty(property) => {
            if let Some(key) = ast::static_key_str(&property.key, property.computed) {
                return if property.computed {
                    Name::anonymous(key.to_owned())
                } else {
                    Name::same(key.to_owned())
                };
            }
        }
        _ => {}
    }
    Name::anonymous(inferred_name(appliers, node))
}

/// A part of an inferred name.
#[derive(PartialEq)]
enum Part {
    Variable(String),
    Property(String),
}

/// The name V8 infers for an anonymous function from the targets of the assignments it is in,
/// outermost first, as `a.b.c.<computed>` in `a.b = (function() { c[0] = [function() {}]; })()`.
/// Functions that are not called in place are compiled later, on their own, so the search ends
/// there, with the function's name if it is capitalized as constructors are. Of consecutive
/// variables, only the last is kept.
pub(super) fn inferred_name(appliers: &Appliers<'_>, function: NodeId) -> String {
    let nodes = appliers.js().nodes;
    let mut targets: Vec<Vec<Part>> = Vec::new();
    let mut inner = nodes.kind(function).span();
    for node in nodes.ancestors(function) {
        match node.kind() {
            AstKind::AssignmentExpression(assignment)
                if assignment.right.span().contains_inclusive(inner) =>
            {
                let mut parts = Vec::new();
                target_parts(&assignment.left, &mut parts);
                targets.push(parts);
            }
            AstKind::VariableDeclarator(declarator) => {
                if let BindingPattern::BindingIdentifier(name) = &declarator.id {
                    targets.push(vec![Part::Variable(name.name.to_string())]);
                }
            }
            AstKind::ObjectProperty(property) => {
                if let Some(key) = ast::static_key_str(&property.key, property.computed) {
                    targets.push(vec![Part::Property(key.to_owned())]);
                }
            }
            AstKind::Function(outer)
                if node.id() != function && !called_in_place(appliers, node.id()) =>
            {
                if !targets.is_empty()
                    && let Some(id) = &outer.id
                    && id.name.starts_with(char::is_uppercase)
                {
                    targets.push(vec![Part::Property(id.name.to_string())]);
                }
                break;
            }
            _ => {}
        }
        inner = node.kind().span();
    }
    let parts: Vec<Part> = targets.into_iter().rev().flatten().collect();
    let mut name: Vec<&str> = Vec::new();
    for (index, part) in parts.iter().enumerate() {
        match part {
            Part::Variable(_) if matches!(parts.get(index + 1), Some(Part::Variable(_))) => {}
            Part::Variable(text) | Part::Property(text) => name.push(text),
        }
    }
    name.join(".")
}

/// Whether the function is an immediately invoked expression, which V8 compiles with the code
/// around it.
fn called_in_place(appliers: &Appliers<'_>, function: NodeId) -> bool {
    let nodes = appliers.js().nodes;
    let mut child = nodes.kind(function).span();
    for kind in nodes.ancestor_kinds(function) {
        match kind {
            AstKind::ParenthesizedExpression(_) => child = kind.span(),
            AstKind::CallExpression(call) => return call.callee.span() == child,
            _ => return false,
        }
    }
    false
}

/// The parts of an assignment's target.
fn target_parts(target: &AssignmentTarget<'_>, parts: &mut Vec<Part>) {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(name) => {
            parts.push(Part::Variable(name.name.to_string()));
        }
        AssignmentTarget::StaticMemberExpression(member) => {
            expression_parts(&member.object, parts);
            parts.push(Part::Property(member.property.name.to_string()));
        }
        AssignmentTarget::ComputedMemberExpression(member) => {
            expression_parts(&member.object, parts);
            parts.push(computed());
        }
        _ => {}
    }
}

fn expression_parts(expression: &Expression<'_>, parts: &mut Vec<Part>) {
    match expression.without_parentheses() {
        Expression::Identifier(name) => parts.push(Part::Variable(name.name.to_string())),
        Expression::StaticMemberExpression(member) => {
            expression_parts(&member.object, parts);
            parts.push(Part::Property(member.property.name.to_string()));
        }
        Expression::ComputedMemberExpression(member) => {
            expression_parts(&member.object, parts);
            parts.push(computed());
        }
        _ => {}
    }
}

/// Decoding leaves literals where the original script computes keys with calls. A minified script
/// writes literal ones as names.
fn computed() -> Part {
    Part::Property("<computed>".to_owned())
}
