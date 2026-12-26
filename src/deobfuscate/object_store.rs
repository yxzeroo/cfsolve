//! Restores plain objects from the script's object store, which hides them from the page behind
//! numbered operations:
//!
//! ```js
//! h = G.store[1](); G.store[6](h, "a", 1); set(h, "b", x); // becomes h = { a: 1, b: x };
//! G.store[6](h, "a", 2); G.store[5](h, "a"); G.store[2]();  // becomes h.a = 2; h.a; []
//! function set(h, key, value) { return G.store[6](h, key, value); }
//! ```
//!
//! The store itself keeps running in the browser, so this shows what the script means rather than
//! how it runs: a page could observe the difference, and nothing here executes the output.
//!
//! A property is the store if the script assigns it what a function called in place returns, and
//! calls its numbered operations. Object literals absorb the writes of randomized names that
//! directly follow them, as long as no value reads the object and no key repeats. Writes can
//! come into view after the object, once other passes inline the calls that make them.

use oxc::allocator::{CloneIn, GetAllocator, TakeIn, Vec as ArenaVec};
use oxc::ast::ast::{
    Argument, AssignmentExpression, AssignmentTarget, CallExpression, Expression, IdentifierName,
    ObjectExpression, ObjectPropertyKind, Program, PropertyKey, PropertyKind, Statement,
};
use oxc::ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc::span::{GetSpan, Span};
use oxc::str::Ident;
use oxc::syntax::operator::AssignmentOperator;

use super::analysis::{Analysis, Id};
use super::{HashSet, ast};
use crate::challenge::source::is_hex_name;

/// The store's operations, by number.
const NEW_OBJECT: usize = 1;
const NEW_ARRAY: usize = 2;
const GET: usize = 5;
const SET: usize = 6;

pub(super) fn run<'a>(program: &mut Program<'a>, analysis: &mut Analysis<'a>) -> bool {
    let mut calls = Calls::default();
    calls.visit_program(program);
    let stores: HashSet<&'a str> = calls.called.intersection(&calls.created).copied().collect();
    if stores.is_empty() {
        return false;
    }
    let setters = ast::functions(program, analysis, &|function| {
        // `return G.store[6](a, b, c)` with the parameters in order.
        let Some(parameters) = ast::parameters(function) else {
            return false;
        };
        let Some((SET, arguments)) = ast::returned(function).and_then(|value| match value {
            Expression::CallExpression(call) => operation(call, &stores),
            _ => None,
        }) else {
            return false;
        };
        parameters.len() == 3
            && arguments.len() == 3
            && arguments.iter().zip(&parameters).all(|(argument, id)| {
                argument
                    .as_expression()
                    .and_then(|argument| analysis.expression_id(argument))
                    == Some(*id)
            })
    });
    let mut restore = Restore {
        analysis,
        stores,
        setters: setters.into_keys().collect(),
        changed: false,
    };
    restore.visit_program(program);
    restore.changed
}

/// Matches `<object>.<name>[<number>](<arguments>)`.
fn numbered<'b, 'a>(call: &'b CallExpression<'a>) -> Option<(&'a str, usize, &'b [Argument<'a>])> {
    let Expression::ComputedMemberExpression(operation) = call.callee.get_inner_expression() else {
        return None;
    };
    let Expression::StaticMemberExpression(store) = operation.object.get_inner_expression() else {
        return None;
    };
    let number = ast::index(&operation.expression)?;
    Some((store.property.name.as_str(), number, &call.arguments))
}

/// Matches a call of a store's operation, returning its number and arguments.
fn operation<'b, 'a>(
    call: &'b CallExpression<'a>,
    stores: &HashSet<&'a str>,
) -> Option<(usize, &'b [Argument<'a>])> {
    let (name, number, arguments) = numbered(call)?;
    stores.contains(name).then_some((number, arguments))
}

/// Properties that may be the store.
#[derive(Default)]
struct Calls<'a> {
    /// Called with the number and argument count of one of the store's operations.
    called: HashSet<&'a str>,
    /// Assigned the result of a function called in place.
    created: HashSet<&'a str>,
}

impl<'a> Visit<'a> for Calls<'a> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Some((name, number, arguments)) = numbered(call)
            && matches!(
                (number, arguments.len()),
                (NEW_OBJECT, 0) | (SET, 3) | (NEW_ARRAY, 0) | (GET, 2)
            )
        {
            self.called.insert(name);
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        if let AssignmentTarget::StaticMemberExpression(member) = &assignment.left
            && let Expression::CallExpression(call) = assignment.right.get_inner_expression()
            && matches!(
                call.callee.get_inner_expression(),
                Expression::FunctionExpression(_)
            )
        {
            self.created.insert(member.property.name.as_str());
        }
        walk::walk_assignment_expression(self, assignment);
    }
}

struct Restore<'b, 'a> {
    analysis: &'b Analysis<'a>,
    stores: HashSet<&'a str>,
    /// Functions that only pass their arguments to the operation setting a property.
    setters: HashSet<Id>,
    changed: bool,
}

/// `object.key = value`, as a store operation.
struct Write<'b, 'a> {
    object: &'b Expression<'a>,
    key: &'a str,
    value: &'b Expression<'a>,
}

impl<'a> Restore<'_, 'a> {
    fn write<'b>(&self, expression: &'b Expression<'a>) -> Option<Write<'b, 'a>> {
        let Expression::CallExpression(call) = expression.get_inner_expression() else {
            return None;
        };
        let arguments = match operation(call, &self.stores) {
            Some((SET, arguments)) => arguments,
            Some(_) => return None,
            None => {
                let setter = self.analysis.expression_id(&call.callee)?;
                self.setters
                    .contains(&setter)
                    .then_some(&call.arguments[..])?
            }
        };
        let [object, key, value] = arguments else {
            return None;
        };
        Some(Write {
            object: object.as_expression()?,
            key: ast::static_str(key.as_expression()?)?,
            value: value.as_expression()?,
        })
    }

    /// Matches a store operation, or the assignment a previous round restored one to.
    fn written<'b>(&self, expression: &'b Expression<'a>) -> Option<Write<'b, 'a>> {
        let Expression::AssignmentExpression(assignment) = expression else {
            return self.write(expression);
        };
        let AssignmentTarget::StaticMemberExpression(member) = &assignment.left else {
            return None;
        };
        (assignment.operator == AssignmentOperator::Assign).then(|| Write {
            object: &member.object,
            key: member.property.name.as_str(),
            value: &assignment.right,
        })
    }

    /// The bindings a statement assigns an object literal to, as `var b = a = {}` does, and the
    /// literal.
    fn created<'b>(
        &self,
        statement: &'b mut Statement<'a>,
    ) -> Option<(Vec<Id>, &'b mut ObjectExpression<'a>)> {
        let (id, value) = match statement {
            Statement::ExpressionStatement(statement) => {
                let Expression::AssignmentExpression(assignment) = &mut statement.expression else {
                    return None;
                };
                if assignment.operator != AssignmentOperator::Assign {
                    return None;
                }
                let id = self.analysis.target_id(&assignment.left)?;
                (id, &mut assignment.right)
            }
            Statement::VariableDeclaration(declaration) => {
                let [declarator] = declaration.declarations.as_mut_slice() else {
                    return None;
                };
                (ast::pattern_id(&declarator.id)?, declarator.init.as_mut()?)
            }
            _ => return None,
        };
        let (mut ids, mut value) = (vec![id], value);
        loop {
            match value {
                Expression::ObjectExpression(object) => return Some((ids, object)),
                Expression::AssignmentExpression(assignment)
                    if assignment.operator == AssignmentOperator::Assign =>
                {
                    ids.push(self.analysis.target_id(&assignment.left)?);
                    value = &mut assignment.right;
                }
                _ => return None,
            }
        }
    }

    /// The properties `statements` write to the object named `objects`, up to the first other
    /// statement. `keys` are the names the object already has.
    fn properties(
        &self,
        objects: &[Id],
        mut keys: HashSet<&'a str>,
        statements: &[Statement<'a>],
    ) -> Vec<(&'a str, Expression<'a>)> {
        let mut properties: Vec<(&'a str, Expression<'a>)> = Vec::new();
        for statement in statements {
            let Statement::ExpressionStatement(expression) = statement else {
                break;
            };
            let Some(write) = self.written(&expression.expression) else {
                break;
            };
            let value = write
                .value
                .clone_in_with_semantic_ids(self.analysis.allocator());
            let value = ast::expression_statement(value, &self.analysis.ast);
            let object = self.analysis.expression_id(write.object);
            if !object.is_some_and(|object| objects.contains(&object))
                || !is_hex_name(write.key)
                || !keys.insert(write.key)
                || ast::mentions(std::slice::from_ref(&value), objects, self.analysis)
            {
                break;
            }
            let Statement::ExpressionStatement(value) = value else {
                unreachable!("the value was just made a statement");
            };
            properties.push((write.key, value.unbox().expression));
        }
        properties
    }

    fn property(&self, key: &str, value: Expression<'a>) -> ObjectPropertyKind<'a> {
        let builder = &self.analysis.ast;
        let span = value.span();
        let name = Ident::from_str_in(key, builder);
        let key = PropertyKey::new_static_identifier(span, name, builder);
        ObjectPropertyKind::new_object_property(
            span,
            PropertyKind::Init,
            key,
            value,
            false,
            false,
            false,
            builder,
        )
    }

    fn member(&self, span: Span, object: Expression<'a>, key: &str) -> Expression<'a> {
        let builder = &self.analysis.ast;
        let name = Ident::from_str_in(key, builder);
        let property = IdentifierName::new(span, name, builder);
        Expression::new_static_member_expression(span, object, property, false, builder)
    }

    /// Whether `key` can be written as an identifier, as the script's names can.
    fn is_name(key: &str) -> bool {
        key != "__proto__"
            && key
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$')
            && key
                .bytes()
                .next()
                .is_some_and(|byte| !byte.is_ascii_digit())
    }
}

impl<'a> VisitMut<'a> for Restore<'_, 'a> {
    fn visit_statements(&mut self, statements: &mut ArenaVec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        let mut position = 0;
        while position < statements.len() {
            let (statement, after) = statements[position..]
                .split_first_mut()
                .expect("the position is within the list");
            position += 1;
            let Some((objects, literal)) = self.created(statement) else {
                continue;
            };
            // Only names tell which properties the literal has.
            let keys: Option<HashSet<&'a str>> = literal
                .properties
                .iter()
                .map(|property| match property {
                    ObjectPropertyKind::ObjectProperty(property) => {
                        ast::key(&property.key, property.computed)
                    }
                    ObjectPropertyKind::SpreadProperty(_) => None,
                })
                .collect();
            let Some(keys) = keys else { continue };
            let properties = self.properties(&objects, keys, after);
            let absorbed = properties.len();
            for (key, value) in properties {
                literal.properties.push(self.property(key, value));
            }
            if absorbed > 0 {
                statements.drain(position..position + absorbed);
                self.changed = true;
            }
        }
    }

    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        if let Statement::ExpressionStatement(expression) = statement
            && let Some(write) = self.write(&expression.expression)
            && Self::is_name(write.key)
        {
            let allocator = self.analysis.allocator();
            let span = expression.span;
            let object = write.object.clone_in_with_semantic_ids(allocator);
            let value = write.value.clone_in_with_semantic_ids(allocator);
            let Expression::StaticMemberExpression(member) = self.member(span, object, write.key)
            else {
                unreachable!("a member was just built");
            };
            expression.expression = Expression::new_assignment_expression(
                span,
                AssignmentOperator::Assign,
                AssignmentTarget::StaticMemberExpression(member),
                value,
                &self.analysis.ast,
            );
            self.changed = true;
        }
        walk_mut::walk_statement(self, statement);
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let span = call.span;
        let replacement = match operation(call, &self.stores) {
            Some((NEW_OBJECT, [])) => {
                let builder = &self.analysis.ast;
                Expression::new_object_expression(span, ArenaVec::new_in(builder), builder)
            }
            Some((NEW_ARRAY, [])) => {
                let builder = &self.analysis.ast;
                Expression::new_array_expression(span, ArenaVec::new_in(builder), builder)
            }
            Some((GET, [_, key]))
                if let Some(key) = key.as_expression().and_then(ast::static_str)
                    && Self::is_name(key) =>
            {
                let Some(object) = call.arguments[0].as_expression_mut() else {
                    return;
                };
                let object = object.take_in(&self.analysis.ast);
                self.member(span, object, key)
            }
            _ => return,
        };
        *expression = replacement;
        self.changed = true;
    }
}

#[cfg(test)]
mod tests {
    use crate::deobfuscate::testing;

    #[test]
    fn restores_objects_built_through_the_store() {
        let output = testing::transform(
            r#"G._s = (function () { return make(); })();
            (function () {
                function set(object, key, value) { return G._s[6](object, key, value); }
                var h, i, list;
                h = G._s[1]();
                G._s[6](h, "_0123456789abcdef01234567", 1);
                set(h, "_1123456789abcdef01234567", x.y);
                set(h, "_2123456789abcdef01234567", h);
                G._s[6](h, "_0123456789abcdef01234567", 2);
                list = G._s[2]();
                send(h, list, G._s[5](h, "_1123456789abcdef01234567"));
                var j = G._s[1]();
                G._s[6](j, "odd key", 1);
                send(j);
                var k, l = k = G._s[1]();
                set(k, "_3123456789abcdef01234567", 3);
                set(l, "_4123456789abcdef01234567", 4);
                send(k, l);
            })();"#,
        );
        testing::assert_contains(
            &output,
            &[
                "{ _0123456789abcdef01234567: 1, _1123456789abcdef01234567: x.y }",
                // An object under two names is filled through either.
                "k._3123456789abcdef01234567 = 3",
                "l._4123456789abcdef01234567 = 4",
                "h._2123456789abcdef01234567 = h",
                "h._0123456789abcdef01234567 = 2",
                "h._1123456789abcdef01234567",
                "[]",
                r#"G._s[6](j, "odd key", 1)"#,
            ],
        );
        testing::assert_lacks(&output, &["_s[1]", "_s[2]", "_s[5]"]);
    }

    #[test]
    fn leaves_other_numbered_calls() {
        let output = testing::transform("G._t[1](); G._t[5](a, 'b'); f(G._u[6](a, 'b', c));");
        testing::assert_contains(&output, &["G._t[1]()", "G._t[5]", "G._u[6]"]);
    }
}
