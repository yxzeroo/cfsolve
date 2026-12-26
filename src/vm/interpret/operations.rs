//! Recognizes the helpers handlers use for the program's own operations: property access, calls,
//! and operators.
//!
//! A program can run on values of a sandboxed realm, so each operation goes through a helper
//! that checks for such values and otherwise does the plain operation. Following those checks on
//! register-dependent values would split every instruction into paths that differ only in the
//! sandbox's bookkeeping. The interpreter models a machine whose values are all its own, so it
//! replaces these helpers with the operations they perform.
//!
//! Builds spell the helpers differently, so most are recognized by running them on sample values
//! and comparing the results with the operation's. Concrete operands still run the script.

use std::cell::RefCell;
use std::rc::Rc;

use oxc::ast::ast::{
    Expression, Function, IdentifierName, MemberExpression, NumericLiteral, ObjectPropertyKind,
    PropertyKey, PropertyKind, Statement,
};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::{ScopeFlags, SymbolId};
use oxc::syntax::operator::{BinaryOperator, UnaryOperator};

use super::access::Key;
use super::builtin;
use super::copies::Copies;
use super::intrinsic;
use super::run::{Evaluation, Run, Stop};
use super::semantics;
use crate::js::ast::{self, Script};
use crate::vm::session::Session;
use crate::vm::value::{Callable, Value};
use crate::vm::{HashMap, extract};

/// An operation a helper performs on the program's values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operation {
    /// `get(object, key)`
    Get,
    /// `set(object, key, value)`
    Set,
    /// `convert(value, ...)`: returns `value`, converted from the sandbox or to a primitive.
    /// The operators that use the result convert it themselves.
    Same,
    /// `callable(value)`: throws unless `value` is a function, then returns a function that
    /// calls it.
    Callable,
    /// `operate(operator, left, right)`
    Binary,
    /// `operate(operator, value)`
    Unary,
    /// `add(left, right)`
    Add,
    /// `assign(cell, value)`: stores the value and counts the change.
    SetCell,
    /// `create(cells, index)`
    NewCell,
    /// `same(left, right)`: whether two functions are the same or have the same source.
    SameFunction,
    /// `define(registers, index)`: defines an accessor for a register on the register file, for
    /// functions that read registers as properties.
    DefineRegister,
}

/// The binary operator each operator number of a helper performs, by helper address, or `None`
/// if the number has none.
pub(crate) type Operators = RefCell<HashMap<(usize, i32), Option<BinaryOperator>>>;

/// Sample operands that together tell every binary operator apart.
const PAIRS: [(Sample, Sample); 6] = [
    (Sample::Number(7.0), Sample::Number(2.0)),
    (Sample::Number(-7.0), Sample::Number(2.0)),
    (Sample::Number(2.0), Sample::Number(7.0)),
    (Sample::Number(7.0), Sample::Number(7.0)),
    (Sample::Text("7"), Sample::Number(7.0)),
    (Sample::Text("a"), Sample::Text("b")),
];

const BINARY: [BinaryOperator; 19] = [
    BinaryOperator::Equality,
    BinaryOperator::Inequality,
    BinaryOperator::StrictEquality,
    BinaryOperator::StrictInequality,
    BinaryOperator::LessThan,
    BinaryOperator::LessEqualThan,
    BinaryOperator::GreaterThan,
    BinaryOperator::GreaterEqualThan,
    BinaryOperator::Addition,
    BinaryOperator::Subtraction,
    BinaryOperator::Multiplication,
    BinaryOperator::Division,
    BinaryOperator::Remainder,
    BinaryOperator::BitwiseAnd,
    BinaryOperator::BitwiseOR,
    BinaryOperator::BitwiseXOR,
    BinaryOperator::ShiftLeft,
    BinaryOperator::ShiftRight,
    BinaryOperator::ShiftRightZeroFill,
];

const UNARY: [UnaryOperator; 5] = [
    UnaryOperator::Typeof,
    UnaryOperator::LogicalNot,
    UnaryOperator::UnaryNegation,
    UnaryOperator::BitwiseNot,
    UnaryOperator::UnaryPlus,
];

#[derive(Clone, Copy)]
enum Sample {
    Number(f64),
    Text(&'static str),
}

impl Sample {
    fn value<'a>(self) -> Value<'a> {
        match self {
            Self::Number(number) => Value::Number(number),
            Self::Text(text) => Value::string(text),
        }
    }
}

/// Finds the operation `function` performs, if it is one of the program's operations.
pub(super) fn recognize<'ast>(
    session: &Session<'ast>,
    function: &'ast Function<'ast>,
) -> Option<Operation> {
    let script = session.script;
    let probe = Probe { session, function };
    let parameters = extract::parameters(&function.params)?;
    let symbols: Vec<SymbolId> = parameters.iter().map(|name| name.symbol_id()).collect();
    let facts = Facts::of(script, function, &symbols);
    match symbols.len() {
        1 if facts.checks_callable && facts.wraps_calls => Some(Operation::Callable),
        1 | 2 if probe.converts(symbols.len()) => Some(Operation::Same),
        2 if facts.compares_sources => Some(Operation::SameFunction),
        2 if facts.sets_member => Some(Operation::SetCell),
        2 if facts.creates_element => Some(Operation::NewCell),
        2 if facts.defines_accessors => Some(Operation::DefineRegister),
        2 if probe.gets() => Some(Operation::Get),
        2 if probe.adds() => Some(Operation::Add),
        2 if probe.identified(&facts.numbers, |number| probe.unary(number).is_some()) => {
            Some(Operation::Unary)
        }
        3 if probe.sets() => Some(Operation::Set),
        3 if probe.identified(&facts.numbers, |number| probe.binary(number).is_some()) => {
            Some(Operation::Binary)
        }
        _ => None,
    }
}

impl Operation {
    /// Performs the operation if the program's values decide it, or returns `None` to follow
    /// the helper.
    pub(super) fn call<'ast>(
        self,
        run: &mut Run<'ast, '_>,
        function: &'ast Function<'ast>,
        arguments: &[Value<'ast>],
    ) -> Option<Evaluation<'ast, Value<'ast>>> {
        let symbolic = arguments.iter().any(Value::is_symbolic);
        match (self, arguments) {
            (Self::Get, [object, key]) if symbolic || is_page(object) => {
                Some(run.get(object, &Key::from(key.clone())))
            }
            (Self::Set, [object, key, value]) if symbolic || is_page(object) => {
                let set = run.set(object, &Key::from(key.clone()), value.clone());
                Some(set.map(|()| Value::Undefined))
            }
            (Self::Same, [value, ..]) if value.is_symbolic() => Some(Ok(value.clone())),
            (Self::Callable, [value]) => Some(callable(run, value)),
            (Self::Add, [left, right]) if symbolic => {
                let (left, right) = (left.clone(), right.clone());
                Some(Ok(semantics::binary_value(
                    BinaryOperator::Addition,
                    left,
                    right,
                )))
            }
            (Self::Binary, [Value::Number(number), left, right]) if symbolic => {
                let operator = operator(run.session, function, *number)?;
                let (left, right) = (left.clone(), right.clone());
                Some(Ok(semantics::binary_value(operator, left, right)))
            }
            (Self::Unary, [Value::Number(number), value]) if symbolic => {
                let session = run.session;
                let operator = Probe { session, function }.unary(*number)?;
                Some(Ok(semantics::unary_value(operator, value.clone())))
            }
            (Self::SetCell, [cell @ Value::Cell(_), value]) => {
                let set = run.set(cell, &Key::name("value"), value.clone());
                Some(set.map(|()| Value::Undefined))
            }
            (Self::NewCell, [Value::Cells, index]) => {
                let index = Key::from(index.clone());
                let set = run.set(&Value::Cells, &index, Value::Undefined);
                Some(set.map(|()| Value::Undefined))
            }
            // Only the machine's own builtins are compared with, which the program's functions
            // are taken not to be.
            (Self::SameFunction, [_, _]) if symbolic => Some(Ok(Value::Bool(false))),
            (Self::DefineRegister, [Value::Registers, _]) => Some(Ok(Value::Undefined)),
            _ => None,
        }
    }
}

/// Whether `object` stands for an object of the page, whose properties are not modeled.
fn is_page(object: &Value<'_>) -> bool {
    matches!(object, Value::Namespace(_))
}

/// `if (typeof value !== "function") throw new TypeError(); return value;`
fn callable<'ast>(run: &mut Run<'ast, '_>, value: &Value<'ast>) -> Evaluation<'ast, Value<'ast>> {
    let kind = semantics::unary_value(UnaryOperator::Typeof, value.clone());
    let other = semantics::binary_value(
        BinaryOperator::StrictInequality,
        kind,
        Value::string("function"),
    );
    if run.decide(&other) {
        let error = run.construct(builtin::member("", "TypeError"), Vec::new())?;
        return Err(Stop::throw(error));
    }
    Ok(value.clone())
}

/// The operator `number` selects in the unary operation helper `function`.
pub(super) fn unary_operator<'ast>(
    session: &Session<'ast>,
    function: &'ast Function<'ast>,
    number: f64,
) -> Option<UnaryOperator> {
    Probe { session, function }.unary(number)
}

/// The operator `number` selects in the binary operation helper `function`.
pub(super) fn operator<'ast>(
    session: &Session<'ast>,
    function: &'ast Function<'ast>,
    number: f64,
) -> Option<BinaryOperator> {
    let key = (intrinsic::address(function), number as i32);
    if let Some(known) = session.operators.borrow().get(&key) {
        return *known;
    }
    let operator = Probe { session, function }.binary(number).or_else(|| {
        // `instanceof` accepts no sample operands. It is the one operator the helper spells out
        // through `Symbol.hasInstance`.
        let facts = Facts::of(session.script, function, &[]);
        (facts.numbers.contains(&number) && facts.tests_instances)
            .then_some(BinaryOperator::Instanceof)
    });
    session.operators.borrow_mut().insert(key, operator);
    operator
}

/// Runs a helper on sample values.
struct Probe<'session, 'ast> {
    session: &'session Session<'ast>,
    function: &'ast Function<'ast>,
}

impl<'ast> Probe<'_, 'ast> {
    /// The helper's result, if it returns without effects or register-dependent choices.
    fn call(&self, arguments: Vec<Value<'ast>>) -> Option<Value<'ast>> {
        let copies = Some(Copies::default());
        let mut run = Run::new(self.session, &[], Vec::new(), copies);
        let callable = Callable::Script {
            name: None,
            function: self.function,
            scope: None,
        };
        let outcome = run.invoke(&callable, Value::Undefined, arguments);
        let plain = run.effects.is_empty() && run.branches.decided == 0;
        for scope in run.scopes() {
            scope.borrow_mut().variables.clear();
        }
        outcome.ok().filter(|value| plain && !value.is_symbolic())
    }

    fn returns(&self, arguments: Vec<Value<'ast>>, expected: &Value<'ast>) -> bool {
        self.call(arguments)
            .is_some_and(|value| semantics::same_value_zero(&value, expected) == Some(true))
    }

    fn gets(&self) -> bool {
        let object = || object(&[("k", 7.0), ("l", 8.0)]);
        let array = Value::array(vec![Value::Number(5.0), Value::Number(6.0)]);
        self.returns(vec![object(), Value::string("k")], &Value::Number(7.0))
            && self.returns(vec![object(), Value::string("l")], &Value::Number(8.0))
            && self.returns(vec![array, Value::Number(1.0)], &Value::Number(6.0))
            && self.returns(
                vec![Value::string("abc"), Value::string("length")],
                &Value::Number(3.0),
            )
    }

    fn sets(&self) -> bool {
        ["k", "new"].iter().all(|key| {
            let object = object(&[("k", 7.0)]);
            let arguments = vec![object.clone(), Value::string(key), Value::Number(9.0)];
            self.call(arguments).is_some()
                && matches!(&object, Value::Object(properties)
                if properties.borrow().iter().any(|(name, value)| {
                    name == key && matches!(value, Value::Number(9.0))
                }))
        })
    }

    /// Whether a helper of one value, or of a value and a conversion hint, returns numbers
    /// unchanged and converts other primitives at most to numbers.
    fn converts(&self, parameters: usize) -> bool {
        let call = |value: Value<'ast>| {
            let mut arguments = vec![value];
            arguments.resize(parameters, Value::string("number"));
            self.call(arguments)
        };
        let same = |value: Value<'ast>, converted: Option<f64>| {
            call(value.clone()).is_some_and(|result| {
                semantics::same_value_zero(&result, &value) == Some(true)
                    || converted.is_some_and(|number| {
                        semantics::same_value_zero(&result, &Value::Number(number)) == Some(true)
                    })
            })
        };
        same(Value::Number(5.5), None)
            && same(Value::Number(-3.0), None)
            && same(Value::string("a"), Some(f64::NAN))
            && same(Value::Undefined, Some(f64::NAN))
            && same(Value::Null, Some(0.0))
            && same(Value::Bool(true), Some(1.0))
    }

    fn adds(&self) -> bool {
        let number = Value::Number;
        self.returns(vec![number(7.0), number(2.0)], &number(9.0))
            && self.returns(
                vec![Value::string("a"), Value::string("b")],
                &Value::string("ab"),
            )
            && self.returns(vec![Value::string("a"), number(1.0)], &Value::string("a1"))
    }

    /// Whether at least three of a helper's numbers select an operator.
    fn identified(&self, numbers: &[f64], selects: impl Fn(f64) -> bool) -> bool {
        numbers.iter().filter(|number| selects(**number)).count() >= 3
    }

    fn unary(&self, number: f64) -> Option<UnaryOperator> {
        let samples = [Sample::Number(5.5), Sample::Text("3")];
        let results: Vec<Value<'ast>> = samples
            .iter()
            .map(|sample| self.call(vec![Value::Number(number), sample.value()]))
            .collect::<Option<_>>()?;
        UNARY.into_iter().find(|operator| {
            samples.iter().zip(&results).all(|(sample, result)| {
                let expected = semantics::unary_value(*operator, sample.value());
                semantics::same_value_zero(&expected, result) == Some(true)
            })
        })
    }

    fn binary(&self, number: f64) -> Option<BinaryOperator> {
        let results: Vec<Value<'ast>> = PAIRS
            .iter()
            .map(|(left, right)| {
                self.call(vec![Value::Number(number), left.value(), right.value()])
            })
            .collect::<Option<_>>()?;
        BINARY.into_iter().find(|operator| {
            PAIRS.iter().zip(&results).all(|((left, right), result)| {
                let expected = semantics::binary_value(*operator, left.value(), right.value());
                semantics::same_value_zero(&expected, result) == Some(true)
            })
        })
    }
}

fn object<'a>(properties: &[(&str, f64)]) -> Value<'a> {
    let properties = properties
        .iter()
        .map(|&(name, value)| (name.to_owned(), Value::Number(value)))
        .collect();
    Value::Object(Rc::new(RefCell::new(properties)))
}

/// What a helper's syntax says about it.
#[derive(Default)]
struct Facts {
    /// The integers it mentions, which operation helpers compare their operator number with.
    numbers: Vec<f64>,
    /// Throws from its first `if`, whose test reads `typeof` of a parameter.
    checks_callable: bool,
    /// Creates an object with an `apply` method, a proxy handler for calls.
    wraps_calls: bool,
    /// Returns `source(<first parameter>) === source(<second parameter>)` from a `try`.
    compares_sources: bool,
    /// `<first parameter>.<name> = <second parameter>` in its body.
    sets_member: bool,
    /// `<first parameter>[<second parameter>] = { ... }` in its body.
    creates_element: bool,
    /// Creates an object with `get` and `set` methods.
    defines_accessors: bool,
    /// Mentions `hasInstance`.
    tests_instances: bool,
}

impl Facts {
    fn of(script: Script<'_>, function: &Function<'_>, parameters: &[SymbolId]) -> Self {
        let mut facts = Self::default();
        let Some(body) = function.body.as_deref() else {
            return facts;
        };
        let refers = |expression: &Expression<'_>, index: usize| {
            parameters
                .get(index)
                .is_some_and(|&parameter| script.refers_to(expression, parameter))
        };
        let mut checks = body
            .statements
            .iter()
            .filter_map(|statement| match statement {
                Statement::IfStatement(branch) => Some(branch),
                _ => None,
            });
        facts.checks_callable = checks.next().is_some_and(|branch| {
            branch.alternate.is_none()
                && throws(&branch.consequent)
                && tests_callable(&branch.test, &|expression| refers(expression, 0))
        });
        for statement in &body.statements {
            if let Statement::TryStatement(attempt) = statement
                && let [Statement::ReturnStatement(returned)] = &attempt.block.body[..]
                && let Some(Expression::BinaryExpression(binary)) = &returned.argument
                && binary.operator == BinaryOperator::StrictEquality
                && let Some((left, [first])) = ast::direct_call(&binary.left)
                && let Some((right, [second])) = ast::direct_call(&binary.right)
            {
                facts.compares_sources |= script.binding(left) == script.binding(right)
                    && refers(ast::argument_expression(first), 0)
                    && refers(ast::argument_expression(second), 1);
            }
            let Statement::ExpressionStatement(statement) = statement else {
                continue;
            };
            let Expression::AssignmentExpression(assignment) = &statement.expression else {
                continue;
            };
            let Some(target) = assignment.left.as_member_expression() else {
                continue;
            };
            if !refers(target.object(), 0) {
                continue;
            }
            match target {
                MemberExpression::ComputedMemberExpression(member) => {
                    facts.creates_element |= refers(&member.expression, 1)
                        && matches!(&assignment.right, Expression::ObjectExpression(_));
                }
                _ => facts.sets_member |= refers(&assignment.right, 1),
            }
        }
        facts.visit_function(function, ScopeFlags::Function);
        facts
    }
}

impl<'a> Visit<'a> for Facts {
    fn visit_numeric_literal(&mut self, literal: &NumericLiteral<'a>) {
        if literal.value.fract() == 0.0
            && (0.0..256.0).contains(&literal.value)
            && !self.numbers.contains(&literal.value)
        {
            self.numbers.push(literal.value);
        }
    }

    fn visit_identifier_name(&mut self, name: &IdentifierName<'a>) {
        self.tests_instances |= name.name == "hasInstance";
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if let Expression::ObjectExpression(object) = expression {
            let methods: Vec<&str> = object
                .properties
                .iter()
                .filter_map(|property| match property {
                    ObjectPropertyKind::ObjectProperty(property)
                        if property.method && property.kind == PropertyKind::Init =>
                    {
                        match &property.key {
                            PropertyKey::StaticIdentifier(name) => Some(name.name.as_str()),
                            _ => None,
                        }
                    }
                    _ => None,
                })
                .collect();
            self.wraps_calls |= methods.contains(&"apply");
            self.defines_accessors |= methods.contains(&"get") && methods.contains(&"set");
        }
        walk::walk_expression(self, expression);
    }
}

/// Whether `statement` only throws.
fn throws(statement: &Statement<'_>) -> bool {
    match statement {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(block) => matches!(&block.body[..], [only] if throws(only)),
        _ => false,
    }
}

/// Whether `test` compares `typeof <value>` with `"function"`, possibly negated, for a value
/// `is_value` accepts.
fn tests_callable(test: &Expression<'_>, is_value: &dyn Fn(&Expression<'_>) -> bool) -> bool {
    match test.without_parentheses() {
        Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
            tests_callable(&unary.argument, is_value)
        }
        Expression::BinaryExpression(binary) if binary.operator.is_equality() => {
            let kind = |expression: &Expression<'_>| {
                matches!(expression.without_parentheses(), Expression::UnaryExpression(unary)
                    if unary.operator == UnaryOperator::Typeof && is_value(&unary.argument))
            };
            let function =
                |expression: &Expression<'_>| ast::static_str(expression) == Some("function");
            (kind(&binary.left) && function(&binary.right))
                || (function(&binary.left) && kind(&binary.right))
        }
        _ => false,
    }
}
