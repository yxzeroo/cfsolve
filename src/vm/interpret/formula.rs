//! Integer formulas captured from scripts, evaluated with JavaScript's number semantics.
//!
//! The obfuscator varies the arithmetic of some helpers per build. A [`super::pattern`]
//! template captures such arithmetic as a formula over named inputs instead of fixing it.

use oxc::ast::ast::{Expression, IdentifierReference};
use oxc::syntax::operator::BinaryOperator;

use crate::js;

/// An expression of numeric literals, named inputs, and arithmetic or bitwise operators.
#[derive(Clone)]
pub(super) enum Formula<K = String> {
    Number(f64),
    Input(K),
    Binary {
        operator: BinaryOperator,
        left: Box<Formula<K>>,
        right: Box<Formula<K>>,
    },
}

impl Formula {
    /// Compiles `expression`, with each subexpression in the form `normal` gives it, naming each
    /// identifier with `name`. Returns `None` for anything outside the supported forms.
    pub(super) fn compile<'e>(
        expression: &'e Expression<'e>,
        normal: &impl Fn(&'e Expression<'e>) -> &'e Expression<'e>,
        name: &impl Fn(&IdentifierReference<'_>) -> Option<String>,
    ) -> Option<Self> {
        let compile = |expression| Self::compile(expression, normal, name);
        Some(match normal(expression).without_parentheses() {
            Expression::NumericLiteral(number) => Self::Number(number.value),
            Expression::Identifier(identifier) => Self::Input(name(identifier)?),
            Expression::BinaryExpression(binary) if js::is_integer_operator(binary.operator) => {
                Self::Binary {
                    operator: binary.operator,
                    left: Box::new(compile(&binary.left)?),
                    right: Box::new(compile(&binary.right)?),
                }
            }
            _ => return None,
        })
    }

    /// Resolve names once, before evaluating a formula for each byte.
    pub(super) fn bind(self, inputs: &[&str]) -> Option<Formula<usize>> {
        let slot = |name: &str| inputs.iter().position(|&input| input == name);
        Some(match self {
            Self::Number(n) => Formula::Number(n),
            Self::Input(name) => Formula::Input(slot(&name)?),
            Self::Binary {
                operator,
                left,
                right,
            } => Formula::Binary {
                operator,
                left: Box::new(left.bind(inputs)?),
                right: Box::new(right.bind(inputs)?),
            },
        })
    }
}

impl Formula<usize> {
    pub(super) fn evaluate(&self, inputs: &[f64]) -> Option<f64> {
        Some(match self {
            Self::Number(number) => *number,
            Self::Input(name) => *inputs.get(*name)?,
            Self::Binary {
                operator,
                left,
                right,
            } => js::arithmetic(*operator, left.evaluate(inputs)?, right.evaluate(inputs)?)?,
        })
    }
}
