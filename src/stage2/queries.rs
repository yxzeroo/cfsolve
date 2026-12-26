//! Listing queries for challenge-specific reads: challenge options and record clock marks.

use anyhow::{Context, Result, ensure};
use oxc::syntax::operator::BinaryOperator;

use crate::candidates;
use crate::js::{JsValue, json};
use crate::listing::fold::DECODER_CELL;
use crate::listing::query::Store;
use crate::listing::{self, Index};
use crate::vm::{Constant, Term};

/// The challenge option `term` reads at `pc`: `name` in `window._cf_chl_opt[name]`.
#[must_use]
pub(crate) fn option_read(index: &Index<'_>, pc: u32, term: &Term) -> Option<String> {
    let option = index.member(pc, term)?;
    let options = index.member(option.pc, &option.object)?;
    (options.key == "_cf_chl_opt").then_some(option.key)
}

/// The literal `term` holds at `pc`: a constant, a string the program decodes with `pool`, or
/// `JSON.parse` of either.
#[must_use]
pub(crate) fn literal(index: &Index<'_>, pool: &str, pc: u32, term: &Term) -> Option<JsValue> {
    let (at, value) = index.dereference(pc, term)?;
    match value {
        Term::Const(Constant::String(text)) => Some(json!(text)),
        Term::Const(Constant::Bool(value)) => Some(json!(value)),
        Term::Const(Constant::Number(value)) => Some(json!(value)),
        Term::Call {
            callee, arguments, ..
        } => {
            let argument = arguments.first()?;
            if let Some((_, Term::Cell(DECODER_CELL))) = index.dereference(at, &callee) {
                let descriptor = index.text(at, argument)?;
                return Some(json!(listing::decode_string(&descriptor, pool).ok()?));
            }
            let parsed = index.method(at, &callee).as_deref() == Some("parse");
            let text = parsed.then(|| literal(index, pool, at, argument))??;
            serde_json::from_str(text.as_str()?).ok()
        }
        _ => None,
    }
}

/// The operands `term` adds up at `pc`, outermost left first, each with where it is read.
#[must_use]
pub(crate) fn summands(index: &Index<'_>, pc: u32, term: &Term) -> Vec<(u32, Term)> {
    let mut summands = Vec::new();
    let mut pending = vec![(pc, term.clone())];
    while let Some((pc, term)) = pending.pop() {
        match index.dereference(pc, &term) {
            Some((at, Term::Binary(BinaryOperator::Addition, left, right))) => {
                pending.push((at, *right));
                pending.push((at, *left));
            }
            _ => summands.push((pc, term)),
        }
    }
    summands
}

/// Finds a record's start, finish, and duration stores. Uses the first `finished - started`
/// store in program order and the stores supplying its operands.
pub(crate) fn clock_marks<'s>(index: &Index<'_>, stores: &[&'s Store]) -> Result<[&'s Store; 3]> {
    // Where a value comes from, or the value itself when its assignment is unknown.
    let source = |pc: u32, term: &Term| match index.dereference(pc, term) {
        Some((at, term)) => (Some(at), term),
        None => (None, term.clone()),
    };
    let (duration, finished, started) = stores
        .iter()
        .find_map(|store| match source(store.pc, &store.value) {
            (Some(at), Term::Binary(BinaryOperator::Subtraction, finished, started)) => {
                Some((*store, source(at, &finished), source(at, &started)))
            }
            _ => None,
        })
        .context("record duration field not found")?;
    let writing = |operand: (Option<u32>, Term)| -> Vec<&'s Store> {
        stores
            .iter()
            .copied()
            .filter(|store| source(store.pc, &store.value) == operand)
            .collect()
    };
    let started = candidates::exactly_one(writing(started), "record start mark")?;
    let finished = candidates::exactly_one(writing(finished), "record finish mark")?;
    ensure!(
        started.key != finished.key,
        "record needs two wall-clock marks"
    );
    Ok([started, finished, duration])
}
