//! Labels a probe reports from exception handlers.
//!
//! A function that reports one label when an operation succeeds and another when it throws hands
//! both to the same reporter. A probe's strings include only the first, so stored answers name the
//! second after it.

use std::collections::BTreeMap;

use super::records::Probe;
use super::vocabulary::is_hex_name;
use crate::js::{JsObject, JsValue};
use crate::listing::Index;
use crate::vm::Term;

/// Marks a stored label as the one reported when the operation of the label before it throws.
const THROWN: &str = "?thrown";

/// Maps the label each reporting function's handler reports to the one it reports otherwise.
pub(super) fn labels(index: &Index<'_>) -> Vec<(String, String)> {
    // The labels each function hands to each reporter, and whether a handler does.
    let mut reports: BTreeMap<(u32, u32), Vec<String>> = BTreeMap::new();
    for (pc, effect) in index.effects_in(..) {
        effect.visit_terms(&mut |term| {
            if let Term::Call {
                callee, arguments, ..
            } = term
                && let [label] = &arguments[..]
                && let Some((_, Term::Cell(reporter))) = index.dereference(pc, callee)
                && let Some(label) = index.text(pc, label).filter(|text| is_hex_name(text))
            {
                let labels = reports
                    .entry((index.function_at(pc).start, reporter))
                    .or_default();
                if !labels.contains(&label) {
                    labels.push(label);
                }
            }
        });
    }
    let pairs = reports.into_values().filter_map(|labels| {
        let [first, second] = <[String; 2]>::try_from(labels).ok()?;
        Some((first, second))
    });
    pairs.collect()
}

/// The pairs of `labels` that belong to a probe with these `features`, each as the label reported
/// on success and the one reported by the handler.
pub(super) fn of_probe(labels: &[(String, String)], features: &[String]) -> Vec<(String, String)> {
    let known = |label: &String| features.contains(label);
    let pairs = labels
        .iter()
        .filter_map(|(first, second)| match (known(first), known(second)) {
            (true, false) => Some((first.clone(), second.clone())),
            (false, true) => Some((second.clone(), first.clone())),
            _ => None,
        });
    pairs.collect()
}

/// Whether `value` is a stored label that a handler reported.
pub(super) fn is_thrown(value: &JsValue) -> bool {
    value.as_str().is_some_and(|text| text.ends_with(THROWN))
}

fn rename(fields: &mut JsObject, name: impl Fn(&str) -> Option<String>) {
    for value in fields.values_mut() {
        if let JsValue::String(text) = value
            && let Some(renamed) = name(text)
        {
            *text = renamed;
        }
    }
}

/// Names the handler labels in a record after the labels they replace.
pub(super) fn restore(probe: &Probe, fields: &mut JsObject) {
    rename(fields, |text| {
        let (reported, _) = probe.thrown.iter().find(|(_, thrown)| thrown == text)?;
        Some(format!("{reported}{THROWN}"))
    });
}

/// Replaces stored handler labels with the ones this session's program reports.
pub(super) fn apply(probe: &Probe, fields: &mut JsObject) {
    rename(fields, |text| {
        let reported = text.strip_suffix(THROWN)?;
        let (_, thrown) = probe.thrown.iter().find(|(label, _)| label == reported)?;
        Some(thrown.clone())
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::json;

    #[test]
    fn a_probes_labels_pair_with_the_ones_its_handlers_report() {
        let [reported, thrown, other, unrelated] = ["a", "b", "c", "d"].map(str::to_owned);
        let labels = [
            (reported.clone(), thrown.clone()),
            (other.clone(), unrelated.clone()),
        ];
        let expected = [(reported.clone(), thrown.clone())];
        assert_eq!(of_probe(&labels, std::slice::from_ref(&reported)), expected);
        // The handler's label may come first in the program.
        assert_eq!(
            of_probe(&labels, std::slice::from_ref(&thrown)),
            [(thrown.clone(), reported.clone())]
        );
        // Strings that include both leave neither to be found.
        assert!(of_probe(&labels, &[reported, thrown]).is_empty());
        assert!(is_thrown(&json!(format!("{other}{THROWN}"))));
        assert!(!is_thrown(&json!(other)));
    }
}
