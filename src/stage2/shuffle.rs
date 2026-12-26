//! Results a probe reports in an order drawn for each session.
//!
//! Some probes run a fixed list of small experiments and report their results shuffled, in lists
//! that may start with a label. Their programs carry the orders as JSON,
//! `[[26,38,...],[34,0,...]]`: the `n`th result reported is that of experiment `order[n]`. Stored
//! answers keep the results in the order of the experiments.

use super::vocabulary::is_hex_name;
use crate::js::{JsObject, JsValue};

/// Orders shorter than this could be ordinary number lists.
const SHORTEST: usize = 8;

/// The orders among a probe's strings.
fn orders(features: &[String]) -> Vec<Vec<usize>> {
    let lists = features.iter().filter_map(|text| {
        // The string's length precedes it, and padding follows.
        let (start, end) = (text.find("[[")?, text.rfind("]]")? + 2);
        serde_json::from_str::<Vec<Vec<usize>>>(text.get(start..end)?).ok()
    });
    lists.flatten().filter(|order| is_order(order)).collect()
}

/// Whether `order` holds each index below its length once.
fn is_order(order: &[usize]) -> bool {
    let mut seen = vec![false; order.len()];
    order.len() >= SHORTEST
        && order.iter().all(|&index| {
            seen.get_mut(index)
                .is_some_and(|seen| !std::mem::replace(seen, true))
        })
}

/// Applies `arrange` to the results in each list in `fields` that one of the orders in `features`
/// fits, with or without a label.
fn rearrange(
    features: &[String],
    fields: &mut JsObject,
    arrange: impl Fn(&[usize], &[JsValue]) -> Vec<JsValue>,
) {
    let orders = orders(features);
    for value in fields.values_mut() {
        let Some(list) = value.as_array_mut() else {
            continue;
        };
        let mut fitting = orders.iter().filter_map(|order| {
            let label = list.len().checked_sub(order.len())?;
            let labelled = label == 1 && list[0].as_str().is_some_and(is_hex_name);
            (label == 0 || labelled).then_some((order, label))
        });
        if let (Some((order, label)), None) = (fitting.next(), fitting.next()) {
            let arranged = arrange(order, &list[label..]);
            list.splice(label.., arranged);
        }
    }
}

/// Puts reported results in the order of the experiments.
pub(super) fn restore(features: &[String], fields: &mut JsObject) {
    rearrange(features, fields, |order, reported| {
        let mut results = vec![JsValue::Undefined; reported.len()];
        for (&experiment, result) in order.iter().zip(reported) {
            results[experiment] = result.clone();
        }
        results
    });
}

/// Puts results stored in the order of the experiments in the session's order.
pub(super) fn apply(features: &[String], fields: &mut JsObject) {
    rearrange(features, fields, |order, results| {
        order.iter().map(|&index| results[index].clone()).collect()
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::json;

    #[test]
    fn results_move_between_sessions_through_the_order_of_the_experiments() {
        let program =
            |order: &[usize]| vec!["other".to_owned(), format!("\u{3}1[[3,1,2],{order:?}]\0\0")];
        let recorded: Vec<usize> = (0..40).map(|index| index * 7 % 40).collect();
        let current: Vec<usize> = (0..40).map(|index| index * 11 % 40).collect();
        let report = |order: &[usize]| {
            let results: Vec<JsValue> = order.iter().map(|index| json!(index * 10)).collect();
            JsObject::from_iter([
                ("results".to_owned(), JsValue::Array(results)),
                ("short".to_owned(), json!([1, 2, 3])),
                ("labelled".to_owned(), {
                    let label = json!("_0123456789abcdef01234567");
                    let results = order.iter().map(|index| json!(index + 1));
                    JsValue::Array(std::iter::once(label).chain(results).collect())
                }),
            ])
        };
        let mut fields = report(&recorded);
        restore(&program(&recorded), &mut fields);
        assert_eq!(fields, report(&(0..40).collect::<Vec<_>>()));
        apply(&program(&current), &mut fields);
        assert_eq!(fields, report(&current));
    }

    #[test]
    fn only_permutations_are_orders() {
        let list = |last: usize| format!("[{:?}]", (0..39).chain([last]).collect::<Vec<_>>());
        assert_eq!(orders(&[list(39)]).len(), 1);
        assert_eq!(orders(&[list(38), list(40)]).len(), 0);
    }
}
