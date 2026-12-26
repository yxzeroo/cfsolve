//! Measurements that differ between recordings of one device, such as durations and memory use.
//!
//! Stored answers keep the values of every recording, so that a session reports a likely
//! measurement rather than always the same one.

use std::collections::BTreeMap;

use super::vocabulary::is_hex_name;
use crate::js::{JsObject, JsValue, json};
use crate::performance_clock::PerformanceClock;
use crate::random_id::below;

/// The recorded values of each field of a probe's record that varies.
pub(super) type Samples = BTreeMap<String, Vec<JsValue>>;

/// Lists of at least this many numbers mix the recordings; shorter ones keep related numbers
/// together.
const INDEPENDENT: usize = 32;
/// How far memory use strays from a recording, in bytes.
const MEMORY_SPREAD: u64 = 2_000_000;
/// The features of the probe that times console calls, whose readings are on the page's clock.
const CONSOLE_FORMAT: &str = "%c%o";

/// Whether two recordings' values measure the same thing: numbers, lists of as many numbers, or
/// lists of as many byte counts.
fn comparable(first: &JsValue, second: &JsValue) -> bool {
    match (first, second) {
        (JsValue::Number(_), JsValue::Number(_)) => true,
        (JsValue::Array(first), JsValue::Array(second)) => {
            let all = |test: fn(&JsValue) -> bool| first.iter().chain(second).all(test);
            // A timing list has nulls for what the browser lacks.
            let timed = first
                .iter()
                .any(|value| matches!(value, JsValue::Number(_)));
            first.len() == second.len()
                && !first.is_empty()
                && (timed && all(|value| matches!(value, JsValue::Number(_) | JsValue::Null))
                    || all(|value| byte_count(value).is_some()))
        }
        _ => false,
    }
}

/// The base the memory probe writes byte counts in. Its digits end at `s`; others mark a value the
/// browser did not write.
const BYTE_COUNT_RADIX: u32 = 29;

/// The byte count `value` writes.
fn byte_count(value: &JsValue) -> Option<u64> {
    let text = value
        .as_str()
        .filter(|text| (5..=8).contains(&text.len()))?;
    u64::from_str_radix(text, BYTE_COUNT_RADIX).ok()
}

/// Adds the values of `record`, another recording of `stored`, that differ from it.
pub(super) fn add(stored: &JsObject, record: &JsObject, samples: &mut Samples) {
    for (name, value) in stored {
        if let Some(other) = record.get(name)
            && other != value
            && comparable(value, other)
        {
            samples
                .entry(name.clone())
                .or_insert_with(|| vec![value.clone()])
                .push(other.clone());
        }
    }
}

/// Replaces the measurements in `fields` with ones drawn from `samples`.
pub(super) fn draw(samples: &Samples, fields: &mut JsObject) {
    for (name, values) in samples {
        let Some(field) = fields.get_mut(name) else {
            continue;
        };
        let mut drawn = values[below(values.len())].clone();
        if let JsValue::Array(list) = &mut drawn {
            if list.len() >= INDEPENDENT {
                for (index, entry) in list.iter_mut().enumerate() {
                    let recording = values[below(values.len())].as_array();
                    if let Some(value) = recording.and_then(|recording| recording.get(index)) {
                        *entry = value.clone();
                    }
                }
            } else if list.iter().all(|value| byte_count(value).is_some()) {
                stray(list);
            }
        }
        *field = drawn;
    }
}

/// Moves the memory probe's readings of the heap, each the total, the part in use and the limit.
/// Every reading moves alike, so what the probe itself allocates between them stays the same.
fn stray(list: &mut [JsValue]) {
    let offset = || below(2 * MEMORY_SPREAD as usize) as i64 - MEMORY_SPREAD as i64;
    let (total, used) = (offset(), offset());
    for reading in list.as_chunks_mut::<3>().0 {
        let [all, part, limit] = reading.each_ref().map(byte_count);
        let (Some(all), Some(part), Some(limit)) = (all, part, limit) else {
            return;
        };
        let all = all.saturating_add_signed(total).min(limit);
        let part = part.saturating_add_signed(used).min(all);
        reading[0] = json!(written(all));
        reading[1] = json!(written(part));
    }
}

/// Writes `number` as the memory probe does.
fn written(mut number: u64) -> String {
    let radix = u64::from(BYTE_COUNT_RADIX);
    let mut digits = Vec::new();
    loop {
        let digit = char::from_digit((number % radix) as u32, BYTE_COUNT_RADIX);
        digits.push(digit.expect("a digit below the radix"));
        number /= radix;
        if number == 0 {
            return digits.iter().rev().collect();
        }
    }
}

/// Moves the console probe's readings, `[start, end, duration, finish]`, to where `clock` stands
/// once the probe has started at `started_ms`.
pub(super) fn retime(
    features: &[String],
    fields: &mut JsObject,
    clock: &PerformanceClock,
    started_ms: i64,
) {
    if !features.iter().any(|text| text == CONSOLE_FORMAT) {
        return;
    }
    for value in fields.values_mut() {
        let Some(readings) = value.as_array_mut() else {
            continue;
        };
        let numbers: Option<Vec<f64>> = readings.iter().map(JsValue::as_f64).collect();
        let Some([start, end, _, finish]) = numbers.as_deref() else {
            continue;
        };
        if !(start < end && end <= finish) {
            continue;
        }
        // The probe takes a little while to reach its first reading.
        let began_us = started_ms * 1000 + 300 + below(1500) as i64;
        let at = |reading: f64| clock.at_epoch_us(began_us + ((reading - start) * 1000.0) as i64);
        let moved = [at(*start), at(*end), at(*finish)];
        for (index, reading) in [0, 1, 3].into_iter().zip(moved) {
            readings[index] = json!(reading);
        }
    }
}

/// The stored name of the field a record keeps under the `index`th name of the message format.
fn format_name(index: usize) -> String {
    format!("format:{index}")
}

/// Names the fields in `record` that `names`, the message format's own, include.
pub(super) fn name_by_format(record: &mut JsObject, names: &[String]) {
    rename(record, |name| {
        let index = names.iter().position(|known| known == name)?;
        is_hex_name(name).then(|| format_name(index))
    });
}

/// Gives fields named by the message format this session's names.
pub(super) fn name_for_session(record: &mut JsObject, names: &[String]) {
    rename(record, |name| {
        let index: usize = name.strip_prefix("format:")?.parse().ok()?;
        names.get(index).cloned()
    });
}

fn rename(record: &mut JsObject, renamed: impl Fn(&str) -> Option<String>) {
    if record.keys().any(|name| renamed(name).is_some()) {
        *record = std::mem::take(record)
            .into_iter()
            .map(|(name, value)| (renamed(&name).unwrap_or(name), value))
            .collect();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::performance_clock::Resolution;

    fn object(value: JsValue) -> JsObject {
        value.as_object().unwrap().clone()
    }

    #[test]
    fn only_differing_measurements_are_sampled() {
        let first = object(
            json!({"ms": 1.5, "same": 2, "name": "a", "sizes": ["3c823o", "7b8o19k"],
            "timings": [1, 2], "state": 4}),
        );
        let second = object(
            json!({"ms": 2.5, "same": 2, "name": "b", "sizes": ["3lf7d6", "7b8o19k"],
            "timings": [3, 4], "state": [true]}),
        );
        let mut samples = Samples::new();
        add(&first, &second, &mut samples);
        let names: Vec<&str> = samples.keys().map(String::as_str).collect();
        assert_eq!(names, ["ms", "sizes", "timings"]);
        let mut fields = first.clone();
        draw(&samples, &mut fields);
        assert_eq!(fields["name"], json!("a"));
        assert_eq!(fields["sizes"].get(1), Some(&json!("7b8o19k")));
        assert!([json!([1, 2]), json!([3, 4])].contains(&fields["timings"]));
    }

    #[test]
    fn heap_readings_move_together_in_the_probes_own_base() {
        let recorded = ["3c823o", "17m89p", "7b8o19k", "3c9cie", "1acrrr", "7b8o19k"];
        assert_eq!(byte_count(&json!("7b8o19k")), Some(4192 << 20));
        assert_eq!(
            byte_count(&json!("1oz05c")),
            None,
            "z is no digit of base 29"
        );
        let mut list = recorded.map(|text| json!(text)).to_vec();
        stray(&mut list);
        let counts: Vec<i64> = list
            .iter()
            .map(|value| byte_count(value).unwrap() as i64)
            .collect();
        let before = recorded.map(|text| byte_count(&json!(text)).unwrap() as i64);
        assert_eq!(counts[2], before[2]);
        assert_eq!(counts[3] - counts[0], before[3] - before[0]);
        assert_eq!(counts[4] - counts[1], before[4] - before[1]);
        assert_eq!(written(28 * 29 + 1), "s1");
    }

    #[test]
    fn console_readings_follow_the_session_clock() {
        let clock = PerformanceClock::from_epoch_origin(1_000_000, Resolution::ChromiumIsolated);
        let features = [CONSOLE_FORMAT.to_owned()];
        let mut fields = object(json!({"readings": [854.025, 859.46, 2.625, 859.87]}));
        retime(&features, &mut fields, &clock, 1_002_000);
        let readings: Vec<f64> = (0..4)
            .map(|index| fields["readings"].get(index).unwrap().as_f64().unwrap())
            .collect();
        assert!((2000.2..2002.0).contains(&readings[0]), "{readings:?}");
        assert!(
            (readings[1] - readings[0] - 5.435).abs() < 0.02,
            "{readings:?}"
        );
        assert_eq!(readings[2], 2.625);
    }

    #[test]
    fn fields_of_the_message_format_change_names_by_position() {
        let names = |last: &str| vec!["_".to_owned() + &"a".repeat(24), last.to_owned()];
        let (recorded, current) = (
            format!("_{}", "b".repeat(24)),
            format!("_{}", "c".repeat(24)),
        );
        let mut record = JsObject::from_iter([(recorded.clone(), json!(true))]);
        name_by_format(&mut record, &names(&recorded));
        name_for_session(&mut record, &names(&current));
        assert_eq!(record, JsObject::from_iter([(current, json!(true))]));
    }
}
