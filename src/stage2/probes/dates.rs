//! Calendar operations used by the date-parsing probe, in the host time zone.

use std::collections::HashMap;
use std::sync::LazyLock;

use anyhow::{Context, Result};
use chrono::{DateTime, Local, NaiveDate, NaiveTime, TimeZone, Utc};
use chrono_tz::Tz;
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};

use crate::engine::Engine;
use crate::js::{JsObject, json};
use crate::stage2::analysis::recognize::ProbeView;
use crate::stage2::reference;
use crate::vm::field_name;

/// The historical years the probe parses.
const YEARS: [i32; 5] = [999, 1060, 1937, 1945, 1989];

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Fields {
    /// The field reporting each historical year's parsing difference, in program order.
    pub years: IndexMap<String, i32>,
    /// Whether the probe also stores a new document's `lastModified` and the current time, as
    /// builds since 9bc446e81c12 do.
    #[serde(default)]
    pub modified: bool,
}

/// What a probe's `DateTimeFormat` writes before the zone's name. It formats the month and the zone
/// of December 29, 1989.
pub(crate) const ZONE_TEXT: &str = "December at ";

/// Zone names as English browsers write them for that date, with the IANA zones each names.
/// Generated with ICU, for every zone of the tz database.
const ZONE_NAMES: &str = include_str!("zone_names.json");

/// That probe's text in the host time zone, so that it agrees with the zone reported elsewhere.
pub(crate) fn zone_text() -> Result<String> {
    let zone = iana_time_zone::get_timezone().context("reading the host IANA time zone")?;
    let offset = Local::now().offset().local_minus_utc() / 60;
    Ok(format!("{ZONE_TEXT}{}", zone_name(&zone, offset)))
}

/// The name of the IANA zone `zone`, or its `offset` in minutes, which browsers write for zones
/// without a name.
fn zone_name(zone: &str, offset: i32) -> String {
    static NAMES: LazyLock<HashMap<String, String>> = LazyLock::new(|| {
        let names: HashMap<String, Vec<String>> =
            serde_json::from_str(ZONE_NAMES).expect("the zone names are valid");
        let names = names.into_iter();
        names
            .flat_map(|(name, zones)| zones.into_iter().map(move |zone| (zone, name.clone())))
            .collect()
    });
    NAMES.get(zone).cloned().unwrap_or_else(|| {
        let sign = if offset < 0 { '-' } else { '+' };
        let minutes = offset.unsigned_abs();
        format!("GMT{sign}{:02}:{:02}", minutes / 60, minutes % 60)
    })
}

impl Fields {
    /// Collects date-parsing results for the current time in the host time zone, using
    /// `engine`'s rules.
    pub fn collect(&self, now_ms: i64, engine: Engine) -> Result<JsObject> {
        let now = DateTime::from_timestamp_millis(now_ms).context("the probe starts at no date")?;
        let name = iana_time_zone::get_timezone().context("reading the host IANA time zone")?;
        // Windows does not know offsets from before standard time, which browsers report.
        match name.parse::<Tz>() {
            Ok(zone) => self.collect_in(&zone, &name, now, engine),
            Err(_) => self.collect_in(&Local, &name, now, engine),
        }
    }

    /// Collects dates in `zone` at `now`, reporting the zone as `name`.
    fn collect_in<Z: TimeZone>(
        &self,
        zone: &Z,
        name: &str,
        now: DateTime<Utc>,
        engine: Engine,
    ) -> Result<JsObject> {
        use chrono::Offset;

        let mut result = JsObject::new();
        for (field, &year) in &self.years {
            // V8 parses both three-digit year forms as local dates, so their difference is
            // zero. JavaScriptCore parses them like four-digit years, whose ISO form uses UTC
            // and slash form local time.
            let minutes = if year == 999 && engine == Engine::Chromium {
                0
            } else {
                let date = NaiveDate::from_ymd_opt(year, 12, 1)
                    .context("invalid historical probe date")?;
                -local_minus_utc_minutes(zone, date)?
            };
            result.insert(field.clone(), json!(minutes));
        }
        // JSON.stringify(new Date()) supplies the UTC date, which is then parsed twice:
        // mm/dd/yyyy in the local zone and yyyy-mm-dd in UTC.
        result.insert(
            reference::DATES_TODAY.to_owned(),
            json!(local_minus_utc_minutes(zone, now.date_naive())?),
        );
        result.insert(
            reference::DATES_OFFSET.to_owned(),
            json!(-now.with_timezone(zone).offset().fix().local_minus_utc() / 60),
        );
        result.insert(reference::DATES_ZONE.to_owned(), json!(name));
        if self.modified {
            // A document without a Last-Modified header reports the current local time.
            let local = now.with_timezone(zone);
            result.insert(
                reference::DATES_LAST_MODIFIED.to_owned(),
                json!(local.naive_local().format("%m/%d/%Y %H:%M:%S").to_string()),
            );
            result.insert(
                reference::DATES_NOW.to_owned(),
                json!(now.timestamp_millis()),
            );
        }
        Ok(result)
    }
}

fn local_minus_utc_minutes<Z: TimeZone>(zone: &Z, date: NaiveDate) -> Result<i64> {
    let midnight = date.and_time(NaiveTime::MIN);
    let local = zone
        .from_local_datetime(&midnight)
        .earliest()
        .context("local midnight does not exist")?;
    Ok((local.timestamp_millis() - midnight.and_utc().timestamp_millis()) / 60000)
}

/// Recovers output fields for the five historical years. Each field name precedes its year in
/// the probe's strings, unless the build numbers its result fields. Those builds report the years
/// first, in order, and pass them to a helper as numbers.
pub(crate) fn recognize(probe: &ProbeView<'_>) -> Option<Fields> {
    let strings = &probe.strings;
    let outputs = [
        reference::DATES_TODAY,
        reference::DATES_OFFSET,
        reference::DATES_ZONE,
    ];
    if !(strings.has("getTimezoneOffset") && strings.stores_all(&outputs)) {
        return None;
    }
    let years: IndexMap<String, i32> = strings
        .features()
        .windows(2)
        .filter_map(|pair| {
            let year: i32 = pair[1].parse().ok()?;
            (YEARS.contains(&year) && strings.stores(&pair[0])).then(|| (pair[0].clone(), year))
        })
        .collect();
    let numbered: IndexMap<String, i32> = (0..)
        .map(field_name)
        .zip(YEARS)
        .filter(|(field, _)| strings.stores(field))
        .collect();
    let years = if years.is_empty() { numbered } else { years };
    let modified = strings.has("lastModified")
        && strings.stores_all(&[reference::DATES_LAST_MODIFIED, reference::DATES_NOW]);
    (years.len() == YEARS.len()).then_some(Fields { years, modified })
}

#[cfg(test)]
mod tests {
    use chrono::FixedOffset;

    use super::*;
    use crate::js::{self, JsValue};

    #[test]
    fn names_zones_as_browsers_do() {
        for (zone, offset, name) in [
            ("UTC", 0, "Coordinated Universal Time"),
            ("America/New_York", -300, "Eastern Standard Time"),
            // It is summer there in December.
            ("Australia/Sydney", 600, "Australian Eastern Daylight Time"),
            ("Asia/Calcutta", 330, "India Standard Time"),
            ("Asia/Kolkata", 330, "India Standard Time"),
            ("Nowhere/Land", -210, "GMT-03:30"),
        ] {
            assert_eq!(zone_name(zone, offset), name, "{zone}");
        }
        assert!(zone_text().unwrap().starts_with(ZONE_TEXT));
    }

    fn fields() -> Fields {
        js::from_value(json!({"years": {"legacy": 999, "old": 1060, "winter": 1989}})).unwrap()
    }

    #[test]
    fn offsets_count_minutes_west_of_utc_in_each_engine() {
        let zone = FixedOffset::west_opt(5 * 3600).unwrap();
        let now = DateTime::from_timestamp_millis(1791160488831).unwrap();
        let collect = |engine| fields().collect_in(&zone, "Etc/GMT+5", now, engine);
        assert_eq!(
            JsValue::Object(collect(Engine::Chromium).unwrap()),
            json!({"legacy":0, "old":-300, "winter":-300, (reference::DATES_TODAY):300,
                (reference::DATES_OFFSET):300, (reference::DATES_ZONE):"Etc/GMT+5"})
        );
        // iOS Safari in New York reports the zone's mean time for both historical years.
        let webkit = collect(Engine::WebKit).unwrap();
        assert_eq!(webkit["legacy"], -300);
        assert_eq!(webkit["legacy"], webkit["old"]);
    }

    /// Recorded in New York and in Shanghai.
    #[test]
    fn historical_offsets_are_the_zones_mean_time() {
        let now = DateTime::from_timestamp_millis(1791160488831).unwrap();
        for (zone, old, winter, today) in [
            (Tz::America__New_York, -296, -300, 240),
            (Tz::Asia__Shanghai, 485, 480, -480),
        ] {
            let result = fields()
                .collect_in(&zone, zone.name(), now, Engine::Chromium)
                .unwrap();
            assert_eq!(result["legacy"], 0);
            assert_eq!(result["old"], old);
            assert_eq!(result["winter"], winter);
            assert_eq!(result[reference::DATES_TODAY], today);
            assert_eq!(result[reference::DATES_OFFSET], today);
        }
        assert!(
            fields()
                .collect(now.timestamp_millis(), Engine::Chromium)
                .is_ok()
        );
    }
}
