//! Reads messages back into payloads, for the capture proxy.
//!
//! The format does not spell everything out: a value the schema has no type for reads back as
//! `null`, and fields the payload left out stay out.

use anyhow::{Context, Result, bail, ensure};

use super::{
    Any, Fields, HEADER, HEADER_LENGTH, Hint, Key, Part, Results, Schema, Serializer, Table, tag,
};
use crate::js::{JsObject, JsValue};
use crate::vm::field_name;

/// The unread rest of a message.
struct Input<'message>(&'message [u8]);

impl<'message> Input<'message> {
    fn take(&mut self, count: usize) -> Result<&'message [u8]> {
        let (taken, rest) = self
            .0
            .split_at_checked(count)
            .with_context(|| format!("the message ends {count} bytes early"))?;
        self.0 = rest;
        Ok(taken)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        Ok(self.take(N)?.try_into().expect("N bytes were taken"))
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.array::<1>()?[0])
    }

    fn flag(&mut self) -> Result<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            other => bail!("a flag is {other}"),
        }
    }

    fn count(&mut self) -> Result<usize> {
        Ok(usize::from(u16::from_le_bytes(self.array()?)))
    }

    fn text(&mut self, length: usize) -> Result<JsValue> {
        let text = std::str::from_utf8(self.take(length)?).context("a text is not UTF-8")?;
        Ok(JsValue::String(text.to_owned()))
    }
}

impl Schema {
    /// Reads a value, or `undefined` if the message says it is absent.
    fn read(&self, input: &mut Input<'_>) -> Result<JsValue> {
        Ok(match self {
            Self::U8 => JsValue::Number(input.byte()?.into()),
            Self::U16 => JsValue::Number(u16::from_le_bytes(input.array()?).into()),
            Self::U32 => JsValue::Number(u32::from_le_bytes(input.array()?).into()),
            Self::I32 => JsValue::Number(i32::from_le_bytes(input.array()?).into()),
            Self::U64 => JsValue::Number(u64::from_le_bytes(input.array()?) as f64),
            Self::I64 => JsValue::Number(i64::from_le_bytes(input.array()?) as f64),
            Self::F64 => JsValue::Number(f64::from_le_bytes(input.array()?)),
            Self::Bool => JsValue::Bool(input.flag()?),
            Self::Text(_) => {
                let length = input.count()?;
                input.text(length)?
            }
            Self::Blob(_) => {
                let (mut length, mut shift) = (0usize, 0);
                loop {
                    let byte = input.byte()?;
                    ensure!(shift < 35, "a text's length is too long");
                    length |= usize::from(byte & 127) << shift;
                    shift += 7;
                    if byte & 128 == 0 {
                        break;
                    }
                }
                input.text(length)?
            }
            Self::Checked(schema) => schema.read(input)?,
            Self::Any(any) => any.read(&any.hint, input)?,
            Self::Optional { value, .. } => {
                if input.flag()? {
                    value.read(input)?
                } else {
                    JsValue::Undefined
                }
            }
            Self::List { item, .. } => {
                let count = input.count()?;
                JsValue::Array(
                    (0..count)
                        .map(|_| item.read(input))
                        .collect::<Result<_>>()?,
                )
            }
            Self::Struct { fields, tag } => {
                if let Some(tag) = tag {
                    expect_tag(*tag, input)?;
                }
                read_fields(fields, input, Vec::new())?
            }
            Self::Union(variants) => {
                let chosen = input.byte()?;
                let (_, fields) = variants
                    .iter()
                    .find(|(tag, _)| *tag == chosen)
                    .with_context(|| format!("no variant has tag {chosen}"))?;
                read_fields(fields, input, vec![JsValue::Number(chosen.into())])?
            }
        })
    }
}

fn expect_tag(tag: u8, input: &mut Input<'_>) -> Result<()> {
    let read = input.byte()?;
    ensure!(read == tag, "a part has tag {read}, not {tag}");
    Ok(())
}

/// Reads fields into the value they were read from: itself, an array, or an object. `items`
/// holds the array's elements known already.
fn read_fields(fields: &Fields, input: &mut Input<'_>, mut items: Vec<JsValue>) -> Result<JsValue> {
    let mut object = JsObject::new();
    for (key, schema) in fields {
        let value = schema
            .read(input)
            .with_context(|| format!("reading field {key:?}"))?;
        match key {
            Key::Whole => return Ok(value),
            Key::Index(index) => {
                if items.len() <= *index {
                    items.resize(index + 1, JsValue::Undefined);
                }
                items[*index] = value;
            }
            Key::Name(name) => {
                if !value.is_undefined() {
                    object.insert(name.clone(), value);
                }
            }
        }
    }
    Ok(if object.is_empty() {
        JsValue::Array(items)
    } else {
        JsValue::Object(object)
    })
}

impl Any {
    fn read(&self, hint: &Hint, input: &mut Input<'_>) -> Result<JsValue> {
        let read = input.byte()?;
        let kind = self
            .tags
            .iter()
            .position(|&tag| tag == read)
            .with_context(|| format!("no type has tag {read}"))?;
        Ok(match kind {
            tag::BOOL => JsValue::Bool(input.flag()?),
            tag::UNSIGNED => JsValue::Number(u64::from_le_bytes(input.array()?) as f64),
            tag::INT32 => JsValue::Number(i32::from_le_bytes(input.array()?).into()),
            tag::DOUBLE => JsValue::Number(f64::from_le_bytes(input.array()?)),
            tag::SIGNED => JsValue::Number(i64::from_le_bytes(input.array()?) as f64),
            tag::TEXT => {
                let length = input.count()?;
                input.text(length)?
            }
            tag::ARRAY => {
                let count = input.count()?;
                let items = (0..count).map(|index| {
                    let hint = match hint {
                        Hint::Each(hint) => hint,
                        Hint::Positions(hints) => hints.get(index).unwrap_or(&Hint::None),
                        _ => &Hint::None,
                    };
                    self.read(hint, input)
                });
                JsValue::Array(items.collect::<Result<_>>()?)
            }
            tag::RECORD => {
                let Hint::Record(keys) = hint else {
                    bail!("a record has no key list");
                };
                let mut object = JsObject::new();
                for (key, hint) in keys {
                    if input.flag()? {
                        object.insert(key.clone(), self.read(hint, input)?);
                    }
                }
                JsValue::Object(object)
            }
            tag::MAP => {
                let Hint::Map(hint) = hint else {
                    bail!("a map has no value hint");
                };
                let mut object = JsObject::new();
                for _ in 0..input.count()? {
                    let JsValue::String(key) = self.read(&Hint::None, input)? else {
                        bail!("a map's key is not a string");
                    };
                    object.insert(key, self.read(hint, input)?);
                }
                JsValue::Object(object)
            }
            // `null`, and values the format cannot hold.
            _ => JsValue::Null,
        })
    }
}

impl Part {
    /// Reads the part's values in schema order.
    fn read(&self, table: &Table, input: &mut Input<'_>) -> Result<Vec<JsValue>> {
        expect_tag(table.tag, input)?;
        let mut values = vec![JsValue::Undefined; self.fields.len()];
        for &index in &table.order {
            let (_, schema) = self
                .fields
                .get(index)
                .with_context(|| format!("a part's order names field {index}"))?;
            values[index] = schema
                .read(input)
                .with_context(|| format!("reading field {index}"))?;
        }
        Ok(values)
    }
}

impl Results {
    /// Reads the header and each round's record, whose fields get their pseudonyms.
    fn read(&self, input: &mut Input<'_>) -> Result<Vec<JsObject>> {
        let header: [u8; HEADER_LENGTH] = input.array()?;
        ensure!(
            header == self.header,
            "the message's header is {header:?}, not {:?}",
            self.header
        );
        let rounds = self.rounds.iter().enumerate().map(|(index, tag)| {
            expect_tag(*tag, input)
                .and_then(|()| read_fields(&self.layouts[tag], input, Vec::new()))
                .with_context(|| format!("reading round {}", index + 1))
                .map(|values| {
                    let values = values.as_array().into_iter().flatten().enumerate();
                    values
                        .filter(|(_, value)| !value.is_undefined())
                        .map(|(position, value)| (field_name(position), value.clone()))
                        .collect()
                })
        });
        rounds.collect()
    }
}

/// The name [`Serializer::read`] gives the count of fields the format has no place for.
const UNKNOWN: &str = "unknown fields";
/// The name [`Serializer::read`] gives the language of the script's messages.
const LANGUAGE: &str = "language";

impl Serializer {
    /// Reads the payload `message` was written from. `results` lays out the records of the
    /// probe program that prepared the message, if one did.
    ///
    /// The payload also holds what the metrics report under the names they are read from.
    pub(crate) fn read(&self, message: &[u8], results: Option<&Results>) -> Result<JsObject> {
        let mut input = Input(message);
        let (mut records, [payload_table, metrics_table]) = match results {
            Some(results) => (results.read(&mut input)?, results.tables(self)?),
            None => {
                let header: [u8; HEADER_LENGTH] = input.array()?;
                ensure!(header == HEADER, "a first message's header is {header:?}");
                (Vec::new(), [&self.payload.table, &self.metrics.table])
            }
        };
        let values = self
            .payload
            .read(payload_table, &mut input)
            .context("reading the payload")?;
        let metrics = self
            .metrics
            .read(metrics_table, &mut input)
            .context("reading the metrics")?;
        ensure!(
            input.0.is_empty(),
            "{} bytes follow the message",
            input.0.len()
        );
        // The count of fields the format has no place for follows the payload's own.
        let unknown = values.get(self.names.len()).cloned().unwrap_or_default();
        let mut payload: JsObject = self
            .names
            .iter()
            .cloned()
            .zip(values)
            .filter(|(_, value)| !value.is_undefined())
            .collect();
        let reads = &self.reads;
        let mut metrics = metrics.into_iter();
        let mut next = || metrics.next().unwrap_or(JsValue::Undefined);
        let (counts, selectors, flag, count, attempt, language, rounds) =
            (next(), next(), next(), next(), next(), next(), next());
        let counts = counts.as_array().into_iter().flatten();
        let counts = reads
            .counters
            .iter()
            .cloned()
            .zip(counts.cloned())
            .collect();
        // A union's value follows its tag.
        let attempt = attempt.get(1).cloned().unwrap_or(JsValue::Undefined);
        let flag = match flag {
            JsValue::Bool(true) => JsValue::String(reads.flagged.clone()),
            _ => JsValue::Undefined,
        };
        for (name, value) in [
            (&reads.counts, JsValue::Object(counts)),
            (&reads.selectors, selectors),
            (&reads.flag, flag),
            (&reads.count, count),
            (&reads.attempt, attempt),
            (&UNKNOWN.to_owned(), unknown),
            (&LANGUAGE.to_owned(), language),
        ] {
            if !value.is_undefined() {
                payload.entry(name.clone()).or_insert(value);
            }
        }
        for (index, round) in rounds.as_array().into_iter().flatten().enumerate() {
            if records.len() <= index {
                records.push(JsObject::new());
            }
            let members = round.as_array().into_iter().flatten();
            for (name, value) in reads.round.iter().zip(members) {
                // The message tells an unset flag from `true` only.
                if !matches!(value, JsValue::Undefined | JsValue::Bool(false)) {
                    records[index].insert(name.clone(), value.clone());
                }
            }
        }
        for (index, record) in records.into_iter().enumerate() {
            payload.insert((index + 1).to_string(), JsValue::Object(record));
        }
        Ok(payload)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::json;

    fn round_trip(schema: &str, value: &JsValue) -> JsValue {
        let schema = Schema::parse(&serde_json::from_str(schema).unwrap()).unwrap();
        let mut message = Vec::new();
        schema.write(Some(value), &mut message).unwrap();
        let mut input = Input(&message);
        let read = schema.read(&mut input).unwrap();
        assert!(input.0.is_empty(), "{schema:?}");
        read
    }

    #[test]
    fn reads_back_what_each_layout_writes() {
        let long = "x".repeat(300);
        let record = r#"[10,[2,[["a",[0,null]],["b",[3,null]]]],[1,2,3,4,5,6,7,8,9,10,11]]"#;
        for (schema, value) in [
            ("[1]", json!(258)),
            ("[4]", json!(-5)),
            ("[3]", json!(1_798_258_227_000_u64)),
            ("[5]", json!(0.1)),
            ("[6]", json!(true)),
            ("[7,65535]", json!("é")),
            ("[8]", json!(long)),
            ("[14,0,[0]]", json!(7)),
            ("[15,9,[7,9]]", json!(["a", "b"])),
            ("[16,[[1,[0]],[0,[0]]],9]", json!([5, 6])),
            (r#"[16,[["k",[0]]],9]"#, json!({"k": 5})),
            ("[18,[[0,[[1,[0]]]],[1,[[1,[7,9]]]]]]", json!([1, "x"])),
            (
                record,
                json!({"a": [1, -0.5, "t", null], "b": {"k": 4_294_967_296_u64}}),
            ),
        ] {
            assert_eq!(round_trip(schema, &value), value, "{schema}");
        }
        assert_eq!(round_trip("[14,0,[0]]", &JsValue::Null), JsValue::Undefined);
    }

    #[test]
    fn rejects_messages_that_do_not_fit() {
        let read = |schema: &str, message: &[u8]| {
            let schema = Schema::parse(&serde_json::from_str(schema).unwrap()).unwrap();
            schema.read(&mut Input(message)).is_err()
        };
        assert!(read("[2]", &[1, 0]));
        assert!(read("[14,0,[0]]", &[2, 0]));
        assert!(read("[16,[[0,[0]]],9]", &[8, 0]));
        assert!(read("[10,null,[1,2,3,4,5,6,7,8,9,10,11]]", &[12]));
    }
}
