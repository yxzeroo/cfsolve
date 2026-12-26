//! Serializes payloads in the binary format the initial VM program writes.
//!
//! The program installs a serializer that pairs values with schemas and hands both to the
//! script's binary writer. A message is
//!
//! 1. eight header bytes,
//! 2. the payload's fields, a tag byte followed by the fields in the session's order, then
//! 3. metrics: interaction counts, the attempt, and earlier rounds, in the same form.
//!
//! A program the server returns prepares the next message. It draws a new header, tags and
//! orders, and puts its probes' results after the header, each in a layout of its own; see
//! [`Results`].
//!
//! Schemas are JSON the program holds as strings, such as `[14,0,[7,65535]]` for an optional
//! string. Tags and field orders are drawn per session. [`Serializer::recover`] reads all of them
//! from the program's listing, with the randomized names of the fields.

mod read;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::candidates;
use crate::challenge::source::is_hex_name;
use crate::js::{self, JsObject, JsValue, Window};
use crate::vm::{Constant, Effect, Listing, Term, field_name};

/// A value's layout. The writer names layouts by number.
#[derive(Clone, Debug, PartialEq)]
enum Schema {
    /// Little-endian integers.
    U8,
    U16,
    U32,
    U64,
    I32,
    /// A little-endian double.
    F64,
    Bool,
    /// UTF-8 text of at most this many bytes, after its length as a `U16`.
    Text(usize),
    /// Text of at most this many bytes, if limited, after its length in base 128.
    Blob(Option<usize>),
    /// Little-endian integers.
    I64,
    /// The value if it is of the kind this layout holds, and `null` otherwise, in this layout.
    Checked(Box<Schema>),
    /// A value of any type, each preceded by a tag byte.
    Any(Any),
    /// A byte telling whether the value is present, then the value. `null` counts as absent
    /// unless `nulls`.
    Optional {
        nulls: bool,
        value: Box<Schema>,
    },
    /// At most `limit` items, after their count as a `U16`.
    List {
        limit: usize,
        item: Box<Schema>,
    },
    /// Fields in order, after a tag byte if there is one.
    Struct {
        fields: Fields,
        tag: Option<u8>,
    },
    /// Fields chosen by the value's first element, which precedes them as a byte.
    Union(Vec<(u8, Fields)>),
}

type Fields = Vec<(Key, Schema)>;

/// Where a field's value is in the value holding it.
#[derive(Clone, Debug, PartialEq)]
enum Key {
    /// The value itself.
    Whole,
    Index(usize),
    Name(String),
}

/// How values of any type are written.
#[derive(Clone, Debug, PartialEq)]
struct Any {
    hint: Hint,
    /// Tag bytes for null, boolean, unsigned, 32-bit integer, double, signed, text, array,
    /// record, map and opaque values.
    tags: Vec<u8>,
}

/// What is known about a value of any type.
#[derive(Clone, Debug, PartialEq)]
enum Hint {
    None,
    /// An array whose elements share a hint.
    Each(Box<Hint>),
    /// An array with a hint for each position.
    Positions(Vec<Hint>),
    /// An object with these keys, whose names are not written.
    Record(Vec<(String, Hint)>),
    /// An object whose keys are written with their values.
    Map(Box<Hint>),
}

mod tag {
    pub(super) const NULL: usize = 0;
    pub(super) const BOOL: usize = 1;
    pub(super) const UNSIGNED: usize = 2;
    pub(super) const INT32: usize = 3;
    pub(super) const DOUBLE: usize = 4;
    pub(super) const SIGNED: usize = 5;
    pub(super) const TEXT: usize = 6;
    pub(super) const ARRAY: usize = 7;
    pub(super) const RECORD: usize = 8;
    pub(super) const MAP: usize = 9;
    pub(super) const OPAQUE: usize = 10;
    pub(super) const COUNT: usize = 11;
}

impl Schema {
    fn parse(schema: &Value) -> Result<Self> {
        let parts = schema.as_array().context("a schema is not an array")?;
        let number = |index: usize| {
            parts
                .get(index)
                .and_then(Value::as_u64)
                .and_then(|number| usize::try_from(number).ok())
                .with_context(|| format!("schema {schema} has no number at {index}"))
        };
        let nested = |index: usize| {
            parts
                .get(index)
                .with_context(|| format!("schema {schema} has no part {index}"))
        };
        Ok(match number(0)? {
            0 => Self::U8,
            1 => Self::U16,
            2 => Self::U32,
            3 => Self::U64,
            4 => Self::I32,
            5 => Self::F64,
            6 => Self::Bool,
            7 => Self::Text(number(1)?),
            8 => Self::Blob(None),
            11 => Self::I64,
            12 => Self::Blob(Some(number(1)?)),
            10 => {
                let tags: Vec<u8> = serde_json::from_value(nested(2)?.clone())
                    .with_context(|| format!("the tags of schema {schema}"))?;
                ensure!(
                    tags.len() == tag::COUNT,
                    "schema {schema} has {} tags",
                    tags.len()
                );
                Self::Any(Any {
                    hint: Hint::parse(nested(1)?)?,
                    tags,
                })
            }
            14 => Self::Optional {
                nulls: number(1)? == 1,
                value: Box::new(Self::parse(nested(2)?)?),
            },
            15 => Self::List {
                limit: number(1)?,
                item: Box::new(Self::parse(nested(2)?)?),
            },
            16 => Self::Struct {
                fields: fields(nested(1)?)?,
                tag: parts
                    .get(2)
                    .map(|tag| serde_json::from_value(tag.clone()))
                    .transpose()
                    .with_context(|| format!("the tag of schema {schema}"))?,
            },
            18 => Self::Union(
                nested(1)?
                    .as_array()
                    .context("a union's variants are not an array")?
                    .iter()
                    .map(|variant| {
                        let tag = variant.get(0).and_then(Value::as_u64);
                        let tag = tag.and_then(|tag| u8::try_from(tag).ok());
                        let tag = tag.context("a union's variant has no tag")?;
                        let variant = variant.get(1).context("a union's variant has no fields")?;
                        Ok((tag, fields(variant)?))
                    })
                    .collect::<Result<_>>()?,
            ),
            // The function applied keeps text, or non-negative safe integers, and drops anything
            // else. Programs number these functions differently, but each suits its layout.
            19 => Self::Checked(Box::new(Self::parse(nested(2)?)?)),
            other => bail!("unsupported schema type {other}"),
        })
    }

    /// Converts a payload field to the value the serializer writes: `null` unless it has the
    /// schema's type exactly.
    fn convert(&self, value: Option<&JsValue>) -> JsValue {
        let whole = |limit: f64| {
            let number = value.and_then(JsValue::as_f64);
            number.filter(|number| number.fract() == 0.0 && (0.0..=limit).contains(number))
        };
        let number = |number: Option<f64>| number.map_or(JsValue::Null, JsValue::Number);
        match self {
            Self::Optional {
                nulls: false,
                value: inner,
            } => inner.convert(value),
            Self::U8 => number(whole(f64::from(u8::MAX))),
            Self::U32 => number(whole(f64::from(u32::MAX))),
            Self::U64 => number(whole(MAXIMUM_SAFE_INTEGER)),
            Self::Bool => match value {
                Some(value @ JsValue::Bool(_)) => value.clone(),
                _ => JsValue::Null,
            },
            Self::Text(_) => match value {
                Some(value @ JsValue::String(_)) => value.clone(),
                _ => JsValue::Null,
            },
            Self::List { limit, .. } => match value {
                None | Some(JsValue::Undefined | JsValue::Null) => JsValue::Null,
                Some(JsValue::Array(items)) => JsValue::Array(
                    items
                        .iter()
                        .take(*limit)
                        .filter(|item| matches!(item, JsValue::String(_)))
                        .cloned()
                        .collect(),
                ),
                Some(_) => JsValue::Array(Vec::new()),
            },
            _ => value.cloned().unwrap_or(JsValue::Undefined),
        }
    }

    /// Whether the function [`Self::Checked`] applies keeps `value` for this layout.
    fn accepts(&self, value: &JsValue) -> bool {
        match self {
            Self::Optional { value: inner, .. } => inner.accepts(value),
            Self::U64 => value
                .as_f64()
                .is_some_and(|number| unsigned(number).is_ok()),
            _ => matches!(value, JsValue::String(_)),
        }
    }

    fn write(&self, value: Option<&JsValue>, out: &mut Vec<u8>) -> Result<()> {
        let value = value.filter(|value| !value.is_undefined());
        let integer = || js::int32(js::number(value));
        match self {
            Self::U8 => out.push(integer() as u8),
            Self::U16 => out.extend((integer() as u16).to_le_bytes()),
            Self::U32 | Self::I32 => out.extend(integer().to_le_bytes()),
            Self::U64 => out.extend(unsigned(js::number(value))?.to_le_bytes()),
            Self::F64 => out.extend(js::number(value).to_le_bytes()),
            Self::Bool => out.push(u8::from(value.is_some_and(js::truthy))),
            Self::Text(limit) => {
                let text = js::string(value);
                let text = &text[..text.floor_char_boundary(*limit)];
                write_text(text, out)?;
            }
            Self::I64 => {
                let number = js::number(value);
                ensure!(
                    number.fract() == 0.0 && number.abs() <= MAXIMUM_SAFE_INTEGER,
                    "{number} is not an integer"
                );
                out.extend((number as i64).to_le_bytes());
            }
            Self::Checked(schema) => {
                let kept = value.filter(|value| schema.accepts(value));
                schema.write(kept.or(Some(&JsValue::Null)), out)?;
            }
            Self::Blob(limit) => {
                let text = js::string(value);
                ensure!(
                    limit.is_none_or(|limit| text.len() <= limit),
                    "a text of {} bytes is longer than its layout allows",
                    text.len()
                );
                let mut length = text.len();
                while length > 127 {
                    out.push((length & 127 | 128) as u8);
                    length /= 128;
                }
                out.push(length as u8);
                out.extend(text.as_bytes());
            }
            Self::Any(any) => any.write(value, &any.hint, out)?,
            Self::Optional {
                nulls,
                value: inner,
            } => {
                let value = value.filter(|value| *nulls || !value.is_null());
                out.push(u8::from(value.is_some()));
                if value.is_some() {
                    inner.write(value, out)?;
                }
            }
            Self::List { limit, item } => {
                let items = value
                    .and_then(JsValue::as_array)
                    .with_context(|| format!("a list is {}", js::string(value)))?;
                let count = items.len().min(*limit);
                out.extend(u16::try_from(count)?.to_le_bytes());
                for value in &items[..count] {
                    item.write(Some(value), out)?;
                }
            }
            Self::Struct { fields, tag } => {
                out.extend(*tag);
                write_fields(fields, value, out)?;
            }
            Self::Union(variants) => {
                let chosen = value
                    .and_then(|value| value.get(0))
                    .and_then(JsValue::as_f64);
                let (tag, fields) = variants
                    .iter()
                    .find(|(tag, _)| chosen == Some(f64::from(*tag)))
                    .with_context(|| format!("no variant for {}", js::string(value)))?;
                out.push(*tag);
                write_fields(fields, value, out)?;
            }
        }
        Ok(())
    }
}

/// Parses `[[key, schema], ...]`, where a key is null, an index, or a name.
fn fields(fields: &Value) -> Result<Fields> {
    let fields = fields
        .as_array()
        .context("a schema's fields are not an array")?;
    fields
        .iter()
        .map(|field| {
            let key = match field.get(0) {
                Some(Value::Null) => Key::Whole,
                Some(Value::String(name)) => Key::Name(name.clone()),
                Some(Value::Number(index)) => {
                    let index = index.as_u64().and_then(|index| usize::try_from(index).ok());
                    Key::Index(index.context("a field's key is not an index")?)
                }
                _ => bail!("field {field} has no key"),
            };
            let schema = field.get(1).context("a field has no schema")?;
            Ok((key, Schema::parse(schema)?))
        })
        .collect()
}

fn write_fields(fields: &Fields, value: Option<&JsValue>, out: &mut Vec<u8>) -> Result<()> {
    for (key, schema) in fields {
        schema.write(key.read(value), out)?;
    }
    Ok(())
}

impl Key {
    fn read<'value>(&self, value: Option<&'value JsValue>) -> Option<&'value JsValue> {
        match self {
            Self::Whole => value,
            Self::Index(index) => value?.get(*index),
            Self::Name(name) => value?.get(name.as_str()),
        }
    }
}

fn write_text(text: &str, out: &mut Vec<u8>) -> Result<()> {
    let length = u16::try_from(text.len()).context("a text is longer than the format allows")?;
    out.extend(length.to_le_bytes());
    out.extend(text.as_bytes());
    Ok(())
}

const MAXIMUM_SAFE_INTEGER: f64 = 9_007_199_254_740_991.0;

fn unsigned(number: f64) -> Result<u64> {
    ensure!(
        number.fract() == 0.0 && (0.0..=MAXIMUM_SAFE_INTEGER).contains(&number),
        "{number} is not an unsigned integer"
    );
    Ok(number as u64)
}

impl Hint {
    fn parse(hint: &Value) -> Result<Self> {
        let Some(parts) = hint.as_array() else {
            ensure!(hint.is_null(), "unsupported value hint {hint}");
            return Ok(Self::None);
        };
        let detail = parts.get(1).context("a value hint has no detail")?;
        let list = || detail.as_array().context("a value hint has no list");
        Ok(match parts.first().and_then(Value::as_u64) {
            Some(0) => Self::Each(Box::new(Self::parse(detail)?)),
            Some(1) => Self::Positions(list()?.iter().map(Self::parse).collect::<Result<_>>()?),
            Some(2) => Self::Record(
                list()?
                    .iter()
                    .map(|key| {
                        let name = match key.get(0) {
                            Some(Value::String(name)) => name.clone(),
                            Some(Value::Number(index)) => index.to_string(),
                            _ => bail!("a record's key is not a name"),
                        };
                        let hint = key.get(1).context("a record's key has no hint")?;
                        Ok((name, Self::parse(hint)?))
                    })
                    .collect::<Result<_>>()?,
            ),
            Some(3) => Self::Map(Box::new(Self::parse(detail)?)),
            _ => bail!("unsupported value hint {hint}"),
        })
    }
}

impl Any {
    fn write(&self, value: Option<&JsValue>, hint: &Hint, out: &mut Vec<u8>) -> Result<()> {
        let tag = |tag: usize| self.tags[tag];
        match value {
            None | Some(JsValue::Undefined | JsValue::Null) => out.push(tag(tag::NULL)),
            Some(JsValue::Bool(value)) => out.extend([tag(tag::BOOL), u8::from(*value)]),
            Some(&JsValue::Number(number)) => {
                let whole = number.fract() == 0.0 && number.abs() <= MAXIMUM_SAFE_INTEGER;
                if !number.is_finite() {
                    out.push(tag(tag::NULL));
                } else if whole && f64::from(number as i32) == number {
                    out.push(tag(tag::INT32));
                    out.extend((number as i32).to_le_bytes());
                } else if whole && number >= 0.0 {
                    out.push(tag(tag::UNSIGNED));
                    out.extend((number as u64).to_le_bytes());
                } else if whole {
                    out.push(tag(tag::SIGNED));
                    out.extend((number as i64).to_le_bytes());
                } else {
                    out.push(tag(tag::DOUBLE));
                    out.extend(number.to_le_bytes());
                }
            }
            Some(JsValue::String(text)) => {
                out.push(tag(tag::TEXT));
                write_text(text, out)?;
            }
            Some(JsValue::Array(items)) => {
                out.push(tag(tag::ARRAY));
                let count = u16::try_from(items.len()).context("an array is too long")?;
                out.extend(count.to_le_bytes());
                for (index, item) in items.iter().enumerate() {
                    let hint = match hint {
                        Hint::Each(hint) => hint,
                        Hint::Positions(hints) => hints.get(index).unwrap_or(&Hint::None),
                        _ => &Hint::None,
                    };
                    self.write(Some(item), hint, out)?;
                }
            }
            Some(JsValue::Object(object)) => match hint {
                Hint::Record(keys) => {
                    out.push(tag(tag::RECORD));
                    for (key, hint) in keys {
                        let value = object.get(key).filter(|value| !value.is_undefined());
                        out.push(u8::from(value.is_some()));
                        if value.is_some() {
                            self.write(value, hint, out)?;
                        }
                    }
                }
                Hint::Map(hint) => {
                    out.push(tag(tag::MAP));
                    let count = u16::try_from(object.len()).context("a map is too long")?;
                    out.extend(count.to_le_bytes());
                    for (key, value) in object {
                        self.write(Some(&JsValue::String(key.clone())), &Hint::None, out)?;
                        self.write(Some(value), hint, out)?;
                    }
                }
                _ => out.push(tag(tag::OPAQUE)),
            },
        }
        Ok(())
    }
}

/// A part of a message: a struct whose tag and field order the session draws.
#[derive(Clone, Debug)]
struct Part {
    fields: Fields,
    table: Table,
}

/// A part's tag byte and the order its fields are written in.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Table {
    tag: u8,
    order: Vec<usize>,
}

impl Part {
    fn write(&self, table: &Table, values: &JsValue, out: &mut Vec<u8>) -> Result<()> {
        out.push(table.tag);
        for &index in &table.order {
            let Some((key, schema)) = self.fields.get(index) else {
                continue;
            };
            schema
                .write(key.read(Some(values)), out)
                .with_context(|| format!("serializing field {index}"))?;
        }
        Ok(())
    }
}

/// The names of what the metrics report.
#[derive(Clone, Debug)]
struct Metrics {
    /// The global holding interaction counts, and the counts' names in order.
    counts: String,
    counters: Vec<String>,
    /// The global logging the selectors the page queried.
    selectors: String,
    /// The global or payload field naming the attempt, and the payload field counting rounds.
    attempt: String,
    rounds: String,
    /// The global compared with `flagged`.
    flag: String,
    flagged: String,
    /// A global counting something up to 255.
    count: String,
    /// The options' messages and the member naming their language.
    messages: String,
    language: String,
    /// The members of each round's record.
    round: Vec<String>,
}

/// A session's payload serializer.
#[derive(Clone, Debug)]
pub struct Serializer {
    payload: Part,
    metrics: Part,
    /// The payload's fields, in schema order. The schema's last field counts unknown ones.
    names: Vec<String>,
    /// Every field the program expects in a payload.
    known: BTreeSet<String>,
    reads: Metrics,
}

/// The header of a message no server program has set.
const HEADER: [u8; HEADER_LENGTH] = [1, 0, 0, 0, 0, 0, 0, 0];
const HEADER_LENGTH: usize = 8;

/// The most unknown payload fields a message counts.
const UNKNOWN_FIELDS: usize = 128;

impl Serializer {
    /// Serializes `payload`, reading what the metrics report from `globals`, or from the payload
    /// field of the same name, and the messages' language from `language`.
    ///
    /// `results` lays out the records of a probe program that prepared the message.
    pub(crate) fn serialize(
        &self,
        payload: &JsObject,
        globals: &Window,
        language: Option<&str>,
        results: Option<&Results>,
    ) -> Result<Vec<u8>> {
        let (mut out, [payload_table, metrics_table]) = match results {
            Some(results) => {
                let written = results.write(payload, &self.reads.rounds)?;
                (written, results.tables(self)?)
            }
            None => (HEADER.to_vec(), [&self.payload.table, &self.metrics.table]),
        };
        self.payload
            .write(payload_table, &self.payload_values(payload), &mut out)
            .context("serializing the payload")?;
        self.metrics
            .write(
                metrics_table,
                &self.metric_values(payload, globals, language),
                &mut out,
            )
            .context("serializing the metrics")?;
        Ok(out)
    }

    /// The global logging the selectors the page queried.
    pub(crate) fn selector_log(&self) -> &str {
        &self.reads.selectors
    }

    fn payload_values(&self, payload: &JsObject) -> JsValue {
        let mut values: Vec<JsValue> = self
            .names
            .iter()
            .zip(&self.payload.fields)
            .map(|(name, (_, schema))| schema.convert(payload.get(name)))
            .collect();
        let unknown = payload
            .iter()
            .filter(|(name, value)| {
                !value.is_undefined()
                    && !self.known.contains(*name)
                    && !name.bytes().all(|byte| byte.is_ascii_digit())
            })
            .count();
        values.push(JsValue::Number(unknown.min(UNKNOWN_FIELDS) as f64));
        JsValue::Array(values)
    }

    fn metric_values(
        &self,
        payload: &JsObject,
        globals: &Window,
        language: Option<&str>,
    ) -> JsValue {
        let reads = &self.reads;
        let global = |name: &str| globals.get(name).or_else(|| payload.get(name));
        // `Math.floor` of a non-negative number, or zero.
        let whole = |value: Option<&JsValue>, limit: f64| {
            let number = value.and_then(JsValue::as_f64);
            let number = number.filter(|number| number.is_finite() && *number >= 0.0);
            JsValue::Number(number.unwrap_or(0.0).floor().min(limit))
        };
        let text = |value: Option<&JsValue>| match value {
            Some(value @ JsValue::String(_)) => value.clone(),
            _ => JsValue::Null,
        };
        let text_or_empty = |value: Option<&JsValue>| match value {
            Some(value @ JsValue::String(_)) => value.clone(),
            _ => JsValue::String(String::new()),
        };
        let counts = global(&reads.counts);
        let counts = reads
            .counters
            .iter()
            .map(|name| {
                let count = counts.and_then(|counts| counts.get(name.as_str()));
                whole(count, f64::from(u32::MAX))
            })
            .collect();
        let selectors = Schema::List {
            limit: 1024,
            item: Box::new(Schema::Text(65_535)),
        }
        .convert(global(&reads.selectors));
        let rounds = payload
            .get(&reads.rounds)
            .and_then(JsValue::as_f64)
            .unwrap_or(0.0);
        let attempt = globals
            .get(&reads.attempt)
            .filter(|value| !value.is_null() && !value.is_undefined())
            .or_else(|| payload.get(&reads.attempt).filter(|_| rounds == 0.0));
        let attempt = match attempt {
            Some(value @ JsValue::String(_)) => {
                JsValue::Array(vec![JsValue::Number(1.0), value.clone()])
            }
            Some(value) => match Schema::U64.convert(Some(value)) {
                JsValue::Null => JsValue::Null,
                number => JsValue::Array(vec![JsValue::Number(0.0), number]),
            },
            None => JsValue::Null,
        };
        let flag = global(&reads.flag).and_then(JsValue::as_str) == Some(&*reads.flagged);
        let empty = JsValue::Object(JsObject::new());
        let rounds = (1..=(rounds.clamp(0.0, 255.0) as usize))
            .map(|round| {
                let record = payload.get(&round.to_string()).unwrap_or(&empty);
                let read = |index: usize| record.get(reads.round[index].as_str());
                let is_true = |index| JsValue::Bool(read(index) == Some(&JsValue::Bool(true)));
                JsValue::Array(vec![
                    text_or_empty(read(0)),
                    match read(1) {
                        None | Some(JsValue::Null | JsValue::Undefined) => JsValue::Null,
                        value => text_or_empty(value),
                    },
                    Schema::U64.convert(read(2)),
                    Schema::U64.convert(read(3)),
                    Schema::U64.convert(read(4)),
                    Schema::U8.convert(read(5)),
                    text(read(6)),
                    is_true(7),
                    is_true(8),
                    text(read(9)),
                ])
            })
            .collect();
        JsValue::Array(vec![
            JsValue::Array(counts),
            selectors,
            JsValue::Bool(flag),
            whole(global(&reads.count), 255.0),
            attempt,
            JsValue::String(language.unwrap_or_default().to_owned()),
            JsValue::Array(rounds),
        ])
    }

    /// The names of the fields the metrics report from every record, in order.
    pub(crate) fn record_names(&self) -> &[String] {
        &self.reads.round
    }

    /// The options member holding the messages, and the message naming their language.
    pub(crate) fn language(&self) -> (&str, &str) {
        (&self.reads.messages, &self.reads.language)
    }

    /// Recovers the serializer the initial program installs from the program's `listing`.
    pub(crate) fn recover(listing: &Listing) -> Result<Self> {
        let functions = Functions::new(listing);
        // The functions pairing values with a schema and the cell of a table.
        let mut parts = Vec::new();
        for function in &functions.all {
            for (schema, cell) in &function.encoded {
                parts.push((function.entry, schema.clone(), *cell));
            }
        }
        let (mut payload, mut metrics) = (Vec::new(), Vec::new());
        for (_, schema, cell) in parts {
            let schema: Value = serde_json::from_str(&schema).context("parsing a schema")?;
            let Schema::Struct { fields, .. } = Schema::parse(&schema)? else {
                bail!("a message part is not a struct");
            };
            let tables = functions
                .all
                .iter()
                .flat_map(|function| &function.tables)
                .filter(|(set, _)| Some(*set) == cell)
                .map(|(_, table)| table.clone());
            let table = candidates::exactly_one(tables, "table of a message part")?;
            ensure!(
                table.order.len() == fields.len(),
                "a message part has {} fields and an order of {}",
                fields.len(),
                table.order.len()
            );
            let part = Part { fields, table };
            // The payload's fields are many and nearly all optional.
            if part.fields.len() > 16 {
                payload.push(part);
            } else {
                metrics.push(part);
            }
        }
        let payload = candidates::exactly_one(payload, "payload schema")?;
        let metrics = candidates::exactly_one(metrics, "metrics schema")?;
        let reads = |least: usize| {
            functions
                .all
                .iter()
                .filter(move |function| function.reads.len() >= least)
        };
        let expected = payload.fields.len() - 1;
        let names = candidates::exactly_one(
            reads(expected).map(|function| function.reads.clone()),
            "function reading the payload",
        )?;
        ensure!(
            names.len() == expected,
            "the program reads {} payload fields for a schema of {expected}",
            names.len()
        );
        let known = functions
            .all
            .iter()
            .filter(|function| function.reads.is_empty() && function.listed.len() >= expected)
            .map(|function| function.listed.clone());
        let known = candidates::exactly_one(known, "list of payload fields")?;
        let metrics_function = functions
            .all
            .iter()
            .filter(|function| function.reads.iter().any(|name| name == "_cf_chl_opt"));
        let metrics_function = candidates::exactly_one(metrics_function, "metrics function")?;
        let rounds: Vec<&Function> = functions
            .all
            .iter()
            .filter(|function| {
                function.reads.len() == 1 + ROUND_FIELDS
                    && metrics_function.reads.contains(&function.reads[0])
            })
            .collect();
        let rounds = candidates::exactly_one(rounds, "function reading rounds")?;
        let read = &metrics_function.reads;
        let options = read
            .iter()
            .position(|name| name == "_cf_chl_opt")
            .expect("the function reads the options");
        // counts, selectors, attempt, rounds, attempt, options, messages, language, counters...,
        // flag, count.
        ensure!(
            options == 5 && read[2] == read[4] && read.len() >= 11,
            "the metrics function reads {read:?}"
        );
        let [counters @ .., flag, count] = &read[options + 3..] else {
            bail!("the metrics function reads no flag");
        };
        let flagged = metrics_function
            .compared
            .iter()
            .filter(|text| is_hex_name(text))
            .cloned();
        Ok(Self {
            payload,
            metrics,
            names,
            known: known.into_iter().collect(),
            reads: Metrics {
                counts: read[0].clone(),
                counters: counters.to_vec(),
                selectors: read[1].clone(),
                attempt: read[2].clone(),
                rounds: read[3].clone(),
                flag: flag.clone(),
                flagged: candidates::exactly_one(flagged, "flag value")?,
                count: count.clone(),
                messages: read[options + 1].clone(),
                language: read[options + 2].clone(),
                round: rounds.reads[1..].to_vec(),
            },
        })
    }
}

/// How a probe program lays out its probes' results and the rest of its message.
#[derive(Clone, Debug)]
pub struct Results {
    header: [u8; HEADER_LENGTH],
    /// Each round's layout, by tag, in order.
    rounds: Vec<u8>,
    layouts: BTreeMap<u8, Fields>,
    /// The tables of the message's parts, in no particular order.
    tables: Vec<Table>,
}

impl Results {
    /// Recovers the layouts from the program's `listing`. Returns `None` if the program, like
    /// those of older builds, writes no results itself.
    pub(crate) fn recover(listing: &Listing) -> Result<Option<Self>> {
        let functions = Functions::new(listing);
        let mut layouts = BTreeMap::new();
        for function in &functions.all {
            for (schema, _) in &function.encoded {
                let schema: Value = serde_json::from_str(schema).context("parsing a schema")?;
                let Schema::Struct {
                    fields,
                    tag: Some(tag),
                } = Schema::parse(&schema)?
                else {
                    bail!("a probe's result is not a tagged struct");
                };
                ensure!(
                    layouts.insert(tag, fields).is_none(),
                    "two result layouts have tag {tag}"
                );
            }
        }
        if layouts.is_empty() {
            return Ok(None);
        }
        let headers = functions.all.iter().flat_map(|function| &function.headers);
        let header = candidates::exactly_one(headers, "message header")?;
        let header = <[u8; HEADER_LENGTH]>::try_from(&header[..])
            .ok()
            .with_context(|| format!("a message header has {} bytes", header.len()))?;
        let rounds = functions
            .all
            .iter()
            .flat_map(|function| &function.arrays)
            .filter_map(|array| numbers(&array.borrow()))
            .filter(|numbers| {
                numbers.len() == layouts.len()
                    && numbers.iter().all(|tag| layouts.contains_key(tag))
            });
        let rounds = candidates::exactly_one(rounds, "list of the rounds' layouts")?;
        let tables = functions
            .all
            .iter()
            .filter(|function| !function.headers.is_empty())
            .flat_map(|function| &function.arrays)
            .filter_map(|array| Table::read(&array.borrow()))
            .collect();
        Ok(Some(Self {
            header,
            rounds,
            layouts,
            tables,
        }))
    }

    /// The positions of the fields that round `index`, counting from zero, sends, and which of
    /// them are written with keys the layout names.
    #[must_use]
    pub fn positions(&self, index: usize) -> Option<Vec<usize>> {
        let fields = self.layouts.get(self.rounds.get(index)?)?;
        let mut positions: Vec<usize> = fields
            .iter()
            .filter_map(|(key, _)| match key {
                Key::Index(position) => Some(*position),
                _ => None,
            })
            .collect();
        positions.sort_unstable();
        Some(positions)
    }

    /// The names a field's layout writes without spelling them out, at any depth.
    #[must_use]
    pub fn named_keys(&self, index: usize, position: usize) -> Vec<String> {
        fn keys(hint: &Hint, found: &mut Vec<String>) {
            match hint {
                Hint::None => {}
                Hint::Each(hint) | Hint::Map(hint) => keys(hint, found),
                Hint::Positions(hints) => hints.iter().for_each(|hint| keys(hint, found)),
                Hint::Record(record) => {
                    for (name, hint) in record {
                        found.push(name.clone());
                        keys(hint, found);
                    }
                }
            }
        }
        let mut found = Vec::new();
        let layout = self.rounds.get(index).and_then(|tag| self.layouts.get(tag));
        for (key, schema) in layout.into_iter().flatten() {
            if *key == Key::Index(position)
                && let Schema::Optional { value, .. } = schema
                && let Schema::Any(any) = &**value
            {
                keys(&any.hint, &mut found);
            }
        }
        found
    }

    /// Writes the header and each round's results. `payload` holds the rounds' records under
    /// their numbers, and how many there are under `counter`.
    fn write(&self, payload: &JsObject, counter: &str) -> Result<Vec<u8>> {
        let count = payload
            .get(counter)
            .and_then(JsValue::as_u64)
            .context("the payload counts no rounds")?;
        ensure!(
            count == self.rounds.len() as u64,
            "the payload has {count} rounds for {} layouts",
            self.rounds.len()
        );
        let mut out = self.header.to_vec();
        for (index, tag) in self.rounds.iter().enumerate() {
            let round = index + 1;
            let record = payload
                .get(&round.to_string())
                .with_context(|| format!("the payload has no record of round {round}"))?;
            let fields = &self.layouts[tag];
            let count = fields
                .iter()
                .filter_map(|(key, _)| match key {
                    Key::Index(position) => Some(position + 1),
                    _ => None,
                })
                .max()
                .unwrap_or(0);
            let values = (0..count)
                .map(|position| {
                    let value = record.get(field_name(position).as_str());
                    value.cloned().unwrap_or(JsValue::Undefined)
                })
                .collect();
            out.push(*tag);
            write_fields(fields, Some(&JsValue::Array(values)), &mut out)
                .with_context(|| format!("serializing round {round}"))?;
        }
        Ok(out)
    }

    /// The tables for the payload and metrics of `serializer`, told apart by how many fields
    /// they order.
    fn tables<'a>(&'a self, serializer: &Serializer) -> Result<[&'a Table; 2]> {
        let table = |part: &Part, what: &str| {
            let tables = self
                .tables
                .iter()
                .filter(|table| table.order.len() == part.fields.len());
            candidates::exactly_one(tables, what)
        };
        Ok([
            table(&serializer.payload, "payload table")?,
            table(&serializer.metrics, "metrics table")?,
        ])
    }
}

/// The bytes an array holds, if it holds only bytes.
fn numbers(array: &BTreeMap<usize, Held>) -> Option<Vec<u8>> {
    array
        .iter()
        .enumerate()
        .map(|(position, (index, value))| match value {
            Held::Number(number) if *index == position && f64::from(*number as u8) == *number => {
                Some(*number as u8)
            }
            _ => None,
        })
        .collect()
}

/// Members read from each round's record.
const ROUND_FIELDS: usize = 10;

/// What a program function does that identifies the serializer's parts.
#[derive(Default)]
struct Function {
    entry: u32,
    /// Property names passed to the program's `get(object, name)`, in execution order.
    reads: Vec<String>,
    /// Randomized names stored in arrays, in order.
    listed: Vec<String>,
    /// Strings compared with `===`.
    compared: Vec<String>,
    /// Schemas passed to the binary writer, with the cell holding their table, if any.
    encoded: Vec<(String, Option<u32>)>,
    /// Byte arrays passed to the binary writer.
    headers: Vec<Vec<u8>>,
    /// Every array the function creates.
    arrays: Vec<Rc<RefCell<BTreeMap<usize, Held>>>>,
    /// Tables stored in cells.
    tables: Vec<(u32, Table)>,
}

struct Functions {
    all: Vec<Function>,
}

impl Functions {
    fn new(listing: &Listing) -> Self {
        Self {
            all: listing
                .functions
                .iter()
                .map(|entry| Function::read(listing, entry.pc))
                .collect(),
        }
    }
}

/// A value tracked through a function.
#[derive(Clone, Debug)]
enum Held {
    Number(f64),
    Text(String),
    /// What a cell held when it was read.
    Cell(u32),
    Array(Rc<RefCell<BTreeMap<usize, Held>>>),
}

impl Function {
    /// Follows a function from `entry` through each instruction once, taking the paths of its
    /// first successors first, so the registers set before a loop are known inside it.
    fn read(listing: &Listing, entry: u32) -> Self {
        let mut function = Self {
            entry,
            ..Self::default()
        };
        let mut registers: HashMap<u8, Held> = HashMap::new();
        let mut reached = BTreeSet::new();
        let mut pending = vec![entry];
        while let Some(pc) = pending.pop() {
            if !reached.insert(pc) {
                continue;
            }
            let Some(instruction) = listing.instructions.get(&pc) else {
                continue;
            };
            // The last path is the one whose type checks pass.
            if let Some(path) = instruction.paths.last() {
                for effect in &path.effects {
                    function.follow(effect, &mut registers);
                }
            }
            let mut next: Vec<u32> = instruction.exits().collect();
            next.dedup();
            next.reverse();
            pending.extend(next);
        }
        function
    }

    fn follow(&mut self, effect: &Effect, registers: &mut HashMap<u8, Held>) {
        let resolve = |term: &Term, registers: &HashMap<u8, Held>| match term {
            Term::Reg(register) => registers.get(register).cloned(),
            Term::Cell(cell) => Some(Held::Cell(*cell)),
            Term::Const(Constant::Number(number)) => Some(Held::Number(*number)),
            Term::Const(Constant::String(text)) => Some(Held::Text(text.clone())),
            Term::Array(elements) if elements.is_empty() => Some(Held::Array(Rc::default())),
            _ => None,
        };
        let mut strings = Vec::new();
        effect.visit_terms(&mut |term| {
            if let Term::Binary(operator, left, right) = term
                && operator.is_equality()
            {
                for side in [left, right] {
                    if let Some(Held::Text(text)) = resolve(side, registers) {
                        strings.push(text);
                    }
                }
            }
        });
        self.compared.extend(strings);
        match effect {
            Effect::Let(
                _,
                Term::Call {
                    callee, arguments, ..
                },
            ) => match (&**callee, &arguments[..]) {
                (Term::Global(name), [_, _, schema, _, table]) if name == "writer.encode" => {
                    // The arguments are elements of an array: value, schema, functions, table.
                    let element = |term: &Term| match term {
                        Term::Get(array, index) => {
                            let Some(Held::Array(array)) = resolve(array, registers) else {
                                return None;
                            };
                            let Term::Const(Constant::Number(index)) = **index else {
                                return None;
                            };
                            array.borrow().get(&(index as usize)).cloned()
                        }
                        term => resolve(term, registers),
                    };
                    if let Some(Held::Text(schema)) = element(schema) {
                        let table = match element(table) {
                            Some(Held::Cell(table)) => Some(table),
                            _ => None,
                        };
                        self.encoded.push((schema, table));
                    }
                }
                (Term::Global(name), [_, _, bytes, _]) if name == "writer.write" => {
                    if let Some(Held::Array(array)) = resolve(bytes, registers) {
                        self.headers.extend(numbers(&array.borrow()));
                    }
                }
                (_, [_, name]) => {
                    if let Some(Held::Text(name)) = resolve(name, registers)
                        && (is_hex_name(&name) || name == "_cf_chl_opt")
                    {
                        self.reads.push(name);
                    }
                }
                _ => {}
            },
            Effect::Set(register, value) => {
                let resolved = resolve(value, registers);
                if let (Term::Array(_), Some(Held::Array(array))) = (value, &resolved) {
                    self.arrays.push(array.clone());
                }
                match resolved {
                    Some(value) => registers.insert(*register, value),
                    None => registers.remove(register),
                };
            }
            Effect::SetProperty { object, key, value } => {
                if let Some(Held::Array(array)) = resolve(object, registers)
                    && let Some(Held::Number(index)) = resolve(key, registers)
                {
                    let value = resolve(value, registers);
                    if let Some(Held::Text(text)) = &value
                        && is_hex_name(text)
                    {
                        self.listed.push(text.clone());
                    }
                    match value {
                        Some(value) => array.borrow_mut().insert(index as usize, value),
                        None => array.borrow_mut().remove(&(index as usize)),
                    };
                }
            }
            Effect::SetCell(cell, value) => {
                if let Some(Held::Array(array)) = resolve(value, registers)
                    && let Some(table) = Table::read(&array.borrow())
                {
                    self.tables.push((*cell, table));
                }
            }
            _ => {}
        }
    }
}

impl Table {
    /// Reads `[tag, [index, ...]]`.
    fn read(array: &BTreeMap<usize, Held>) -> Option<Self> {
        let (Some(Held::Number(tag)), Some(Held::Array(order)), 2) =
            (array.get(&0), array.get(&1), array.len())
        else {
            return None;
        };
        let order = order.borrow();
        let order: Vec<usize> = order
            .iter()
            .enumerate()
            .map(|(position, (index, value))| match value {
                Held::Number(value) if *index == position => Some(*value as usize),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self {
            tag: (0.0..256.0).contains(tag).then_some(*tag as u8)?,
            order,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::json;

    fn written(schema: &str, value: &JsValue) -> Vec<u8> {
        let schema = Schema::parse(&serde_json::from_str(schema).unwrap()).unwrap();
        let mut out = Vec::new();
        schema.write(Some(value), &mut out).unwrap();
        out
    }

    #[test]
    fn writes_each_layout() {
        assert_eq!(written("[1]", &json!(258)), [2, 1]);
        assert_eq!(written("[2]", &json!(1)), [1, 0, 0, 0]);
        assert_eq!(written("[3]", &json!(256)), [0, 1, 0, 0, 0, 0, 0, 0]);
        assert_eq!(written("[6]", &json!(true)), [1]);
        assert_eq!(written("[7,65535]", &json!("é")), [2, 0, 0xc3, 0xa9]);
        // Text is cut before a character that does not fit.
        assert_eq!(written("[7,2]", &json!("aé")), [1, 0, b'a']);
        assert_eq!(written("[14,0,[0]]", &JsValue::Null), [0]);
        assert_eq!(written("[14,0,[0]]", &json!(7)), [1, 7]);
        assert_eq!(written("[15,1,[0]]", &json!([5, 6])), [1, 0, 5]);
        // An applied function keeps values of its layout's kind.
        let counted = "[19,1,[14,0,[3]]]";
        assert_eq!(written(counted, &json!(24)), [1, 24, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(written(counted, &json!(-1)), [0]);
        assert_eq!(written(counted, &json!("24")), [0]);
        assert_eq!(written("[19,0,[14,0,[7,9]]]", &json!("x")), [1, 1, 0, b'x']);
        assert_eq!(written("[19,0,[14,0,[7,9]]]", &json!(24)), [0]);
        assert_eq!(
            written("[16,[[1,[0]],[0,[0]]],9]", &json!([5, 6])),
            [9, 6, 5]
        );
        assert_eq!(
            written("[18,[[0,[[1,[0]]]],[1,[[1,[7,9]]]]]]", &json!([1, "x"])),
            [1, 1, 0, b'x']
        );
    }

    #[test]
    fn writes_values_of_any_type_with_the_sessions_tags() {
        let any = |hint: &str| {
            format!("[10,{hint},[20,21,22,23,24,25,26,27,28,29,30],[32,32768,65535,65535,65535]]")
        };
        let plain = any("null");
        assert_eq!(written(&plain, &JsValue::Null), [20]);
        assert_eq!(written(&plain, &json!(true)), [21, 1]);
        assert_eq!(written(&plain, &json!(-1)), [23, 255, 255, 255, 255]);
        assert_eq!(written(&plain, &json!(4_294_967_296u64))[..2], [22, 0]);
        assert_eq!(written(&plain, &json!(0.5))[0], 24);
        assert_eq!(written(&plain, &json!("a")), [26, 1, 0, b'a']);
        assert_eq!(written(&plain, &json!([null])), [27, 1, 0, 20]);
        assert_eq!(written(&plain, &json!({"a": 1})), [30]);
        let record = any(r#"[0,[2,[["a",null],["b",null]]]]"#);
        assert_eq!(
            written(&record, &json!([{"b": false}])),
            [27, 1, 0, 28, 0, 1, 21, 0]
        );
        let map = any("[3,null]");
        assert_eq!(
            written(&map, &json!({"k": null})),
            [29, 1, 0, 26, 1, 0, b'k', 20]
        );
    }
}
