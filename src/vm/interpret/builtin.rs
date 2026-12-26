//! Standard-library functions used by handlers and the global paths exposing them.

use std::cell::RefCell;
use std::rc::Rc;

use super::access::Key;
use super::run::{Evaluation, Run, Stop};
use super::semantics;
use crate::js;
use crate::vm::convert;
use crate::vm::output::{Constant, Term};
use crate::vm::value::{Callable, Elements, JsString, Value, View};

/// Defines builtins and global paths in one list. [`Builtin::path`] maps builtins to paths;
/// [`member`] resolves paths to builtins.
macro_rules! builtins {
    ($($(#[$attribute:meta])* $builtin:ident => $path:literal,)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Builtin {
            $($(#[$attribute])* $builtin,)*
        }

        /// Standard-library functions supported by the interpreter, identified by global path.
        const BUILTINS: &[(Builtin, &str)] = &[$((Builtin::$builtin, $path),)*];

        impl Builtin {
            /// Returns the function's path from the global object.
            #[must_use]
            pub(crate) fn path(self) -> &'static str {
                match self {
                    $(Self::$builtin => $path,)*
                }
            }
        }
    };
}

builtins! {
    FromCharCode => "String.fromCharCode",
    Join => "Array.prototype.join",
    Slice => "Array.prototype.slice",
    Push => "Array.prototype.push",
    Pop => "Array.prototype.pop",
    Sort => "Array.prototype.sort",
    Concat => "Array.prototype.concat",
    IsArray => "Array.isArray",
    CharCodeAt => "String.prototype.charCodeAt",
    Repeat => "String.prototype.repeat",
    /// `Function.prototype.call`, `apply`, and `bind`, plus `Reflect.apply` and
    /// `Reflect.construct`.
    Call => "Function.prototype.call",
    Apply => "Function.prototype.apply",
    Bind => "Function.prototype.bind",
    ReflectApply => "Reflect.apply",
    Construct => "Reflect.construct",
    Pow => "Math.pow",
    Min => "Math.min",
    Max => "Math.max",
    Floor => "Math.floor",
    Array => "Array",
    From => "Array.from",
    Error => "Error",
    RegExp => "RegExp",
    Symbol => "Symbol",
    /// `Set` and `WeakSet`, and their methods.
    Set => "Set",
    Has => "Set.prototype.has",
    Add => "Set.prototype.add",
    Delete => "Set.prototype.delete",
    /// `Map` and `WeakMap`, and their methods.
    Map => "Map",
    MapGet => "Map.prototype.get",
    MapSet => "Map.prototype.set",
    MapHas => "Map.prototype.has",
    MapDelete => "Map.prototype.delete",
    ArrayBuffer => "ArrayBuffer",
    Uint8Array => "Uint8Array",
    Uint16Array => "Uint16Array",
    Int32Array => "Int32Array",
    Uint32Array => "Uint32Array",
    Float64Array => "Float64Array",
    /// Conversions, called as functions.
    Number => "Number",
    String => "String",
    Split => "String.prototype.split",
    Atob => "atob",
    JsonParse => "JSON.parse",
    ReflectSet => "Reflect.set",
    DefineProperty => "Reflect.defineProperty",
    Freeze => "Object.freeze",
    SetPrototypeOf => "Object.setPrototypeOf",
    /// An operation of the sandbox the VM runs its program in (see [`SANDBOX`]).
    Sandbox => "<sandbox>.operation",
    /// The sandbox's property read.
    SandboxGet => "<sandbox>.get",
    /// The sandbox's binary writer, which programs serialize payloads with. Calls are recorded
    /// under these names.
    WriterReset => "writer.reset",
    WriterWrite => "writer.write",
    WriterValue => "writer.value",
    WriterFinish => "writer.finish",
    WriterEncode => "writer.encode",
    WriterCopy => "writer.copy",
    /// The sandbox's operations creating the program's array and object literals.
    NewArray => "<sandbox>.array",
    NewObject => "<sandbox>.object",
}

/// The path of the sandbox object, whose numbered operations convert values between the page and
/// a sandboxed realm and track who may use them. The interpreter models a machine whose values
/// are all its own, so they pass through unchanged.
pub(crate) const SANDBOX: &str = "<sandbox>";

/// The sandbox's operation `number`, if the program's results depend on it.
pub(super) fn sandbox_operation(number: u32) -> Option<Builtin> {
    Some(match number {
        5 => Builtin::SandboxGet,
        34 => Builtin::WriterReset,
        35 => Builtin::WriterWrite,
        36 => Builtin::WriterValue,
        37 => Builtin::WriterFinish,
        41 => Builtin::WriterEncode,
        42 => Builtin::WriterCopy,
        _ => return None,
    })
}

impl<'ast> Run<'ast, '_> {
    pub(super) fn builtin(
        &mut self,
        builtin: Builtin,
        this: Value<'ast>,
        arguments: Vec<Value<'ast>>,
    ) -> Evaluation<'ast, Value<'ast>> {
        // A call with a register-dependent result.
        let symbolic = |run: &mut Self, callee: Term| {
            Ok(run.temp(Term::Call {
                callee: Box::new(callee),
                this: None,
                arguments: arguments.iter().map(Value::expr).collect(),
            }))
        };
        let global = || Term::Global(builtin.path().into());
        let numbers = || -> Evaluation<'ast, Vec<f64>> {
            arguments
                .iter()
                .map(|argument| {
                    argument.number().ok_or_else(|| {
                        Stop::unsupported(&format!("{} of {}", builtin.path(), argument.expr()))
                    })
                })
                .collect()
        };
        // A missing argument is `undefined`.
        let argument = |index: usize| arguments.get(index).cloned().unwrap_or(Value::Undefined);
        let registers_decide = arguments.iter().any(Value::is_symbolic);
        match builtin {
            Builtin::FromCharCode if registers_decide => symbolic(self, global()),
            Builtin::FromCharCode => {
                let units: JsString = numbers()?
                    .into_iter()
                    .map(|code| js::uint32(code) as u16)
                    .collect();
                Ok(Value::String(units))
            }
            Builtin::Join => {
                let Value::Array(elements) = this else {
                    return Err(Stop::unsupported(&format!("join of {}", this.expr())));
                };
                let separator = match argument(0) {
                    Value::Undefined => JsString::from(","),
                    separator => text_units(&separator)?,
                };
                let elements = elements.borrow();
                let mut units = Vec::new();
                for (index, element) in elements.iter().enumerate() {
                    if index > 0 {
                        units.extend_from_slice(separator.units());
                    }
                    match element {
                        Value::Undefined | Value::Null => {}
                        element => units.extend_from_slice(text_units(element)?.units()),
                    }
                }
                Ok(Value::String(units.into()))
            }
            Builtin::Repeat => {
                let (Value::String(string), Some(count)) = (&this, argument(0).number()) else {
                    return symbolic(self, global());
                };
                let count = convert::length(count)
                    .filter(|&count| count.saturating_mul(string.len()) <= convert::MAXIMUM_LENGTH)
                    .ok_or_else(|| Stop::unsupported(&format!("repeating {count} times")))?;
                Ok(Value::String(JsString::from(string.units().repeat(count))))
            }
            Builtin::CharCodeAt => {
                let method = || {
                    let name = Term::Const(Constant::String("charCodeAt".into()));
                    Term::Get(Box::new(this.expr()), Box::new(name))
                };
                let string = match &this {
                    Value::String(string) if !registers_decide => string,
                    _ if registers_decide || this.is_symbolic() => return symbolic(self, method()),
                    _ => return Err(Stop::unsupported(&format!("charCodeAt of {}", this.expr()))),
                };
                // `ToIntegerOrInfinity` converts NaN and `undefined` to index 0.
                let index = argument(0).number().map_or(0.0, |index| {
                    if index.is_nan() { 0.0 } else { index.trunc() }
                });
                let unit = (index >= 0.0)
                    .then(|| string.unit(index as usize))
                    .flatten();
                Ok(Value::Number(unit.map_or(f64::NAN, f64::from)))
            }
            Builtin::Call => self.invoke(&Callable::Call(this), Value::Undefined, arguments),
            Builtin::Apply => self.invoke(&Callable::Apply(this), Value::Undefined, arguments),
            Builtin::Bind => self.invoke(&Callable::Bind(this), Value::Undefined, arguments),
            Builtin::ReflectApply => {
                let mut arguments = arguments.into_iter();
                let target = arguments.next().unwrap_or(Value::Undefined);
                let rest: Vec<Value<'ast>> = arguments.collect();
                self.invoke(&Callable::Apply(target), Value::Undefined, rest)
            }
            Builtin::Construct => {
                let target = argument(0);
                match argument(1) {
                    Value::Array(list) => {
                        let list = list.borrow().clone();
                        self.construct(target, list)
                    }
                    list => Err(Stop::unsupported(&format!(
                        "constructing over {}",
                        list.expr()
                    ))),
                }
            }
            Builtin::Slice => {
                let Value::Array(elements) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                let elements = elements.borrow();
                let length = elements.len() as f64;
                // `ToIntegerOrInfinity` interprets negative bounds relative to the end.
                let bound = |value: Value<'ast>, default: f64| -> Evaluation<'ast, usize> {
                    let value = match value {
                        Value::Undefined => default,
                        value => value.number().ok_or_else(|| {
                            Stop::unsupported(&format!("slice at {}", value.expr()))
                        })?,
                    };
                    let value = if value.is_nan() { 0.0 } else { value.trunc() };
                    let value = if value < 0.0 { length + value } else { value };
                    Ok(value.clamp(0.0, length) as usize)
                };
                let start = bound(argument(0), 0.0)?;
                let end = bound(argument(1), length)?;
                Ok(Value::array(elements[start..end.max(start)].to_vec()))
            }
            Builtin::Push => {
                let Value::Array(elements) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                self.writable(&this)?;
                let mut elements = elements.borrow_mut();
                elements.extend(arguments);
                Ok(Value::Number(elements.len() as f64))
            }
            // Handlers start with constructor-created stacks that earlier instructions may have
            // filled. Popping beyond values pushed in this run returns a value from an earlier
            // instruction.
            Builtin::Pop => {
                let Value::Array(elements) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                self.writable(&this)?;
                let popped = elements.borrow_mut().pop();
                match popped {
                    Some(value) => Ok(value),
                    None => symbolic(self, global()),
                }
            }
            Builtin::Concat => {
                let Value::Array(elements) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                let mut joined = elements.borrow().clone();
                for argument in arguments {
                    match argument {
                        Value::Array(elements) => joined.extend(elements.borrow().iter().cloned()),
                        // Whether an unknown value is an array decides how it is added.
                        value if value.is_symbolic() => {
                            return Err(Stop::unsupported("joining an unknown array"));
                        }
                        value => joined.push(value),
                    }
                }
                Ok(Value::array(joined))
            }
            Builtin::Sort => {
                let Value::Array(elements) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                let compare = match argument(0) {
                    compare @ Value::Function(_) => compare,
                    _ => return Err(Stop::unsupported("sorting without a comparison")),
                };
                self.writable(&this)?;
                let mut sorted: Vec<Value<'ast>> = Vec::new();
                let unsorted = elements.borrow().clone();
                // Insertion sort is stable, as JavaScript's sort is.
                for element in unsorted {
                    let mut at = sorted.len();
                    while at > 0 {
                        let pair = vec![sorted[at - 1].clone(), element.clone()];
                        let order = self.apply(compare.clone(), Value::Undefined, pair)?;
                        let order = order
                            .number()
                            .ok_or_else(|| Stop::unsupported("sorting unknown elements"))?;
                        if order > 0.0 {
                            at -= 1;
                        } else {
                            break;
                        }
                    }
                    sorted.insert(at, element);
                }
                *elements.borrow_mut() = sorted;
                Ok(this.clone())
            }
            Builtin::IsArray => match argument(0) {
                Value::Array(_) => Ok(Value::Bool(true)),
                value if value.is_symbolic() => symbolic(self, global()),
                _ => Ok(Value::Bool(false)),
            },
            Builtin::Pow | Builtin::Min | Builtin::Max | Builtin::Floor if registers_decide => {
                symbolic(self, global())
            }
            Builtin::Pow => {
                let values = numbers()?;
                let value = |index: usize| values.get(index).copied().unwrap_or(f64::NAN);
                Ok(Value::Number(semantics::exponentiate(value(0), value(1))))
            }
            Builtin::Floor => {
                let value = numbers()?.first().copied().unwrap_or(f64::NAN);
                Ok(Value::Number(value.floor()))
            }
            Builtin::Min | Builtin::Max => {
                let values = numbers()?;
                // Except for NaN, `total_cmp` matches this numeric ordering, including -0
                // before +0.
                let value = if values.iter().any(|value| value.is_nan()) {
                    f64::NAN
                } else if builtin == Builtin::Min {
                    let minimum = values.into_iter().min_by(f64::total_cmp);
                    minimum.unwrap_or(f64::INFINITY)
                } else {
                    let maximum = values.into_iter().max_by(f64::total_cmp);
                    maximum.unwrap_or(f64::NEG_INFINITY)
                };
                Ok(Value::Number(value))
            }
            Builtin::Array => match arguments.as_slice() {
                [Value::Number(length)] => match convert::length(*length) {
                    Some(length) => Ok(Value::array(vec![Value::Undefined; length])),
                    None if convert::position(*length).is_some() => {
                        Err(Stop::unsupported(&format!("an array of {length} elements")))
                    }
                    None => Err(Stop::throw(Value::string(&format!(
                        "RangeError: invalid array length {length}"
                    )))),
                },
                [length] if length.is_symbolic() => symbolic(self, global()),
                _ => Ok(Value::array(arguments)),
            },
            Builtin::From => {
                let elements: Vec<Value<'ast>> = match argument(0) {
                    Value::Array(elements) => elements.borrow().clone(),
                    source @ Value::Object(_) => {
                        let length = self.get(&source, &Key::name("length"))?;
                        let length =
                            length.number().and_then(convert::length).ok_or_else(|| {
                                let length = length.expr();
                                Stop::unsupported(&format!("Array.from of length {length}"))
                            })?;
                        (0..length)
                            .map(|index| {
                                self.get(&source, &Key::Value(Value::Number(index as f64)))
                            })
                            .collect::<Evaluation<'ast, _>>()?
                    }
                    source => {
                        return Err(Stop::unsupported(&format!(
                            "Array.from of {}",
                            source.expr()
                        )));
                    }
                };
                let map = match argument(1) {
                    Value::Undefined => return Ok(Value::array(elements)),
                    map => map,
                };
                let mut mapped = Vec::with_capacity(elements.len());
                for (index, element) in elements.into_iter().enumerate() {
                    let index = Value::Number(index as f64);
                    mapped.push(self.apply(map.clone(), Value::Undefined, vec![element, index])?);
                }
                Ok(Value::array(mapped))
            }
            Builtin::Symbol => Ok(Value::Symbol(Rc::new(()))),
            Builtin::ArrayBuffer => {
                let length = argument(0).number().and_then(convert::length);
                let length = length.ok_or_else(|| Stop::unsupported("a buffer of unknown size"))?;
                Ok(Value::Buffer(Rc::new(RefCell::new(vec![0; length]))))
            }
            Builtin::Uint8Array => view(Elements::Uint8, &argument(0)),
            Builtin::Uint16Array => view(Elements::Uint16, &argument(0)),
            Builtin::Int32Array => view(Elements::Int32, &argument(0)),
            Builtin::Uint32Array => view(Elements::Uint32, &argument(0)),
            Builtin::Float64Array => view(Elements::Float64, &argument(0)),
            Builtin::Number | Builtin::String if registers_decide => symbolic(self, global()),
            Builtin::Number => match arguments.first() {
                None => Ok(Value::Number(0.0)),
                Some(value) => value
                    .number()
                    .map(Value::Number)
                    .ok_or_else(|| Stop::unsupported(&format!("the number of {}", value.expr()))),
            },
            Builtin::String => match arguments.first() {
                None => Ok(Value::string("")),
                Some(value) => text_units(value).map(Value::String),
            },
            Builtin::Split => {
                let (Value::String(string), Value::String(separator), None) =
                    (&this, argument(0), arguments.get(1))
                else {
                    let split = Term::Const(Constant::String("split".into()));
                    return symbolic(self, Term::Get(Box::new(this.expr()), Box::new(split)));
                };
                Ok(Value::array(split(string.units(), separator.units())))
            }
            Builtin::Atob => {
                let Some(text) = semantics::text(&argument(0)).and_then(|text| text.text()) else {
                    return symbolic(self, global());
                };
                let decoded = decode_base64(&text)
                    .ok_or_else(|| Stop::throw(Value::string("InvalidCharacterError")))?;
                Ok(Value::String(decoded.into_iter().map(u16::from).collect()))
            }
            Builtin::JsonParse => {
                let Value::String(text) = argument(0) else {
                    return symbolic(self, global());
                };
                let text = text
                    .text()
                    .ok_or_else(|| Stop::unsupported("JSON text with a lone surrogate"))?;
                serde_json::from_str(&text)
                    .map(json)
                    .map_err(|_| Stop::throw(Value::string("SyntaxError: invalid JSON")))
            }
            Builtin::ReflectSet => {
                let key = Key::from(argument(1));
                self.set(&argument(0), &key, argument(2))?;
                Ok(Value::Bool(true))
            }
            // Properties such as a function's `length` are not modeled.
            Builtin::DefineProperty => match argument(0) {
                Value::Function(_) => Ok(Value::Bool(true)),
                _ => symbolic(self, global()),
            },
            Builtin::Freeze | Builtin::SetPrototypeOf => match argument(0) {
                object if object.is_symbolic() => symbolic(self, global()),
                object => Ok(object),
            },
            Builtin::SandboxGet => self.get(&argument(0), &Key::from(argument(1))),
            Builtin::WriterReset
            | Builtin::WriterWrite
            | Builtin::WriterValue
            | Builtin::WriterFinish
            | Builtin::WriterEncode
            | Builtin::WriterCopy => symbolic(self, global()),
            Builtin::NewArray => Ok(Value::array(Vec::new())),
            Builtin::NewObject => Ok(Value::Object(Rc::default())),
            // `wrap(value, true)` returns a value the program receives; every other operation
            // only checks or records something about the sandbox.
            Builtin::Sandbox => Ok(match &arguments[..] {
                [value, Value::Bool(true), ..] => value.clone(),
                // `wrap(value)`, whose result only the writer's state register keeps.
                [value @ Value::Symbolic(_)] => value.clone(),
                _ => Value::Undefined,
            }),
            Builtin::Set => match argument(0) {
                Value::Undefined | Value::Null => Ok(Value::Set(Rc::default())),
                Value::Array(elements) => {
                    let elements = elements.borrow();
                    let mut members = Vec::new();
                    for element in elements.iter() {
                        // Retain register-dependent members. Possible duplicates do not affect
                        // the supported set operations.
                        if contains(&members, element) != Some(true) {
                            members.push(element.clone());
                        }
                    }
                    Ok(Value::Set(Rc::new(RefCell::new(members))))
                }
                source => Err(Stop::unsupported(&format!("a set of {}", source.expr()))),
            },
            Builtin::Has | Builtin::Add | Builtin::Delete => {
                let Value::Set(members) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                let key = argument(0);
                match builtin {
                    // Objects in the machine's validation sets were checked when created.
                    Builtin::Has
                        if matches!(
                            key,
                            Value::Machine | Value::Registers | Value::Program | Value::Cells
                        ) =>
                    {
                        Ok(Value::Bool(true))
                    }
                    Builtin::Has => match contains(&members.borrow(), &key) {
                        Some(contained) => Ok(Value::Bool(contained)),
                        None => {
                            let has = Term::Const(Constant::String("has".into()));
                            symbolic(self, Term::Get(Box::new(this.expr()), Box::new(has)))
                        }
                    },
                    Builtin::Add => {
                        if contains(&members.borrow(), &key) == Some(false) {
                            self.writable(&this)?;
                            members.borrow_mut().push(key);
                        }
                        Ok(this.clone())
                    }
                    _ => {
                        self.writable(&this)?;
                        let mut members = members.borrow_mut();
                        let before = members.len();
                        members.retain(|member| {
                            semantics::same_value_zero(member, &key) != Some(true)
                        });
                        Ok(Value::Bool(members.len() < before))
                    }
                }
            }
            Builtin::Map => match argument(0) {
                Value::Undefined | Value::Null => Ok(Value::Map(Rc::default())),
                source => Err(Stop::unsupported(&format!("a map of {}", source.expr()))),
            },
            // Handlers start with constructor-created maps, such as the program closure registry.
            // Earlier instructions may have filled them. Treat keys that depend on register values
            // as absent.
            Builtin::MapGet | Builtin::MapSet | Builtin::MapHas | Builtin::MapDelete => {
                let Value::Map(entries) = &this else {
                    return self.apply(Value::symbolic(global()), this, arguments);
                };
                let key = argument(0);
                let position = entries
                    .borrow()
                    .iter()
                    .position(|(member, _)| semantics::same_value_zero(member, &key) == Some(true));
                match builtin {
                    Builtin::MapGet => Ok(position.map_or(Value::Undefined, |position| {
                        entries.borrow()[position].1.clone()
                    })),
                    Builtin::MapHas => Ok(Value::Bool(position.is_some())),
                    Builtin::MapSet => {
                        let value = argument(1);
                        self.writable(&this)?;
                        let mut entries = entries.borrow_mut();
                        match position {
                            Some(position) => entries[position].1 = value,
                            None => entries.push((key, value)),
                        }
                        Ok(this.clone())
                    }
                    _ => {
                        if let Some(position) = position {
                            self.writable(&this)?;
                            entries.borrow_mut().remove(position);
                        }
                        Ok(Value::Bool(position.is_some()))
                    }
                }
            }
            Builtin::Error => Ok(Value::Object(Rc::new(RefCell::new(vec![(
                "name".into(),
                Value::string("Error"),
            )])))),
            Builtin::RegExp => Ok(Value::symbolic(Term::Call {
                callee: Box::new(global()),
                this: None,
                arguments: arguments.iter().map(Value::expr).collect(),
            })),
        }
    }
}

/// A new typed array from its constructor's argument.
fn view<'a>(elements: Elements, source: &Value<'a>) -> Evaluation<'a, Value<'a>> {
    let numbers = match source {
        Value::Buffer(buffer) => {
            let buffer = buffer.clone();
            return Ok(Value::View(Rc::new(View { elements, buffer })));
        }
        Value::Undefined => Vec::new(),
        Value::Array(numbers) => numbers.borrow().iter().map(Value::number).collect(),
        Value::View(view) => (0..view.len()).map(|index| view.get(index)).collect(),
        length => match length.number().and_then(convert::length) {
            Some(length) => vec![Some(0.0); length],
            None => {
                let length = length.expr();
                return Err(Stop::unsupported(&format!("a typed array of {length}")));
            }
        },
    };
    let buffer = Rc::new(RefCell::new(vec![0; numbers.len() * elements.size()]));
    let view = View { elements, buffer };
    for (index, number) in numbers.into_iter().enumerate() {
        let number =
            number.ok_or_else(|| Stop::unsupported("a typed array of unknown elements"))?;
        view.set(index, number);
    }
    Ok(Value::View(Rc::new(view)))
}

/// The value `JSON.parse` returns for a document.
fn json<'a>(document: serde_json::Value) -> Value<'a> {
    match document {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(value) => Value::Bool(value),
        serde_json::Value::Number(number) => Value::Number(number.as_f64().unwrap_or(f64::NAN)),
        serde_json::Value::String(text) => Value::string(&text),
        serde_json::Value::Array(elements) => {
            Value::array(elements.into_iter().map(json).collect())
        }
        serde_json::Value::Object(properties) => Value::Object(Rc::new(RefCell::new(
            properties
                .into_iter()
                .map(|(name, value)| (name, json(value)))
                .collect(),
        ))),
    }
}

/// `text.split(separator)`.
fn split<'a>(text: &[u16], separator: &[u16]) -> Vec<Value<'a>> {
    let string = |units: &[u16]| Value::String(JsString::from(units.to_vec()));
    if separator.is_empty() {
        return text.chunks(1).map(string).collect();
    }
    let mut parts = Vec::new();
    let mut rest = text;
    while let Some(at) = rest
        .windows(separator.len())
        .position(|window| window == separator)
    {
        parts.push(string(&rest[..at]));
        rest = &rest[at + separator.len()..];
    }
    parts.push(string(rest));
    parts
}

/// Decodes base64 as `atob` does: ignores ASCII whitespace and accepts missing padding.
pub(super) fn decode_base64(text: &str) -> Option<Vec<u8>> {
    use base64::Engine;
    use base64::engine::general_purpose::GeneralPurpose;
    use base64::engine::{DecodePaddingMode, GeneralPurposeConfig};

    let engine = GeneralPurpose::new(
        &base64::alphabet::STANDARD,
        GeneralPurposeConfig::new()
            .with_decode_allow_trailing_bits(true)
            .with_decode_padding_mode(DecodePaddingMode::Indifferent),
    );
    let text: String = text
        .chars()
        .filter(|character| !character.is_ascii_whitespace())
        .collect();
    engine.decode(text).ok()
}

/// Tests membership using `SameValueZero`, unless the result depends on registers.
fn contains<'a>(members: &[Value<'a>], key: &Value<'a>) -> Option<bool> {
    let mut unknown = false;
    for member in members {
        match semantics::same_value_zero(member, key) {
            Some(true) => return Some(true),
            Some(false) => {}
            None => unknown = true,
        }
    }
    (!unknown).then_some(false)
}

/// Applies `ToString` when the value is determined by program bytes.
fn text_units<'a>(value: &Value<'a>) -> Evaluation<'a, JsString> {
    semantics::text(value).ok_or_else(|| match value {
        Value::Symbolic(_) => Stop::unsupported(&format!("joining {}", value.expr())),
        value => Stop::unsupported(&format!("text of {}", value.expr())),
    })
}

/// Resolves a builtin at `object.name` without constructing its full path.
fn builtin_at(object: &str, name: &str) -> Option<Builtin> {
    BUILTINS
        .iter()
        .find(|(_, path)| is_member(path, object, name))
        .map(|&(builtin, _)| builtin)
}

/// Resolves instance method `name` inherited from `prototype`.
pub(super) fn method<'a>(prototype: &str, name: &str) -> Option<Value<'a>> {
    builtin_at(prototype, name).map(|builtin| Value::function(Callable::Builtin(builtin)))
}

/// Resolves the global at `object.name`, or `name` when the object path is empty.
pub(super) fn member<'a>(object: &str, name: &str) -> Value<'a> {
    if let Some(builtin) = builtin_at(object, name) {
        return Value::function(Callable::Builtin(builtin));
    }
    let path = match object {
        "" => name.to_owned(),
        object => format!("{object}.{name}"),
    };
    match &*path {
        "WeakSet" => Value::function(Callable::Builtin(Builtin::Set)),
        "WeakMap" => Value::function(Callable::Builtin(Builtin::Map)),
        "Number.NaN" => Value::Number(f64::NAN),
        "Number.POSITIVE_INFINITY" => Value::Number(f64::INFINITY),
        "Number.NEGATIVE_INFINITY" => Value::Number(f64::NEG_INFINITY),
        "Atomics" | "Intl" | "JSON" | "Math" | "Reflect" => Value::Namespace(Rc::new(path)),
        _ if is_standard_function(&path) => Value::function(Callable::Standard(path)),
        _ => Value::symbolic(Term::Global(path)),
    }
}

/// Whether `path` is `object.name`, or `name` when `object` is empty.
fn is_member(path: &str, object: &str, name: &str) -> bool {
    match object {
        "" => path == name,
        object => {
            path.strip_prefix(object)
                .and_then(|rest| rest.strip_prefix('.'))
                == Some(name)
        }
    }
}

/// Checks for a function shared by every realm, as scripts do before trusting a realm's
/// builtins.
fn is_standard_function(path: &str) -> bool {
    match path.split_once('.') {
        None => CONSTRUCTORS.contains(&path),
        Some(("Reflect", _)) => true,
        Some(("Math", name)) => name.starts_with(|first: char| first.is_ascii_lowercase()),
        Some(_) => STATIC_FUNCTIONS.contains(&path),
    }
}

const CONSTRUCTORS: &[&str] = &[
    "Array",
    "ArrayBuffer",
    "BigInt",
    "Boolean",
    "DataView",
    "Date",
    "Error",
    "Float32Array",
    "Float64Array",
    "Function",
    "Int16Array",
    "Int32Array",
    "Int8Array",
    "Map",
    "Number",
    "Object",
    "Promise",
    "Proxy",
    "RangeError",
    "RegExp",
    "Set",
    "String",
    "Symbol",
    "TextDecoder",
    "TextEncoder",
    "TypeError",
    "Uint16Array",
    "Uint32Array",
    "Uint8Array",
    "Uint8ClampedArray",
    "WeakMap",
    "WeakSet",
];

const STATIC_FUNCTIONS: &[&str] = &[
    "Array.from",
    "Array.isArray",
    "Array.of",
    "ArrayBuffer.isView",
    "Number.isFinite",
    "Number.isInteger",
    "Number.isNaN",
    "Object.assign",
    "Object.create",
    "Object.defineProperty",
    "Object.entries",
    "Object.freeze",
    "Object.getOwnPropertyDescriptor",
    "Object.getOwnPropertyNames",
    "Object.getPrototypeOf",
    "Object.keys",
    "Object.values",
    "String.fromCharCode",
];

#[cfg(test)]
mod tests {
    use oxc::syntax::operator::BinaryOperator;

    use super::super::{Run, semantics};
    use super::*;
    use crate::js::ast::ParsedScript;
    use crate::vm::session::Session;

    fn number(value: Evaluation<'_, Value<'_>>) -> f64 {
        match value {
            Ok(Value::Number(number)) => number,
            _ => panic!("not a number"),
        }
    }

    #[test]
    fn math_follows_javascript() {
        let parsed = ParsedScript::parse("t", "").expect("an empty script parses");
        let session = Session::empty(parsed.script());
        let mut run = Run::method(&session);
        let mut call = |builtin, arguments: &[f64]| {
            let arguments = arguments.iter().copied().map(Value::Number).collect();
            number(run.builtin(builtin, Value::Undefined, arguments))
        };
        assert!(call(Builtin::Min, &[0.0, -0.0]).is_sign_negative());
        assert!(call(Builtin::Max, &[-0.0, 0.0]).is_sign_positive());
        assert!(call(Builtin::Max, &[1.0, f64::NAN, 2.0]).is_nan());
        assert_eq!(call(Builtin::Min, &[]), f64::INFINITY);
        assert!(call(Builtin::Pow, &[1.0, f64::INFINITY]).is_nan());
        assert!(call(Builtin::Pow, &[2.0]).is_nan());
        assert!(call(Builtin::Floor, &[]).is_nan());
    }

    /// Checks `SameValueZero` membership: the set contains 1, "1", NaN, and 0 after duplicate
    /// removal.
    #[test]
    fn a_set_keeps_each_member_once() {
        let parsed = ParsedScript::parse("t", "").expect("an empty script parses");
        let session = Session::empty(parsed.script());
        let mut run = Run::method(&session);
        let source = [1.0, 1.0, f64::NAN, f64::NAN, 0.0, -0.0].map(Value::Number);
        let mut source = source.to_vec();
        source.insert(2, Value::string("1"));
        let Ok(Value::Set(members)) =
            run.builtin(Builtin::Set, Value::Undefined, vec![Value::array(source)])
        else {
            panic!("new Set of an array is not a set");
        };
        assert_eq!(members.borrow().len(), 4);
        let mut has = |key: f64| {
            let set = Value::Set(members.clone());
            let has = run.builtin(Builtin::Has, set, vec![Value::Number(key)]);
            matches!(has, Ok(Value::Bool(true)))
        };
        assert!(has(f64::NAN));
        assert!(has(-0.0));
        assert!(!has(2.0));
    }

    /// Checks that each builtin and its global path resolve to each other.
    #[test]
    fn every_builtin_is_found_at_its_path() {
        let builtin_of = |value: Value<'_>| match value {
            Value::Function(callable) => match *callable {
                Callable::Builtin(found) => Some(found),
                _ => None,
            },
            _ => None,
        };
        for &(builtin, path) in BUILTINS {
            assert_eq!(builtin_of(member("", path)), Some(builtin), "{path}");
            if let Some((object, name)) = path.rsplit_once('.') {
                let found = builtin_of(member(object, name));
                assert_eq!(
                    found,
                    Some(builtin),
                    "{path} is not found as member {name} of {object}"
                );
            }
            let value = Value::function(Callable::Builtin(builtin));
            assert_eq!(
                value.expr(),
                Term::Global(path.into()),
                "{path} does not print as its path"
            );
        }
        assert!(
            method("Array.prototype", "splice").is_none(),
            "an array method that is not a builtin is not followed"
        );
        assert!(
            matches!(member("", "Array.prototype.splice"), Value::Symbolic(_)),
            "what is not a builtin stays a global the registers decide"
        );
        let Value::Function(random) = member("Math", "random") else {
            panic!("Math.random is not a function");
        };
        assert!(
            matches!(&*random, Callable::Standard(path) if path == "Math.random"),
            "a standard function that is not a builtin is known to exist"
        );
    }

    /// Surrogate halves survive until `join` or `+` puts them together. Length, indexing, and
    /// `charCodeAt` operate on code units, and a string with a lone surrogate prints as units.
    #[test]
    fn strings_are_code_units() {
        let parsed = ParsedScript::parse("t", "").expect("an empty script parses");
        let session = Session::empty(parsed.script());
        let mut run = Run::method(&session);
        let mut call = |builtin: Builtin, this, arguments| {
            let Ok(value) = run.builtin(builtin, this, arguments) else {
                panic!("{builtin:?} failed");
            };
            value
        };
        let halves = [55356.0, 56826.0, 55356.0, 56824.0].map(|unit| {
            call(
                Builtin::FromCharCode,
                Value::Undefined,
                vec![Value::Number(unit)],
            )
        });
        let joined = call(
            Builtin::Join,
            Value::array(halves.to_vec()),
            vec![Value::string("")],
        );
        let string = Value::String([0x61, 0xd83c, 0x62].into_iter().collect());
        let codes = [1.0, -1.0].map(|index| {
            call(
                Builtin::CharCodeAt,
                string.clone(),
                vec![Value::Number(index)],
            )
            .expr()
        });
        let sum = halves
            .into_iter()
            .reduce(|left, right| semantics::binary_value(BinaryOperator::Addition, left, right))
            .expect("there are four halves");
        for string in [joined, sum] {
            let text = semantics::text(&string).and_then(|text| text.text());
            assert_eq!(text.as_deref(), Some("🇺🇸"));
        }
        let mut read: Vec<String> = codes.iter().map(ToString::to_string).collect();
        read.push(string.expr().to_string());
        let keys = [
            Value::Number(1.0),
            Value::string("2"),
            Value::Number(3.0),
            Value::string("length"),
        ];
        for key in keys {
            let Ok(value) = run.get(&string, &Key::from(key)) else {
                panic!("reading a string member failed");
            };
            read.push(value.expr().to_string());
        }
        assert_eq!(
            read,
            [
                "55356",
                "NaN",
                "<String.fromCharCode(97, 55356, 98)>",
                "<String.fromCharCode(55356)>",
                "\"b\"",
                "undefined",
                "3"
            ]
        );
    }
}
