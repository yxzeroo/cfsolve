//! The program string decoder, run natively.
//!
//! Each encrypted string record names its bytes in the program and a key. The decoder derives a
//! record key with BLAKE3, checks a keyed BLAKE3 MAC of the ciphertext, and XORs the ciphertext
//! with a BLAKE3 keystream. Interpreting it dominates string decryption, which every handler run
//! that loads a string constant needs.
//!
//! Builds spell the decoder differently and change its constants, but not its steps. The native
//! version reads the constants from the functions the decoder uses, then encrypts sample strings
//! and accepts the script's decoder only if it decrypts them all. Records outside what the native
//! version reproduces exactly, including every record the script would reject, are interpreted.

use std::collections::BTreeSet;

use oxc::ast::ast::{
    ArrayExpression, BinaryExpression, Expression, Function, IdentifierReference, Statement,
};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::{ScopeFlags, SymbolId};
use oxc::syntax::operator::BinaryOperator;

use super::copies::Copies;
use super::intrinsic::{self, Counter, Intrinsic};
use super::mix32::Mix32;
use super::run::Run;
use crate::candidates;
use crate::js;
use crate::js::ast::{self, Script};
use crate::vm::session::Session;
use crate::vm::value::{Callable, JsString, Value};
use crate::vm::{convert, extract};

/// Set in a record's flags if its string is as long as its text, without NUL padding.
const UNPADDED: i32 = 65_536;

/// Bytes a record stores before its ciphertext: the header the key is derived from, and the
/// length of the text.
const PREFIX: usize = 18;

/// A decoder's constants.
#[derive(Clone, Copy)]
pub(crate) struct StringDecoder {
    mixer: Mix32,
    /// Subtracted from every program byte before it is unmasked.
    shift: u8,
    /// The first word of the block the record key is derived from.
    block: f64,
    /// The first word of each keystream block.
    stream: f64,
    order: Order,
    /// The function the decoder passes the parts of a record to, in builds with such a function.
    pub(super) unpacker: Option<Unpacker>,
}

/// A function that takes a record's elements one by one, as `decode(record, measure) { return
/// unpack(record[0], record[1], ..., measure, ...); }` calls it. If it is to `measure`, it returns
/// the length of the text instead.
#[derive(Clone, Copy)]
pub(super) struct Unpacker {
    /// See [`intrinsic::address`].
    pub address: usize,
    /// What each argument is: an element of the record, or `None` for whether to measure.
    arguments: [Option<usize>; 8],
}

impl Unpacker {
    /// Finds the function `decoder` passes a record on to.
    fn of<'ast>(session: &Session<'ast>, decoder: &'ast Function<'ast>) -> Option<Self> {
        let script = session.script;
        let parameters = extract::parameters(&decoder.params)?;
        let [record, measure] = parameters[..] else {
            return None;
        };
        let [Statement::ReturnStatement(returned)] = &decoder.body.as_deref()?.statements[..]
        else {
            return None;
        };
        let (callee, passed) = ast::direct_call(returned.argument.as_ref()?)?;
        let arguments: Vec<Option<usize>> = passed
            .iter()
            .map(|argument| {
                let argument = argument.as_expression()?.without_parentheses();
                if script.refers_to(argument, measure.symbol_id()) {
                    return Some(None);
                }
                let Expression::ComputedMemberExpression(element) = argument else {
                    return None;
                };
                script
                    .refers_to(&element.object, record.symbol_id())
                    .then(|| ast::index_literal(&element.expression))?
                    .map(Some)
            })
            .collect::<Option<_>>()?;
        let mut elements: Vec<usize> = arguments.iter().copied().flatten().collect();
        elements.sort_unstable();
        let arguments = arguments.try_into().ok()?;
        (elements == [0, 1, 2, 3, 4, 5, 6]).then_some(Self {
            address: intrinsic::address(session.function(script.binding(callee))?),
            arguments,
        })
    }

    /// The record whose elements a call passes, and the argument telling whether to measure.
    pub(super) fn record<T: Clone>(&self, arguments: &[T]) -> Option<(Vec<T>, T)> {
        let arguments: &[T; 8] = arguments.try_into().ok()?;
        let place = |element| self.arguments.iter().position(|&place| place == element);
        let record = (0..7)
            .map(|element| Some(arguments[place(Some(element))?].clone()))
            .collect::<Option<_>>()?;
        Some((record, arguments[place(None)?].clone()))
    }
}

/// A string record: where its bytes are, and what they are encrypted with.
struct Record {
    offset: f64,
    /// The length of the ciphertext and its padding.
    length: usize,
    /// Bytes mixed into every program byte.
    masks: [i32; 2],
    key: [u32; 8],
    flags: i32,
}

impl Record {
    fn read(record: &[Value<'_>]) -> Option<Self> {
        let [
            Value::Program,
            Value::Number(offset),
            Value::Number(length),
            Value::Number(low),
            Value::Number(high),
            Value::Array(key),
            rest @ ..,
        ] = record
        else {
            return None;
        };
        let flags = match rest {
            [] | [Value::Undefined, ..] => 0,
            [Value::Number(flags), ..] => js::int32(*flags),
            _ => return None,
        };
        Some(Self {
            offset: *offset,
            length: convert::length(*length)?,
            masks: [js::int32(*low), js::int32(*high)],
            key: intrinsic::words(key.borrow().get(..8)?)?,
            flags,
        })
    }

    /// The masks of the record's byte at `position`: the bytes to XOR before and after
    /// subtracting, and the one to subtract.
    fn mask(&self, seed: f64, position: usize, order: Order) -> [i32; 3] {
        let mixed = js::int32(seed + 2_654_435_769.0 * position as f64);
        let [low, high] = self.masks;
        let (own, place) = ((low ^ high) & 255, (mixed >> 16) & 255);
        match order {
            Order::PlaceFirst => [own ^ place, 0, mixed & 255],
            Order::PlaceLast => [own, place, mixed & 255],
        }
    }
}

/// When the decoder XORs a byte with the mask of its place, which it also subtracts one from.
#[derive(Clone, Copy)]
enum Order {
    /// Before subtracting.
    PlaceFirst,
    /// After subtracting.
    PlaceLast,
}

impl StringDecoder {
    /// Recognizes the session's record decoder.
    pub(crate) fn recognize(session: &Session<'_>) -> Option<Self> {
        let functions = used_functions(session, session.record_decoder?);
        let mixers = functions.iter().filter_map(|function| {
            match session.intrinsics.get(&intrinsic::address(function)) {
                Some(Intrinsic::Mix32(mixer)) => Some(*mixer),
                _ => None,
            }
        });
        let mixer = candidates::exactly_one(mixers, "string decoder mixer").ok()?;
        let mut blocks = Blocks::default();
        for function in &functions {
            blocks.visit_function(function, ScopeFlags::Function);
        }
        let shift = candidates::exactly_one(blocks.shift, "program byte shift").ok()?;
        let block = candidates::exactly_one(blocks.key, "record key block").ok()?;
        let stream = candidates::exactly_one(blocks.stream, "keystream block").ok()?;
        let unpacker = Unpacker::of(session, session.record_decoder?);
        let decoder = [Order::PlaceFirst, Order::PlaceLast]
            .into_iter()
            .map(|order| Self {
                mixer,
                shift,
                block: f64::from(block),
                stream: f64::from(stream),
                order,
                unpacker,
            })
            .find(|decoder| decoder.agrees(session, false))?;
        let measures = decoder.unpacker.is_some() && decoder.agrees(session, true);
        Some(Self {
            unpacker: decoder.unpacker.filter(|_| measures),
            ..decoder
        })
    }

    /// Whether the script's decoder decrypts strings encrypted for the native one, with and
    /// without padding, across several keystream blocks and MAC chunks. If it `measures`, it
    /// returns the lengths of their texts.
    fn agrees(&self, session: &Session<'_>, measures: bool) -> bool {
        let Some(function) = session.record_decoder else {
            return false;
        };
        [("a", 0, 5), ("window", UNPADDED, 0), ("0123456789", 0, 0)]
            .into_iter()
            .chain([("pseudo-random", UNPADDED, 0)])
            .enumerate()
            .all(|(index, (text, flags, padding))| {
                // The last sample spans several blocks and chunks.
                let text = text.repeat(if index == 3 { 90 } else { 1 });
                let mut record = Record {
                    offset: 7.0 + index as f64,
                    length: text.len() + padding,
                    masks: [173, 91],
                    key: [11, 22, 33, 44, 55, 66, 77, u32::MAX],
                    flags,
                };
                if flags & UNPADDED != 0 {
                    record.length = text.len();
                }
                let program = self.encrypt(&record, text.as_bytes());
                let mut run = Run::new(session, &program, Vec::new(), Some(Copies::default()));
                let key = record.key.map(|word| Value::Number(f64::from(word)));
                let mut arguments = vec![Value::array(vec![
                    Value::Program,
                    Value::Number(record.offset),
                    Value::Number(record.length as f64),
                    Value::Number(f64::from(record.masks[0])),
                    Value::Number(f64::from(record.masks[1])),
                    Value::array(key.to_vec()),
                    Value::Number(f64::from(record.flags)),
                ])];
                if measures {
                    arguments.push(Value::Bool(true));
                }
                let callable = Callable::Script {
                    name: None,
                    function,
                    scope: None,
                };
                let outcome = run.invoke(&callable, Value::Undefined, arguments);
                let expected = format!("{text}{}", "\0".repeat(record.length - text.len()));
                let agrees = match outcome {
                    Ok(Value::String(decrypted)) => {
                        !measures && decrypted.text().as_deref() == Some(&*expected)
                    }
                    Ok(Value::Number(length)) => measures && length == text.len() as f64,
                    _ => false,
                };
                for scope in run.scopes() {
                    scope.borrow_mut().variables.clear();
                }
                agrees
            })
    }

    /// The key a record's strings and MAC use, derived from its place, length, and first bytes.
    fn key(&self, record: &Record, header: [i32; 4]) -> Option<[u32; 8]> {
        let [low, high] = record.masks;
        let mut block = [self.block, record.offset, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
        block[2] = f64::from(js::int32(record.length as f64) | record.flags);
        for (slot, word) in block[3..7].iter_mut().zip(header) {
            *slot = f64::from(word);
        }
        block[7] = f64::from(high << 8 | low);
        let mut words = [0u32; 16];
        words[..8].copy_from_slice(&intrinsic::words::<8>(&block.map(Value::Number))?);
        Some(intrinsic::compress(
            &record.key,
            &words,
            Counter::of(0.0),
            32,
            27,
        ))
    }

    /// Applies the keystream of `key` to `bytes`.
    fn apply_keystream(&self, key: &[u32; 8], bytes: &[u8]) -> Vec<u8> {
        let mut stream = [0u32; 8];
        bytes
            .iter()
            .enumerate()
            .map(|(index, byte)| {
                if index & 31 == 0 {
                    let mut block = [0u32; 16];
                    block[0] = js::int32(self.stream) as u32;
                    block[1] = (index >> 5) as u32;
                    stream = intrinsic::compress(key, &block, Counter::of(0.0), 8, 27);
                }
                byte ^ (stream[(index >> 2) & 7] >> ((index & 3) * 8)) as u8
            })
            .collect()
    }

    /// The MAC of a record's ciphertext, which also covers the key's first word.
    fn mac(&self, key: &[u32; 8], ciphertext: &[u8]) -> [u8; 16] {
        let mut text = Vec::with_capacity(4 + ciphertext.len());
        text.extend(key[0].to_le_bytes().map(u16::from));
        text.extend(ciphertext.iter().map(|&byte| u16::from(byte)));
        let bytes = 8 + 2 * text.len();
        let mac = mac(&text, bytes, 0, (bytes - 1) / 1024 + 1, true, key);
        std::array::from_fn(|index| (mac[index >> 2] >> (8 * (index & 3))) as u8)
    }

    /// Program bytes holding `text` as `record` describes it, to test the script's decoder.
    fn encrypt(&self, record: &Record, text: &[u8]) -> Vec<u8> {
        let header: [u8; 16] = std::array::from_fn(|index| (index * 37 + 5) as u8);
        let words = std::array::from_fn(|word| {
            i32::from_le_bytes(std::array::from_fn(|byte| header[4 * word + byte]))
        });
        let key = self.key(record, words).expect("sample records have a key");
        let ciphertext = self.apply_keystream(&key, text);
        let count = u16::try_from(text.len()).expect("sample strings are short");
        let mut plain = header.to_vec();
        plain.extend(count.to_be_bytes());
        plain.extend(&ciphertext);
        plain.resize(PREFIX + record.length, 0);
        plain.extend(self.mac(&key, &ciphertext));
        let seed = self.mixer.call(record.offset);
        let mut program = vec![0; record.offset as usize];
        program.extend(plain.iter().enumerate().map(|(position, &value)| {
            let [before, after, added] = record.mask(seed, position, self.order);
            let subtracted = (i32::from(value) ^ after) + added;
            (((subtracted & 255) ^ before) as u8).wrapping_add(self.shift)
        }));
        program
    }

    /// Decrypts `record` as the script would, or returns `None` to interpret it.
    pub(super) fn decrypt<'ast>(
        &self,
        run: &Run<'ast, '_>,
        record: &Value<'ast>,
    ) -> Option<Value<'ast>> {
        let (record, key, ciphertext) = self.open(run, record)?;
        let mut text: Vec<u16> = self
            .apply_keystream(&key, &ciphertext)
            .into_iter()
            .map(u16::from)
            .collect();
        if record.flags & UNPADDED == 0 {
            text.resize(record.length, 0);
        }
        Some(Value::String(JsString::from(text)))
    }

    /// The length of the text of `record`, without padding.
    pub(super) fn measure<'ast>(&self, run: &Run<'ast, '_>, record: &Value<'ast>) -> Option<f64> {
        let (_, _, ciphertext) = self.open(run, record)?;
        Some(ciphertext.len() as f64)
    }

    /// Reads and checks `record`, returning its key and ciphertext.
    fn open<'ast>(
        &self,
        run: &Run<'ast, '_>,
        record: &Value<'ast>,
    ) -> Option<(Record, [u32; 8], Vec<u8>)> {
        if run.setup.is_some() {
            return None;
        }
        let Value::Array(record) = record else {
            return None;
        };
        let record = Record::read(&record.borrow())?;
        let start = convert::index(record.offset)?;
        let stored = run
            .program
            .get(start..start.checked_add(PREFIX + record.length + 16)?)?;
        let seed = self.mixer.call(record.offset);
        let plain: Vec<u8> = stored
            .iter()
            .enumerate()
            .map(|(position, &byte)| {
                let [before, after, added] = record.mask(seed, position, self.order);
                (((i32::from(byte.wrapping_sub(self.shift)) ^ before) - added) ^ after) as u8
            })
            .collect();
        let header = std::array::from_fn(|word| {
            i32::from_le_bytes(std::array::from_fn(|byte| plain[4 * word + byte]))
        });
        let key = self.key(&record, header)?;
        let count = usize::from(u16::from_be_bytes([plain[16], plain[17]]));
        if count > record.length {
            return None;
        }
        let ciphertext = plain[PREFIX..PREFIX + count].to_vec();
        if self.mac(&key, &ciphertext) != plain[PREFIX + record.length..] {
            return None;
        }
        Some((record, key, ciphertext))
    }
}

/// The functions beside the class that `function` uses, directly or not, including itself.
fn used_functions<'ast>(
    session: &Session<'ast>,
    function: &'ast Function<'ast>,
) -> Vec<&'ast Function<'ast>> {
    struct References<'a> {
        script: Script<'a>,
        symbols: BTreeSet<SymbolId>,
    }

    impl<'a> Visit<'a> for References<'a> {
        fn visit_identifier_reference(&mut self, reference: &IdentifierReference<'a>) {
            self.symbols.extend(self.script.symbol(reference));
        }
    }

    let mut used = vec![function];
    let mut next = 0;
    while let Some(function) = used.get(next).copied() {
        next += 1;
        let mut references = References {
            script: session.script,
            symbols: BTreeSet::new(),
        };
        references.visit_function(function, ScopeFlags::Function);
        for symbol in references.symbols {
            if let Some(&function) = session.functions.get(&symbol)
                && !used.iter().any(|used| std::ptr::eq(*used, function))
            {
                used.push(function);
            }
        }
    }
    used
}

/// Constants of a decoder's functions, including the first words of the 16-word blocks they
/// compress.
#[derive(Default)]
struct Blocks {
    /// Bytes subtracted from elements: `<array>[<index>] - <shift>`.
    shift: BTreeSet<u8>,
    /// Of blocks with several computed words, which derive record keys.
    key: BTreeSet<u32>,
    /// Of blocks with one computed word, the counter of a keystream.
    stream: BTreeSet<u32>,
}

impl<'a> Visit<'a> for Blocks {
    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        if binary.operator == BinaryOperator::Subtraction
            && matches!(
                binary.left.without_parentheses(),
                Expression::ComputedMemberExpression(_)
            )
            && let Some(shift) = ast::number(&binary.right).and_then(convert::byte)
        {
            self.shift.insert(shift);
        }
        walk::walk_binary_expression(self, binary);
    }

    fn visit_array_expression(&mut self, array: &ArrayExpression<'a>) {
        walk::walk_array_expression(self, array);
        let words: Vec<Option<f64>> = array
            .elements
            .iter()
            .map(|word| {
                word.as_expression()
                    .and_then(|word: &Expression<'_>| ast::number(word))
            })
            .collect();
        if words.len() != 16 {
            return;
        }
        let Some(first) = words[0].filter(|&word| word != 0.0) else {
            return;
        };
        let first = js::int32(first) as u32;
        match words.iter().filter(|word| word.is_none()).count() {
            0 => {}
            1 => drop(self.stream.insert(first)),
            _ => drop(self.key.insert(first)),
        }
    }
}

/// The MAC function on `bytes` bytes of `text`, from chunk `chunk`, for keyed calls without a
/// prefix, as the decoder makes them.
fn mac(
    text: &[u16],
    bytes: usize,
    chunk: usize,
    chunks: usize,
    root: bool,
    key: &[u32; 8],
) -> [u32; 8] {
    const KEYED: u32 = 16;
    if chunks > 1 {
        let mut half = 1;
        while 2 * half < chunks {
            half *= 2;
        }
        let mut block = [0u32; 16];
        block[..8].copy_from_slice(&mac(text, bytes, chunk, half, false, key));
        block[8..].copy_from_slice(&mac(text, bytes, chunk + half, chunks - half, false, key));
        let flags = if root { 8 } else { 0 } | KEYED | 4;
        return intrinsic::compress(key, &block, Counter::of(0.0), 64, flags);
    }
    let mut state = *key;
    let start = chunk * 1024;
    let end = (start + 1024).min(bytes);
    let mut position = start;
    while position < end {
        let mut block = [0u32; 16];
        for (half, slot) in block.iter_mut().enumerate() {
            // Code unit index; the first four units are the zero prefix.
            let unit = (position / 2 + 2 * half).checked_sub(4);
            let word = match unit {
                Some(unit) if unit < text.len() => {
                    let low = text.get(unit + 1).map_or(0, |&unit| u32::from(unit));
                    u32::from(text[unit]) << 16 | low
                }
                _ => 0,
            };
            *slot = word.swap_bytes();
        }
        let last = position + 64 >= end;
        let length = if last { end - position } else { 64 };
        let flags = KEYED
            | u32::from(start == position)
            | if last { 2 } else { 0 }
            | if last && root { 8 } else { 0 };
        let counter = Counter::of(chunk as f64);
        state = intrinsic::compress(&state, &block, counter, length as u32, flags);
        position += 64;
    }
    state
}

#[cfg(test)]
mod tests {
    use std::{env, fs};

    use crate::script::Source;

    /// Recognizes the decoder of a saved deobfuscated script named by `CFSOLVE_DECODER_SCRIPT`.
    #[test]
    fn recognizes_saved_script() {
        let Some(path) = env::var_os("CFSOLVE_DECODER_SCRIPT") else {
            return;
        };
        let source = fs::read_to_string(path).expect("the saved script is readable");
        let source = Source::try_new(&source).expect("the saved script parses");
        let machine = source.machine().expect("the saved script builds a machine");
        assert!(machine.session.string_decoder.is_some(), "string decoder");
        assert!(machine.native_dispatch.is_some(), "native dispatch");
    }
}
