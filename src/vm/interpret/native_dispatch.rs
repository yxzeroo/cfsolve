//! Opcode decoding, run natively.
//!
//! The dispatch loop's fallback unmasks each opcode byte with the dispatch key and a mixer hash
//! of its position, then derives the next key from a polynomial in the key and opcode.
//! Interpreting it for every instruction costs about as much as a small handler.
//!
//! The extracted decoder must match [`DECODER`] (see [`super::pattern`]), and the helpers it calls
//! must be the recognized register setters, or return the registers. The helper that unmasks bytes
//! is recognized by what it returns (see [`Unmask`]). Positions the native version does not
//! reproduce exactly are interpreted.

use oxc::ast::ast::{CallExpression, Expression, Function, NumericLiteral};
use oxc::ast_visit::{Visit, walk};
use oxc::semantic::ScopeFlags;

use super::copies::Copies;
use super::formula::Formula;
use super::intrinsic::{self, Intrinsic};
use super::mix32::Mix32;
use super::pattern;
use super::register_helpers::Helper;
use super::run::Run;
use crate::candidates;
use crate::js;
use crate::js::ast::Binding;
use crate::vm::dispatch::{Decoded, Decoder};
use crate::vm::extract::Argument;
use crate::vm::session::Session;
use crate::vm::value::{Callable, Value};

/// The decoding statements of the dispatch loop, as [`crate::vm::dispatch::Dispatch`] extracts
/// them. `PARAMETERS` stands for the loop's parameter names (see [`template_parameters`]), and
/// `POSITION` and `KEY` for reads of the program counter and key, which are [`INLINE`] or call a
/// helper. `ACCUMULATE` stands for `key += position;` in builds that add the opcode to the key
/// before computing the next key, and for nothing in builds that compute it from the key directly.
/// `DECLARE` stands for `var position, key;` and `READ` for `key =` in builds that assign the
/// key to a loop local, and for `var position;` and `let key =` in builds that declare it in the
/// block. Register members are named as [`crate::vm::registers::Member`] names them.
const DECODER: &str = "
function decoder(PARAMETERS) {
    DECLARE
    position = POSITION;
    if (position !== position) return true;
    if (position < 0 || position >= program.length) throw Error();
    $setpc(registers, position + 1);
    READ KEY;
    position = $unmask(key ^ program[position] - $c_offset & 255, key, position);
    ACCUMULATE
    $setkey(registers, $e_next);
    return position;
}";

/// How the decoder reads the program counter and the key itself.
const INLINE: [&str; 2] = [
    "1 === registers.P ? registers.m ^ registers.v : registers.$",
    "1 === registers.R ? registers.m ^ registers.A : registers.aa",
];

/// The helpers that read them, by the names [`DECODER`] calls them.
const GETTERS: [&str; 2] = ["$getpc", "$getkey"];

/// A recognized opcode decoder and its constants.
pub(crate) struct NativeDispatch {
    unmask: Unmask,
    offset: f64,
    /// The next key, from `key` and `position`, the opcode.
    next: Formula<usize>,
    /// Whether the decoder adds the opcode to `key` before computing the next key.
    accumulates: bool,
}

/// `unmask(value, key, position)`, which undoes the position hash and key rotation:
///
/// ```js
/// value ^= 255 & (mix(position) ^ factor * key);
/// return (value << 8 | value) >>> (key & 7) & 255;
/// ```
///
/// The script caches the hashes, and spells the arithmetic in many ways.
#[derive(Clone, Copy)]
struct Unmask {
    mixer: Mix32,
    factor: f64,
}

impl Unmask {
    /// Finds the mixer and factor `function` uses, and accepts them if they compute what it
    /// returns for sample bytes, keys and positions.
    fn recognize<'ast>(session: &Session<'ast>, function: &'ast Function<'ast>) -> Option<Self> {
        let mut parts = Parts {
            session,
            mixers: Vec::new(),
            numbers: Vec::new(),
        };
        parts.visit_function(function, ScopeFlags::Function);
        let mixer = candidates::exactly_one(parts.mixers, "position mixer").ok()?;
        let samples: Vec<([i32; 3], f64)> = (0..48)
            .map(|index| {
                // Spread the samples over all bytes and keys, and near and far positions.
                let sample = [index * 101 + 7, index * 59 + 3, index * index * 523];
                let [value, key, position] = [sample[0] & 255, sample[1] & 255, sample[2]];
                let arguments = [value, key, position].map(|x| Value::Number(f64::from(x)));
                let returned = call(session, function, arguments.to_vec())?;
                Some(([value, key, position], returned.number()?))
            })
            .collect::<Option<_>>()?;
        parts.numbers.into_iter().find_map(|factor| {
            let unmask = Self { mixer, factor };
            samples
                .iter()
                .all(|&([value, key, position], returned)| {
                    f64::from(unmask.compute(value, key, position)) == returned
                })
                .then_some(unmask)
        })
    }

    fn compute(self, value: i32, key: i32, position: i32) -> i32 {
        let hash = js::int32(self.mixer.call(f64::from(position)));
        let value = value ^ 255 & (hash ^ js::int32(self.factor * f64::from(key)));
        (value << 8 | value) >> (key & 7) & 255
    }
}

/// The mixers a function calls, and the numbers in it.
struct Parts<'session, 'ast> {
    session: &'session Session<'ast>,
    mixers: Vec<Mix32>,
    numbers: Vec<f64>,
}

impl<'ast> Visit<'ast> for Parts<'_, 'ast> {
    fn visit_call_expression(&mut self, call: &CallExpression<'ast>) {
        if let Expression::Identifier(callee) = &call.callee
            && let Some(function) = free_function(self.session, self.session.script.binding(callee))
            && let Some(Intrinsic::Mix32(mixer)) =
                self.session.intrinsics.get(&intrinsic::address(function))
        {
            self.mixers.push(*mixer);
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_numeric_literal(&mut self, number: &NumericLiteral<'ast>) {
        self.numbers.push(number.value);
    }
}

/// The function `binding` names. A decoding run starts without overrides, so names resolve to
/// setup bindings, then to functions declared beside the class.
fn free_function<'ast>(
    session: &Session<'ast>,
    binding: Binding<'ast>,
) -> Option<&'ast Function<'ast>> {
    if session.bindings.contains_key(&binding) || session.unavailable.contains_key(&binding) {
        return None;
    }
    session.function(binding)
}

/// Calls `function` in a run started at program counter 42 under dispatch key 17.
fn call<'ast>(
    session: &Session<'ast>,
    function: &'ast Function<'ast>,
    arguments: Vec<Value<'ast>>,
) -> Option<Value<'ast>> {
    let mut run = Run::new(session, &[], Vec::new(), Some(Copies::default()));
    run.start_at(42, 17);
    let callable = Callable::Script {
        name: None,
        function,
        scope: None,
    };
    run.invoke(&callable, Value::Undefined, arguments).ok()
}

/// Template parameter names for the loop's `arguments`: one `registers` and one `program`,
/// and distinct names for the rest.
fn template_parameters(arguments: &[Argument]) -> Option<String> {
    let mut names = Vec::with_capacity(arguments.len());
    let (mut registers, mut program) = (0, 0);
    for (index, argument) in arguments.iter().enumerate() {
        names.push(match argument {
            Argument::Registers => {
                registers += 1;
                "registers".to_owned()
            }
            Argument::Program => {
                program += 1;
                "program".to_owned()
            }
            Argument::Machine | Argument::Other => format!("unused{index}"),
        });
    }
    (registers == 1 && program == 1).then(|| names.join(", "))
}

impl NativeDispatch {
    /// Recognizes `decoder`, called with `arguments`, in `session`.
    pub(crate) fn recognize<'ast>(
        session: &Session<'ast>,
        decoder: &'ast Decoder<'_>,
        arguments: &[Argument],
    ) -> Option<Self> {
        let parameters = template_parameters(arguments)?;
        let script = session.script;
        let helpers = pattern::binary_helpers(session);
        let calls = GETTERS.map(|getter| format!("{getter}(registers)"));
        let mut spellings = Vec::new();
        for position in [INLINE[0], &calls[0]] {
            for key in [INLINE[1], &calls[1]] {
                for (declare, read) in [
                    ("var position;", "let key ="),
                    ("var position, key;", "key ="),
                ] {
                    for accumulate in ["", "key += position;"] {
                        spellings.push([position, key, declare, read, accumulate]);
                    }
                }
            }
        }
        let (accumulates, captures) =
            spellings
                .into_iter()
                .find_map(|[position, key, declare, read, accumulate]| {
                    let source = DECODER
                        .replace("PARAMETERS", &parameters)
                        .replace("DECLARE", declare)
                        .replace("POSITION", position)
                        .replace("READ", read)
                        .replace("KEY", key)
                        .replace("ACCUMULATE", accumulate);
                    let template = pattern::template(&source);
                    let captures = pattern::matches_routine(
                        &template,
                        script,
                        decoder.function,
                        decoder.routine(),
                        &helpers,
                    )?;
                    Some((!accumulate.is_empty(), captures))
                })?;
        let function = |binding| free_function(session, binding);
        let intrinsic = |binding| {
            let address = intrinsic::address(function(binding)?);
            session.intrinsics.get(&address).copied()
        };
        let Intrinsic::Register(Helper::Pc { .. }) = intrinsic(captures.name("$setpc")?)? else {
            return None;
        };
        let Intrinsic::Register(Helper::Key { .. }) = intrinsic(captures.name("$setkey")?)? else {
            return None;
        };
        // A run starts with the counter and key in their registers.
        for (getter, value) in GETTERS.into_iter().zip([42.0, 17.0]) {
            if let Some(name) = captures.name(getter)
                && !matches!(call(session, function(name)?, vec![Value::Registers]),
                    Some(Value::Number(number)) if number == value)
            {
                return None;
            }
        }
        // Inlined helpers resolve as recognized, unless setup left them unavailable.
        let mut inlined = captures.helpers.iter();
        if inlined.any(|binding| session.unavailable.contains_key(binding)) {
            return None;
        }
        Some(Self {
            unmask: Unmask::recognize(session, function(captures.name("$unmask")?)?)?,
            offset: captures.constant("$c_offset")?,
            next: captures.formula("$e_next")?.bind(&["key", "position"])?,
            accumulates,
        })
    }

    /// Decodes the opcode at `pc` with dispatch key `key`, or returns `None` to interpret it.
    pub(crate) fn decode(&self, program: &[u8], pc: u32, key: u8) -> Option<Decoded> {
        // A run starts with the program counter and key in their registers, which the register
        // model reads back unmasked.
        let position = i32::try_from(pc).ok()?;
        let byte = *program.get(pc as usize)?;
        let key = i32::from(key);
        let value = key ^ (js::int32(f64::from(byte) - self.offset) & 255);
        let opcode = self.unmask.compute(value, key, position);
        let key = if self.accumulates {
            f64::from(key) + f64::from(opcode)
        } else {
            f64::from(key)
        };
        let next = self.next.evaluate(&[key, f64::from(opcode)])?;
        // The key setter stores signed integers other than -0 as given, and decoding then needs
        // a byte.
        if next.fract() != 0.0 || !(0.0..=255.0).contains(&next) || next.is_sign_negative() {
            return None;
        }
        Some(Decoded {
            opcode: u8::try_from(opcode).ok()?,
            key: next as u8,
        })
    }
}
