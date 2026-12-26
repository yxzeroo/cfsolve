//! A session's VM, found in its script and ready to decode instructions.

use std::rc::Rc;

use anyhow::{Context, Result};
use oxc::ast::ast::{Class, Function, FunctionBody};
use oxc::semantic::SymbolId;

use super::HashMap;
use super::dispatch::{Decoded, Dispatch};
use super::extract::{self, Prelude, RunFunction};
use super::interpret::{self, Decrypted, Invocation, MAXIMUM_PATHS, NativeDispatch, Way};
use super::output::{Cause, Failure, Instruction, Path, Position};
use super::session::Session;
use super::value::Value;
use crate::js::ast::Script;

/// The VM class, enclosing function body, run function layout, opcode decoder, and statements
/// executed before its scope is entered, in the script that defines them.
pub struct Definition<'a> {
    pub(super) script: Script<'a>,
    pub(super) body: &'a FunctionBody<'a>,
    pub(super) class: &'a Class<'a>,
    pub(super) prelude: Vec<Prelude<'a>>,
    /// Functions declared beside the class: handlers and their helpers.
    pub(super) functions: HashMap<SymbolId, &'a Function<'a>>,
    pub(super) run: RunFunction<'a>,
    /// Where the program runner starts a program.
    pub(super) entry: Position,
    dispatch: Dispatch<'a>,
}

impl<'a> Definition<'a> {
    /// Finds the VM in `script` from its program runner. Fails unless the run function's
    /// dispatch loop has the expected shape.
    pub(crate) fn from_script(script: Script<'a>) -> Result<Self> {
        let found = extract::find(script).context("finding the VM")?;
        let functions = extract::functions(&found.body.statements);
        let run = extract::run_function(script, &functions, found.run)?;
        let dispatch = Dispatch::from_loop(&run.dispatch)?;
        Ok(Self {
            script,
            body: found.body,
            class: found.class,
            prelude: extract::prelude(script, found.body),
            functions,
            run,
            entry: found.entry,
            dispatch,
        })
    }
}

/// One session's VM, ready to decode instructions.
pub struct Machine<'definition> {
    definition: &'definition Definition<'definition>,
    pub(super) session: Session<'definition>,
    /// The opcode decoder, run natively, if it has the recognized shape.
    pub(super) native_dispatch: Option<NativeDispatch>,
}

/// A program, with the instance fields the constructor derives from it and the strings
/// decrypted from it so far. Decryption depends only on the program, so copies share the
/// decrypted strings.
#[derive(Clone)]
pub(super) struct Loaded<'program, 'definition> {
    program: &'program [u8],
    pub(super) fields: HashMap<String, Value<'definition>>,
    decrypted: Rc<Decrypted<'definition>>,
    traces: Rc<interpret::Traces<'definition>>,
}

impl<'definition> Machine<'definition> {
    /// Evaluates the VM's setup code and constructor.
    pub fn try_new(definition: &'definition Definition<'_>) -> Result<Self> {
        let definition: &'definition Definition<'definition> = definition;
        let session = Session::try_new(definition)?;
        let dispatch = &definition.dispatch;
        let native_dispatch =
            NativeDispatch::recognize(&session, &dispatch.decoder, &dispatch.arguments);
        Ok(Self {
            definition,
            session,
            native_dispatch,
        })
    }

    pub(super) fn load<'program>(&self, program: &'program [u8]) -> Loaded<'program, 'definition> {
        Loaded {
            program,
            fields: self.session.constructed(program),
            decrypted: Rc::default(),
            traces: Rc::default(),
        }
    }

    /// Summarizes the recovered VM for diagnostics: its entry, register layout, handlers,
    /// constructor fields, and setup bindings that could not be evaluated.
    #[must_use]
    pub fn describe(&self, program: &[u8]) -> String {
        use std::fmt::Write;

        let session = &self.session;
        let mut text = String::new();
        let mut line = |line: String| writeln!(text, "{line}").expect("strings accept writes");
        line(format!(
            "entry {:?}, layout {:?}",
            session.entry, session.layout
        ));
        let mut opcodes: Vec<_> = session.handlers.keys().collect();
        opcodes.sort_unstable();
        line(format!("{} handlers {opcodes:?}", opcodes.len()));
        line(format!(
            "native: dispatch {}, strings {}; record decoder {}; initial registers {:?}",
            self.native_dispatch.is_some(),
            session.string_decoder.is_some(),
            session.record_decoder.is_some(),
            session
                .initial
                .iter()
                .map(|(register, _)| register)
                .collect::<Vec<_>>(),
        ));
        let mut operations: Vec<_> = session
            .functions
            .iter()
            .filter_map(|(&symbol, function)| {
                let operation = session.intrinsics.get(&interpret::address(function))?;
                Some(format!(
                    "{}={operation:?}",
                    session.script.scoping.symbol_name(symbol)
                ))
            })
            .collect();
        operations.sort_unstable();
        line(format!("helpers {}", operations.join(", ")));
        let mut fields: Vec<_> = self
            .load(program)
            .fields
            .iter()
            .map(|(name, value)| {
                let value = value.expr().to_string();
                format!("{name}={}", value.chars().take(60).collect::<String>())
            })
            .collect();
        fields.sort_unstable();
        line(format!("fields {}", fields.join(", ")));
        let mut unavailable: Vec<_> = session
            .unavailable
            .iter()
            .map(|(binding, reason)| format!("  {}: {reason}", session.script.name(*binding)))
            .collect();
        unavailable.sort_unstable();
        line(format!("{} unavailable bindings", unavailable.len()));
        unavailable.into_iter().for_each(line);
        text
    }

    /// Where the program runner starts a program.
    #[must_use]
    pub fn entry(&self) -> Position {
        self.session.entry
    }

    pub fn instruction(&self, program: &[u8], pc: u32, key: u8) -> Result<Instruction, Failure> {
        self.instructions(program)(pc, key)
    }

    /// Returns a decoder of `program`'s instructions by position, which reads the program's
    /// string table once.
    pub fn instructions<'program>(
        &'program self,
        program: &'program [u8],
    ) -> impl Fn(u32, u8) -> Result<Instruction, Failure> + use<'program, 'definition> {
        let loaded = self.load(program);
        move |pc, key| self.decode(&loaded, pc, key)
    }

    pub(super) fn decode(
        &self,
        loaded: &Loaded<'_, 'definition>,
        pc: u32,
        key: u8,
    ) -> Result<Instruction, Failure> {
        let (opcode, invocation) = self.invocation(loaded, pc, key, &[])?;
        let mut paths = if let Some(paths) = loaded.traces.paths(&invocation, opcode) {
            paths
        } else {
            let fail = |cause| Failure { pc, key, cause };
            let ways = interpret::explore(&invocation).ok_or_else(|| {
                fail(Cause::TooManyPaths {
                    opcode,
                    limit: MAXIMUM_PATHS,
                })
            })?;
            if ways.taken.is_empty() {
                return Err(fail(Cause::Faults {
                    opcode,
                    reasons: ways.faults,
                }));
            }
            let mut paths: Vec<_> = ways.taken.into_iter().map(|way| way.path).collect();
            paths.shrink_to_fit();
            paths
        };
        merge_alternatives(&mut paths);
        Ok(Instruction {
            pc,
            key,
            opcode,
            paths,
        })
    }

    /// Probes need the handler's final fields, which traces omit.
    pub(super) fn probe(
        &self,
        loaded: &Loaded<'_, 'definition>,
        pc: u32,
        key: u8,
        register: u8,
        candidate: &str,
    ) -> Option<Vec<Way<'definition>>> {
        let known = [(register, Value::string(candidate))];
        let (_, invocation) = self.invocation(loaded, pc, key, &known).ok()?;
        let ways = interpret::explore(&invocation)?.taken;
        (!ways.is_empty()).then_some(ways)
    }

    fn invocation<'a>(
        &'a self,
        loaded: &'a Loaded<'_, 'definition>,
        pc: u32,
        key: u8,
        known: &'a [(u8, Value<'definition>)],
    ) -> Result<(u8, Invocation<'a, 'definition>), Failure> {
        let fail = |cause| Failure { pc, key, cause };
        if pc as usize >= loaded.program.len() {
            return Err(fail(Cause::PastEnd));
        }
        let native = self
            .native_dispatch
            .as_ref()
            .and_then(|native| native.decode(loaded.program, pc, key));
        let Decoded { opcode, key: next } = match native {
            Some(decoded) => decoded,
            None => self
                .definition
                .dispatch
                .decode(&self.session, loaded.program, pc, key)
                .map_err(|reason| fail(Cause::Undecoded { reason }))?,
        };
        let handler = self
            .session
            .handlers
            .get(&opcode)
            .copied()
            .ok_or_else(|| fail(Cause::NoHandler { opcode }))?;
        let invocation = Invocation {
            session: &self.session,
            program: loaded.program,
            fields: &loaded.fields,
            decrypted: &loaded.decrypted,
            pc: pc + 1,
            key: next,
            handler,
            known,
        };
        Ok((opcode, invocation))
    }
}
/// Merges paths that differ only in the outcome of a condition, as when a handler has a fast way
/// to compute the same result for numbers. Exploration lists a condition's true path right before
/// its false one.
fn merge_alternatives(paths: &mut Vec<Path>) {
    let mut index: usize = 0;
    while index + 1 < paths.len() {
        let (first, second) = (&paths[index], &paths[index + 1]);
        let merges = match (
            first.conditions.split_last(),
            second.conditions.split_last(),
        ) {
            (Some(((condition, true), shared)), Some(((other, false), also))) => {
                condition == other
                    && shared == also
                    && first.effects == second.effects
                    && first.exit == second.exit
            }
            _ => false,
        };
        if merges {
            paths.remove(index + 1);
            paths[index].conditions.pop();
            // The merged path may now pair with the one before it.
            index = index.saturating_sub(1);
        } else {
            index += 1;
        }
    }
}
