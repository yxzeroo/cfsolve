//! One parsed, deobfuscated iframe or orchestrator script shared across session extractors.

use std::sync::OnceLock;

use anyhow::{Result, anyhow};
use self_cell::self_cell;

use crate::js::ast::{ParsedScript, Script};
use crate::stage2::array_marker;
use crate::stage2::replay::Globals;
use crate::stage2::trace::Trace;
use crate::vm::{Definition, Listing, Machine};

/// The VM a script defines, or why recovery failed. Recovery runs with the parse because the
/// definition borrows the tree; the error surfaces only when the VM is requested.
struct Recovered<'a>(Result<Definition<'a>>);

self_cell!(
    struct Cell {
        owner: ParsedScript,
        #[covariant]
        dependent: Recovered,
    }
);

/// A parsed iframe script shared by encoder extraction, parameter merging, scene recovery, and
/// VM analysis. Rejects scripts with recoverable parse errors.
pub struct Source {
    parsed: Cell,
    facts: OnceLock<Facts>,
}

// SAFETY: The definition holds only shared references into the tree the `ParsedScript` owns, and
// plain data. `ParsedScript` is `Send` and `Sync` because the tree is immutable once built; see
// its implementations.
unsafe impl Send for Cell {}
// SAFETY: See `Send` above.
unsafe impl Sync for Cell {}

/// What an iframe's script says about itself that later payloads report.
pub(crate) struct Facts {
    pub trace: Option<Trace>,
    pub globals: Globals,
    pub array_marker: Option<String>,
}

impl Source {
    /// Parses `text` and recovers its VM. Errors from VM recovery are deferred until the VM is
    /// requested.
    pub fn try_new(text: &str) -> Result<Self> {
        let parsed = ParsedScript::parse("deobfuscated script", text)?;
        Ok(Self {
            parsed: Cell::new(parsed, |parsed| {
                Recovered(Definition::from_script(parsed.script()))
            }),
            facts: OnceLock::new(),
        })
    }

    /// The script's facts, read the first time they are asked for.
    pub(crate) fn facts(&self) -> &Facts {
        self.facts.get_or_init(|| Facts {
            trace: Trace::recover(self),
            globals: Globals::recover(self),
            array_marker: array_marker::recover(self),
        })
    }

    #[must_use]
    pub(crate) fn text(&self) -> &str {
        self.script().source
    }

    pub(crate) fn script(&self) -> Script<'_> {
        self.parsed.borrow_owner().script()
    }

    /// The VM the script defines, ready to decode one program.
    pub fn machine(&self) -> Result<Machine<'_>> {
        match &self.parsed.borrow_dependent().0 {
            Ok(definition) => Machine::try_new(definition),
            Err(error) => Err(anyhow!("{error:#}")),
        }
    }

    /// Disassembles `program` from its entry using [`Machine::disassemble`]. Probe analysis
    /// uses separate settings; see [`crate::stage2::analysis::analyze()`].
    pub fn disassemble(&self, program: &[u8]) -> Result<Listing> {
        self.machine()?.disassemble(program)
    }
}
