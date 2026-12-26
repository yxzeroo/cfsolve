//! Forward dataflow analysis of listing control flow.
//!
//! [`Graph::forward`] is the VM walk: straight-line code carries facts by value, and only joins
//! intersect them. [`forward`] is that intersection for callers that bring their own [`Facts`].

use std::collections::btree_map::Entry as MapEntry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::ControlFlow;
use std::{iter, mem};

use super::{Effect, Instruction, Instructions, Listing, Path};

/// Few registers are live at a time. A vector keeps a fork to one allocation.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Registers<T>(pub(super) Vec<(u8, T)>);

impl<T> Registers<T> {
    pub(super) fn new() -> Self {
        Self(Vec::new())
    }

    pub(super) fn get(&self, register: u8) -> Option<&T> {
        self.0
            .iter()
            .rev()
            .find_map(|(key, value)| (*key == register).then_some(value))
    }

    pub(super) fn assign(&mut self, register: u8, value: Option<T>) {
        let slot = self.0.iter().rposition(|(key, _)| *key == register);
        match (slot, value) {
            (Some(i), Some(value)) => self.0[i].1 = value,
            (None, Some(value)) => self.0.push((register, value)),
            (Some(i), None) => {
                self.0.swap_remove(i);
            }
            (None, None) => {}
        }
    }
}

/// Sets `key` to `value`, or forgets it when `value` is unknown.
pub(crate) fn assign<K: Ord, V>(facts: &mut BTreeMap<K, V>, key: K, value: Option<V>) {
    match value {
        Some(value) => facts.insert(key, value),
        None => facts.remove(&key),
    };
}

/// Index control flow once for the normal and exceptional walks. Only joins need
/// an intersection. Along a straight line we can carry the facts by value.
pub(super) struct Graph<'a> {
    instructions: &'a Instructions,
    /// Whether several paths lead to each instruction, in the listing's order.
    joins: Vec<bool>,
}

/// Facts on entry to each instruction, in the listing's order, where they were kept.
pub(super) type Incoming<T> = Vec<Option<Registers<T>>>;

impl<'a> Graph<'a> {
    pub(super) fn new(listing: &'a Listing) -> Self {
        let instructions = &listing.instructions;
        let mut joins = vec![false; instructions.len()];
        let mut seen = vec![false; instructions.len()];
        for instruction in instructions.values() {
            for next in instruction.exits() {
                if let Some(next) = instructions.place(next) {
                    joins[next] |= mem::replace(&mut seen[next], true);
                }
            }
        }
        Self {
            instructions,
            joins,
        }
    }

    /// Keep facts for the instructions the rewrite needs, plus entries and joins.
    /// No terminal path can contribute facts to another instruction. `transfer` is given the
    /// instruction's place.
    pub(super) fn forward<T: Clone + PartialEq>(
        &self,
        entries: impl IntoIterator<Item = (u32, Registers<T>)>,
        keep: impl Fn(&Instruction) -> bool,
        mut transfer: impl FnMut(usize, &'a Path, &mut Registers<T>) -> bool,
    ) -> Incoming<T> {
        let mut incoming: Incoming<T> = Vec::new();
        incoming.resize_with(self.instructions.len(), || None);
        let mut pending = Vec::new();
        for (pc, facts) in entries {
            if let Some(place) = self.instructions.place(pc) {
                reach(&mut incoming, &mut pending, place, facts);
            }
        }
        while let Some(mut place) = pending.pop() {
            let mut facts = incoming[place].clone().expect("a pending place has facts");
            loop {
                let mut edges = self
                    .instructions
                    .at(place)
                    .paths
                    .iter()
                    .filter_map(|path| Some((path, path.exit.continues_at()?.pc)));
                // The last edge can take ownership of the original facts.
                let Some((last, next)) = edges.next_back() else {
                    break;
                };
                for (path, target) in edges {
                    let mut branch = facts.clone();
                    if transfer(place, path, &mut branch)
                        && let Some(target) = self.instructions.place(target)
                    {
                        reach(&mut incoming, &mut pending, target, branch);
                    }
                }
                if !transfer(place, last, &mut facts) {
                    break;
                }
                let Some(next) = self.instructions.place(next) else {
                    break;
                };
                if self.joins[next] || incoming[next].is_some() {
                    reach(&mut incoming, &mut pending, next, facts);
                    break;
                }
                if keep(self.instructions.at(next)) {
                    incoming[next] = Some(facts.clone());
                }
                place = next;
            }
        }
        incoming
    }
}

/// Merges incoming `facts` at `place`, revisiting it if facts are lost.
fn reach<T: PartialEq>(
    incoming: &mut Incoming<T>,
    pending: &mut Vec<usize>,
    place: usize,
    facts: Registers<T>,
) {
    let Some(known) = &mut incoming[place] else {
        incoming[place] = Some(facts);
        pending.push(place);
        return;
    };
    let before = known.0.len();
    known
        .0
        .retain(|(key, value)| facts.get(*key) == Some(value));
    if known.0.len() < before {
        pending.push(place);
    }
}

/// Rewrite only candidate paths. A catch can supply missing facts, but must
/// never erase facts from a normal entry.
pub(super) fn rewrite<T: Clone + PartialEq>(
    listing: &mut Listing,
    exceptions: &BTreeSet<u32>,
    candidate: impl Fn(&Effect) -> bool,
    transfer: impl Fn(&Path, &mut Registers<T>),
    rewrite_path: impl Fn(&mut Path, Registers<T>),
) {
    let keep = |instruction: &Instruction| instruction.effects().any(&candidate);
    if !listing.instructions.values().any(keep) {
        return;
    }
    let graph = Graph::new(listing);
    let step = |_, path: &Path, known: &mut Registers<T>| {
        transfer(path, known);
        true
    };
    let entry = |pc| (pc, Registers::new());
    let functions = listing.functions.iter().map(|function| function.pc);
    let hidden = listing.hidden.iter().map(|hidden| hidden.target.pc);
    let normal = graph.forward(functions.chain(hidden).map(entry), keep, step);
    let exceptional = graph.forward(exceptions.iter().copied().map(entry), keep, step);
    let known = iter::zip(normal, exceptional).map(|(normal, exceptional)| normal.or(exceptional));
    for (instruction, known) in iter::zip(listing.instructions.values_mut(), known) {
        let Some(known) = known else {
            continue;
        };
        for path in &mut instruction.paths {
            if path.effects.iter().any(&candidate) {
                rewrite_path(path, known.clone());
            }
        }
    }
}

/// Facts known on entry to an instruction. The VM walk uses [`Registers`] instead.
pub(crate) trait Facts: Clone {
    /// Intersects with `other` and returns whether facts were lost. Facts only shrink, which
    /// ensures termination.
    fn meet(&mut self, other: &Self) -> bool;
}

impl<K: Ord + Clone, V: PartialEq + Clone> Facts for BTreeMap<K, V> {
    fn meet(&mut self, other: &Self) -> bool {
        let before = self.len();
        self.retain(|key, value| other.get(key) == Some(value));
        self.len() < before
    }
}

/// Computes entry facts for instructions reachable from `entries`. `transfer` updates a copy of
/// facts for one instruction path and reports whether it can run, or stops the analysis. Facts
/// propagate through the exit only if the path can run.
///
/// Only recorded exits propagate facts, so function entries and hidden branch targets need
/// explicit entries. Reaching a position without an instruction ends that path.
pub(crate) fn forward<'listing, F: Facts, B>(
    listing: &'listing Listing,
    entries: impl IntoIterator<Item = (u32, F)>,
    mut transfer: impl FnMut(u32, &'listing Path, &mut F) -> ControlFlow<B, bool>,
) -> ControlFlow<B, BTreeMap<u32, F>> {
    let mut incoming = BTreeMap::new();
    let mut pending = VecDeque::new();
    for (pc, facts) in entries {
        reach_facts(&mut incoming, &mut pending, pc, facts);
    }
    while let Some(pc) = pending.pop_front() {
        let Some(instruction) = listing.instructions.get(&pc) else {
            continue;
        };
        // The last path takes the entry facts rather than a copy.
        let entries = iter::repeat_n(incoming[&pc].clone(), instruction.paths.len());
        for (path, mut facts) in iter::zip(&instruction.paths, entries) {
            match transfer(pc, path, &mut facts) {
                ControlFlow::Break(stop) => return ControlFlow::Break(stop),
                ControlFlow::Continue(false) => continue,
                ControlFlow::Continue(true) => {}
            }
            if let Some(next) = path.exit.continues_at() {
                reach_facts(&mut incoming, &mut pending, next.pc, facts);
            }
        }
    }
    ControlFlow::Continue(incoming)
}

/// Merges incoming `facts` at `pc`, revisiting `pc` if facts are lost.
fn reach_facts<F: Facts>(
    incoming: &mut BTreeMap<u32, F>,
    pending: &mut VecDeque<u32>,
    pc: u32,
    facts: F,
) {
    match incoming.entry(pc) {
        MapEntry::Vacant(vacant) => {
            vacant.insert(facts);
            pending.push_back(pc);
        }
        MapEntry::Occupied(mut known) => {
            if known.get_mut().meet(&facts) {
                pending.push_back(pc);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::{Constant, Effect, Exit, Instruction, Term};

    type Constants = Registers<Term>;

    fn set(register: u8, text: &str) -> Effect {
        Effect::Set(register, Term::Const(Constant::String(text.into())))
    }

    fn path(effects: Vec<Effect>, exit: Exit) -> Path {
        Path {
            conditions: Vec::new(),
            effects,
            exit,
        }
    }

    fn listing_with_loop() -> Listing {
        let next = |pc| Exit::Next { pc, key: 0 };
        // Two edges lead from 0 to 1. Instruction 1 loops and exits to 2, past the program.
        let paths = [
            vec![
                path(vec![set(1, "a"), set(2, "x")], next(1)),
                path(vec![set(1, "a"), set(2, "y")], next(1)),
            ],
            vec![
                path(vec![set(3, "loop")], next(1)),
                path(vec![], next(2)),
                path(vec![], Exit::Return),
            ],
        ];
        let mut listing = Listing::default();
        for (pc, paths) in (0..).zip(paths) {
            let instruction = Instruction {
                pc,
                key: 0,
                opcode: 0,
                paths,
            };
            listing.instructions.insert(pc, instruction);
        }
        listing
    }

    #[test]
    fn graph_keeps_only_shared_facts() {
        let listing = listing_with_loop();
        let constants = |_, path: &Path, facts: &mut Constants| {
            for effect in &path.effects {
                if let Effect::Set(register, value) = effect {
                    facts.assign(*register, Some(value.clone()));
                }
            }
            true
        };
        let incoming = Graph::new(&listing).forward([(0, Constants::new())], |_| true, constants);
        let shared = || Registers(vec![(1, Term::Const(Constant::String("a".into())))]);
        assert_eq!(
            incoming,
            [Some(Constants::new()), Some(shared())],
            "only register 1 agrees on every incoming path"
        );
    }

    #[test]
    fn forward_keeps_only_shared_facts() {
        let listing = listing_with_loop();
        let constants = |_, path: &Path, facts: &mut BTreeMap<u8, Term>| {
            for effect in &path.effects {
                if let Effect::Set(register, value) = effect {
                    facts.insert(*register, value.clone());
                }
            }
            ControlFlow::<(), bool>::Continue(true)
        };
        let incoming = forward(&listing, [(0, BTreeMap::new())], constants);
        let shared = || BTreeMap::from([(1, Term::Const(Constant::String("a".into())))]);
        let expected = BTreeMap::from([(0, BTreeMap::new()), (1, shared()), (2, shared())]);
        assert_eq!(incoming, ControlFlow::Continue(expected));
    }
}
