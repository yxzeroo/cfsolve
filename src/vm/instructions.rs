//! A listing's instructions, by program counter.
//!
//! Programs have some 60,000 instructions, and each analysis looks most of them up several times.
//! They are kept in order in one allocation, with a table of where each program counter's is, so
//! that a lookup is two reads. The interface is that of a [`BTreeMap`](std::collections::BTreeMap).

use std::fmt::{self, Debug, Formatter};
use std::iter;
use std::ops::{Bound, Index, RangeBounds};
use std::slice;

use super::output::Instruction;

#[derive(Clone, Default)]
pub struct Instructions {
    /// In order of their program counters.
    entries: Vec<(u32, Instruction)>,
    places: Places,
}

/// Where the instruction at each program counter is in the order of all.
#[derive(Clone, Default)]
pub(super) struct Places(
    /// One more than the place, or zero where there is no instruction.
    Vec<u32>,
);

impl Places {
    fn of(entries: &[(u32, Instruction)]) -> Self {
        let mut places = vec![0; entries.last().map_or(0, |(pc, _)| *pc as usize + 1)];
        for (place, (pc, _)) in (1..).zip(entries) {
            places[*pc as usize] = place;
        }
        Self(places)
    }

    pub(super) fn get(&self, pc: u32) -> Option<usize> {
        let place = *self.0.get(pc as usize)?;
        Some(place.checked_sub(1)? as usize)
    }
}

type Entry = (u32, Instruction);

fn pair((pc, instruction): &Entry) -> (&u32, &Instruction) {
    (pc, instruction)
}

impl Instructions {
    /// Where the instruction at `pc` is in the order of all.
    pub(super) fn place(&self, pc: u32) -> Option<usize> {
        self.places.get(pc)
    }

    /// The instruction at `place` in the order of all.
    pub(super) fn at(&self, place: usize) -> &Instruction {
        &self.entries[place].1
    }

    /// The instructions in order, and where each program counter's is among them.
    pub(super) fn into_parts(self) -> (Vec<Instruction>, Places) {
        let instructions = self.entries.into_iter();
        let instructions = instructions.map(|(_, instruction)| instruction).collect();
        (instructions, self.places)
    }

    #[must_use]
    pub fn get(&self, pc: &u32) -> Option<&Instruction> {
        Some(self.at(self.place(*pc)?))
    }

    pub fn get_mut(&mut self, pc: &u32) -> Option<&mut Instruction> {
        let place = self.place(*pc)?;
        Some(&mut self.entries[place].1)
    }

    #[must_use]
    pub fn contains_key(&self, pc: &u32) -> bool {
        self.place(*pc).is_some()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> Iter<'_> {
        self.entries.iter().map(pair)
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &u32> {
        self.entries.iter().map(|(pc, _)| pc)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &Instruction> {
        self.entries.iter().map(|(_, instruction)| instruction)
    }

    pub fn values_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut Instruction> {
        self.entries.iter_mut().map(|(_, instruction)| instruction)
    }

    /// The instructions with program counters in `range`, in order.
    pub fn range(&self, range: impl RangeBounds<u32>) -> Iter<'_> {
        let before = |bound: u32| self.entries.partition_point(|(pc, _)| *pc < bound);
        let through = |bound: u32| self.entries.partition_point(|(pc, _)| *pc <= bound);
        let start = match range.start_bound() {
            Bound::Included(&bound) => before(bound),
            Bound::Excluded(&bound) => through(bound),
            Bound::Unbounded => 0,
        };
        let end = match range.end_bound() {
            Bound::Included(&bound) => through(bound),
            Bound::Excluded(&bound) => before(bound),
            Bound::Unbounded => self.entries.len(),
        };
        self.entries[start..end.max(start)].iter().map(pair)
    }

    /// Adds one instruction, which takes as long as adding them all: collect them instead.
    pub fn insert(&mut self, pc: u32, instruction: Instruction) {
        self.extend([(pc, instruction)]);
    }
}

pub(super) type Iter<'a> =
    iter::Map<slice::Iter<'a, Entry>, fn(&'a Entry) -> (&'a u32, &'a Instruction)>;

impl<'a> IntoIterator for &'a Instructions {
    type Item = (&'a u32, &'a Instruction);
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// The last of several instructions at one program counter replaces the others.
impl Extend<Entry> for Instructions {
    fn extend<T: IntoIterator<Item = Entry>>(&mut self, added: T) {
        self.entries.extend(added);
        self.entries.sort_by_key(|(pc, _)| *pc);
        self.entries.dedup_by(|later, earlier| {
            let same = later.0 == earlier.0;
            if same {
                std::mem::swap(later, earlier);
            }
            same
        });
        self.places = Places::of(&self.entries);
    }
}

impl FromIterator<Entry> for Instructions {
    fn from_iter<T: IntoIterator<Item = Entry>>(entries: T) -> Self {
        let mut instructions = Self::default();
        instructions.extend(entries);
        instructions
    }
}

impl<const N: usize> From<[Entry; N]> for Instructions {
    fn from(entries: [Entry; N]) -> Self {
        entries.into_iter().collect()
    }
}

/// # Panics
///
/// Panics if there is no instruction at the program counter.
impl Index<&u32> for Instructions {
    type Output = Instruction;

    fn index(&self, pc: &u32) -> &Instruction {
        self.get(pc)
            .expect("an instruction is at the program counter")
    }
}

impl Debug for Instructions {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn instruction(pc: u32, opcode: u8) -> Entry {
        let instruction = Instruction {
            pc,
            key: 0,
            opcode,
            paths: Vec::new(),
        };
        (pc, instruction)
    }

    #[test]
    fn keeps_instructions_in_order_whatever_order_they_come_in() {
        let mut instructions = Instructions::from([
            instruction(7, 1),
            instruction(2, 2),
            instruction(9, 3),
            instruction(2, 4),
        ]);
        instructions.insert(4, instruction(4, 5).1);
        let pcs = |range: Iter<'_>| range.map(|(&pc, _)| pc).collect::<Vec<_>>();
        assert_eq!(pcs(instructions.iter()), [2, 4, 7, 9]);
        assert_eq!(instructions[&2].opcode, 4, "the later one replaces it");
        assert_eq!(instructions[&4].opcode, 5);
        for absent in [0, 3, 8, 10, u32::MAX] {
            assert!(instructions.get(&absent).is_none(), "{absent}");
        }
        assert_eq!(pcs(instructions.range(..7)), [2, 4]);
        assert_eq!(pcs(instructions.range(3..=7)), [4, 7]);
        assert_eq!(pcs(instructions.range(5..6)), [0_u32; 0]);
        assert_eq!(pcs(instructions.range(8..)), [9]);
        assert_eq!(instructions.place(7), Some(2));
        assert!(Instructions::default().get(&0).is_none());
    }
}
