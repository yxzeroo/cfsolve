//! Restores the order a program's compiler emitted its code in, and its numbering of cells.
//!
//! Some builds shuffle a program: its functions, and the blocks of each function, which then
//! jump to each other. Listing readers rely on the original order, where code that runs earlier
//! has a lower program counter and nested functions precede the function creating them.
//! [`restore`] moves instructions back into that order and renumbers every reference to them.
//! It also numbers cells in the order a program creates them, as compilers do before shuffling
//! those numbers too. It leaves a listing that is already in order as it is, except for jumps
//! that only leave a block.

use std::iter;

use super::HashMap;
use super::disassemble::catch_frame;
use super::instructions::Places;
use super::output::{Constant, Effect, Exit, Listing, Position, Term};

/// Reorders `listing`, assigning its program counters to instructions in their restored order.
pub(super) fn restore(listing: &mut Listing) {
    let order = Order::of(listing);
    let cells = created_cells(listing);
    let pcs: Vec<u32> = listing.instructions.keys().copied().collect();
    if order == pcs && cells.iter().all(|(from, to)| from == to) {
        return;
    }
    let (instructions, places) = std::mem::take(&mut listing.instructions).into_parts();
    let mut moved = vec![0; pcs.len()];
    for (from, to) in order.into_iter().zip(pcs) {
        moved[places
            .get(from)
            .expect("the order is of these instructions")] = to;
    }
    let renumber = Renumber {
        cells,
        keys: instructions
            .iter()
            .map(|instruction| instruction.key)
            .collect(),
        places,
        moved,
    };
    let instructions = instructions.into_iter().map(|mut instruction| {
        instruction.pc = renumber.pc(instruction.pc);
        for path in &mut instruction.paths {
            for (condition, _) in &mut path.conditions {
                renumber.term(condition);
            }
            for effect in &mut path.effects {
                renumber.effect(effect);
            }
            if let Exit::Next { pc, .. } | Exit::Unfollowed { pc, .. } = &mut path.exit {
                *pc = renumber.pc(*pc);
            }
        }
        (instruction.pc, instruction)
    });
    listing.instructions = instructions.collect();
    for entry in &mut listing.functions {
        entry.pc = renumber.pc(entry.pc);
    }
    if let Some((_, nested)) = listing.functions.split_first_mut() {
        nested.sort_unstable();
    }
    for hidden in &mut listing.hidden {
        hidden.compare = renumber.pc(hidden.compare);
        hidden.target.pc = renumber.pc(hidden.target.pc);
    }
    listing.hidden.sort_by(|first, second| {
        (first.compare, &first.string).cmp(&(second.compare, &second.string))
    });
}

/// Numbers cells in the order they are created, following a function before those it creates.
fn created_cells(listing: &Listing) -> HashMap<u32, u32> {
    let mut order = Order::new(listing);
    let mut cells: HashMap<u32, u32> = HashMap::default();
    let mut functions: Vec<u32> = listing.functions.iter().map(|entry| entry.pc).collect();
    functions.reverse();
    while let Some(entry) = functions.pop() {
        let mut nested = Vec::new();
        for pc in order.function(entry) {
            for effect in listing.instructions[&pc].effects() {
                if let Effect::NewCell(cell) = effect {
                    let next = cells.len() as u32;
                    cells.entry(*cell).or_insert(next);
                }
                effect.visit_terms(&mut |term| {
                    if let Term::Closure { pc, .. } = term {
                        nested.push(*pc);
                    }
                });
            }
        }
        functions.extend(nested.into_iter().rev());
    }
    // Cells no reached instruction creates keep their relative order.
    let mut others: Vec<u32> = Vec::new();
    for instruction in listing.instructions.values() {
        for effect in instruction.effects() {
            if let Effect::SetCell(cell, _) = effect {
                others.push(*cell);
            }
            effect.visit_terms(&mut |term| {
                if let Term::Cell(cell) = term {
                    others.push(*cell);
                }
            });
        }
    }
    others.sort_unstable();
    for cell in others {
        let next = cells.len() as u32;
        cells.entry(cell).or_insert(next);
    }
    cells
}

/// Works out the order of a listing's instructions.
struct Order<'listing> {
    listing: &'listing Listing,
    hidden: HashMap<u32, Vec<u32>>,
    /// Whether each instruction has a place in the order yet, in the listing's order.
    placed: Vec<bool>,
    order: Vec<u32>,
}

impl<'listing> Order<'listing> {
    fn new(listing: &'listing Listing) -> Self {
        let mut hidden: HashMap<u32, Vec<u32>> = HashMap::default();
        for branch in &listing.hidden {
            hidden
                .entry(branch.compare)
                .or_default()
                .push(branch.target.pc);
        }
        Self {
            listing,
            hidden,
            placed: vec![false; listing.instructions.len()],
            order: Vec::with_capacity(listing.instructions.len()),
        }
    }

    fn of(listing: &'listing Listing) -> Vec<u32> {
        let mut order = Self::new(listing);
        let Some(entry) = listing.functions.first() else {
            return listing.instructions.keys().copied().collect();
        };
        let main = order.function(entry.pc);
        order.order.extend(&main);
        order.nested(&main);
        // Functions that no reached instruction creates, then instructions no function reaches.
        for function in &listing.functions {
            order.place(function.pc);
        }
        let unreached = listing.instructions.keys().zip(&order.placed);
        let unreached: Vec<u32> = unreached
            .filter_map(|(&pc, placed)| (!placed).then_some(pc))
            .collect();
        order.order.extend(unreached);
        order.order
    }

    /// Whether there is an instruction at `pc` that had no place in the order yet. It does now.
    fn take(&mut self, pc: u32) -> bool {
        let place = self.listing.instructions.place(pc);
        place.is_some_and(|place| !std::mem::replace(&mut self.placed[place], true))
    }

    /// Places the function at `entry` after the functions it creates, unless it is placed.
    fn place(&mut self, entry: u32) {
        let body = self.function(entry);
        if !body.is_empty() {
            self.nested(&body);
            self.order.extend(body);
        }
    }

    /// Places the functions `body` creates, in the order it creates them.
    fn nested(&mut self, body: &[u32]) {
        for pc in body {
            let mut created = Vec::new();
            for effect in self.listing.instructions[pc].effects() {
                effect.visit_terms(&mut |term| {
                    if let Term::Closure { pc, .. } = term {
                        created.push(*pc);
                    }
                });
            }
            for entry in created {
                self.place(entry);
            }
        }
    }

    /// The unplaced instructions of the function at `entry`, each before those it leads to unless
    /// they loop back, and a branch's first destination before its others.
    fn function(&mut self, entry: u32) -> Vec<u32> {
        if !self.take(entry) {
            return Vec::new();
        }
        // The reverse of the order a depth-first walk leaves instructions in, when it follows
        // the last destination first.
        let mut left = Vec::new();
        let mut walk = vec![(entry, self.destinations(entry))];
        while let Some((pc, destinations)) = walk.last_mut() {
            let Some(next) = destinations.pop() else {
                left.push(*pc);
                walk.pop();
                continue;
            };
            if self.take(next) {
                let destinations = self.destinations(next);
                walk.push((next, destinations));
            }
        }
        left.reverse();
        left
    }

    /// Where the instruction at `pc` leads within its function: the exits of its paths, then
    /// branches hidden behind a hash, then exception handlers it installs.
    fn destinations(&self, pc: u32) -> Vec<u32> {
        let instruction = &self.listing.instructions[&pc];
        let mut destinations: Vec<u32> = instruction.exits().collect();
        destinations.extend(self.hidden.get(&pc).into_iter().flatten());
        for effect in instruction.effects() {
            effect.visit_terms(&mut |term| {
                if let Term::Array(frame) = term {
                    destinations.extend(catch_frame(frame).map(|handler| handler.pc));
                }
            });
        }
        destinations
    }
}

/// Maps old program counters and cells to new ones. Lists are in the old order.
struct Renumber {
    places: Places,
    /// Each instruction's new program counter.
    moved: Vec<u32>,
    cells: HashMap<u32, u32>,
    /// Each instruction's dispatch key.
    keys: Vec<u8>,
}

impl Renumber {
    fn pc(&self, pc: u32) -> u32 {
        self.places.get(pc).map_or(pc, |place| self.moved[place])
    }

    fn cell(&self, cell: &mut u32) {
        if let Some(&number) = self.cells.get(cell) {
            *cell = number;
        }
    }

    fn effect(&self, effect: &mut Effect) {
        match effect {
            Effect::Let(_, term) | Effect::Set(_, term) | Effect::Throw(term) => self.term(term),
            Effect::SetCell(cell, term) => {
                self.cell(cell);
                self.term(term);
            }
            Effect::SetProperty { object, key, value } => {
                self.term(object);
                self.term(key);
                self.term(value);
            }
            Effect::NewCell(cell) => self.cell(cell),
        }
    }

    fn term(&self, term: &mut Term) {
        match term {
            Term::Closure { pc, .. } => *pc = self.pc(*pc),
            Term::Array(elements) => {
                // Four numbers can look like a handler's frame; its key tells them apart.
                if let Some(Position { pc, key }) = catch_frame(elements)
                    && self.places.get(pc).map(|place| self.keys[place]) == Some(key)
                {
                    elements[0] = Term::Const(Constant::Number(f64::from(self.pc(pc))));
                }
                for element in elements {
                    self.term(element);
                }
            }
            Term::Object(properties) => {
                for (_, value) in properties {
                    self.term(value);
                }
            }
            Term::Get(left, right)
            | Term::Binary(_, left, right)
            | Term::Logical(_, left, right) => {
                self.term(left);
                self.term(right);
            }
            Term::Call {
                callee,
                this,
                arguments,
            } => {
                let children = iter::once(&mut **callee)
                    .chain(this.as_deref_mut())
                    .chain(arguments);
                for child in children {
                    self.term(child);
                }
            }
            Term::New { callee, arguments } => {
                self.term(callee);
                for argument in arguments {
                    self.term(argument);
                }
            }
            Term::Unary(_, argument) => self.term(argument),
            Term::Cell(cell) => self.cell(cell),
            Term::Const(_)
            | Term::Reg(_)
            | Term::Temp(_)
            | Term::Cells
            | Term::Global(_)
            | Term::Field(_)
            | Term::Opaque(_) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::{Hidden, Instruction, Path};

    fn next(pc: u32) -> Exit {
        Exit::Next { pc, key: 0 }
    }

    fn instruction(pc: u32, text: &str, exits: Vec<Exit>) -> (u32, Instruction) {
        let effects = vec![Effect::Set(1, Term::Const(Constant::String(text.into())))];
        let paths = exits
            .into_iter()
            .map(|exit| Path {
                conditions: Vec::new(),
                effects: effects.clone(),
                exit,
            })
            .collect();
        let instruction = Instruction {
            pc,
            key: 0,
            opcode: 0,
            paths,
        };
        (pc, instruction)
    }

    fn texts(listing: &Listing) -> Vec<String> {
        listing
            .instructions
            .values()
            .map(|instruction| match &instruction.paths[0].effects[0] {
                Effect::Set(_, Term::Const(Constant::String(text))) => text.clone(),
                effect => effect.to_string(),
            })
            .collect()
    }

    #[test]
    fn numbers_cells_in_creation_order() {
        let mut listing = Listing::default();
        listing
            .instructions
            .extend([instruction(0, "", vec![Exit::Return])]);
        listing.functions = vec![Position::new(0, 0)];
        let instruction = listing.instructions.get_mut(&0).expect("it was added");
        instruction.paths[0].effects = vec![
            Effect::NewCell(9),
            Effect::NewCell(4),
            Effect::SetCell(4, Term::Cell(9)),
            Effect::Set(1, Term::Cell(0)),
        ];
        restore(&mut listing);
        let effects = &listing.instructions[&0].paths[0].effects;
        assert_eq!(
            effects[2..],
            [
                Effect::SetCell(1, Term::Cell(0)),
                Effect::Set(1, Term::Cell(2))
            ]
        );
    }

    #[test]
    fn reorders_blocks_and_puts_nested_functions_first() {
        // 0: branch to 30 or 20; both join at 10, which creates the function at 40 calling 5.
        let closure = |pc| Term::Closure {
            pc,
            key: 0,
            parameters: Vec::new(),
            arity: 0,
        };
        let mut listing = Listing::default();
        listing.instructions.extend([
            instruction(0, "start", vec![next(30), next(20)]),
            instruction(5, "inner", vec![Exit::Return]),
            instruction(10, "join", vec![next(12)]),
            instruction(12, "", vec![Exit::Return]),
            instruction(20, "else", vec![next(10)]),
            instruction(30, "then", vec![next(10)]),
            instruction(40, "", vec![Exit::Return]),
        ]);
        for (pc, target) in [(12, 40), (40, 5)] {
            let instruction = listing.instructions.get_mut(&pc).expect("it was added");
            instruction.paths[0].effects = vec![Effect::Set(2, closure(target))];
        }
        listing.functions = [0, 5, 40].map(|pc| Position::new(pc, 0)).to_vec();
        listing.hidden = vec![Hidden {
            compare: 20,
            string: "x".into(),
            target: Position::new(10, 0),
        }];
        restore(&mut listing);
        assert_eq!(
            texts(&listing),
            [
                "start",
                "then",
                "else",
                "join",
                "r2 = function@40:0()",
                "inner",
                "r2 = function@30:0()"
            ]
        );
        assert_eq!(
            listing.functions,
            [0, 30, 40].map(|pc| Position::new(pc, 0))
        );
        let first = &listing.instructions[&0];
        assert_eq!(first.exits().collect::<Vec<_>>(), [5, 10]);
        assert_eq!(listing.hidden[0].compare, 10);
        assert_eq!(listing.hidden[0].target.pc, 12);
        // The restored order is stable.
        let before = format!("{listing:?}");
        restore(&mut listing);
        assert_eq!(format!("{listing:?}"), before);
    }
}
