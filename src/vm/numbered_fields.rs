//! Names the numbered fields newer programs keep probe results in.
//!
//! Older programs stored each result under a randomized name. Newer ones store it under a number:
//! `record[fields[2]] = result`, where `fields` is a permutation the program parses from JSON
//! once and keeps in a cell. The position in it, unlike the number, means the same in every
//! session. This pass turns `fields[2]` into a load of [`field_name`]`(2)`, a name of the same
//! form as randomized ones, so listing readers see results stored under names.

use std::collections::{BTreeMap, BTreeSet};

use oxc::syntax::operator::UnaryOperator;

use super::dataflow;
use super::output::{Constant, Effect, Exit, Listing, Path, Term};
use super::{HashMap, convert};
use crate::js;
use crate::listing;

/// The name standing for the result field at `position`.
#[must_use]
pub(crate) fn field_name(position: usize) -> String {
    format!("_{position:024x}")
}

/// Whether `name` stands for a numbered result field.
#[must_use]
pub(crate) fn is_field_name(name: &str) -> bool {
    name.strip_prefix("_000000000000000000")
        .is_some_and(|rest| rest.len() == 6 && rest.bytes().all(|byte| byte.is_ascii_hexdigit()))
}

type Registers = dataflow::Registers<Known>;

#[derive(Clone, Debug, PartialEq)]
enum Known {
    /// The permutation itself.
    Fields,
    /// The number at this position of the permutation.
    Position(usize),
    Number(f64),
    /// A function with this many parameters. Given the permutation, it returns the number at the
    /// position, if known.
    Function {
        arity: u8,
        position: Option<usize>,
    },
}

pub(super) fn fold_with_entries(listing: &mut Listing, exceptions: &BTreeSet<u32>) {
    let Some((cell, count)) = fields_cell(listing) else {
        return;
    };
    let mut fold = Fold {
        cell,
        count,
        lengths: length_registers(listing),
        helpers: HashMap::default(),
    };
    fold.helpers = fold.helpers(listing);
    let fold = &fold;
    dataflow::rewrite(
        listing,
        exceptions,
        |effect| {
            matches!(
                effect,
                Effect::Let(_, Term::Get(..) | Term::Call { .. }) | Effect::Set(_, Term::Get(..))
            )
        },
        |path, registers| fold.step(path, registers),
        |path, registers| {
            let mut temporaries = HashMap::default();
            for effect in &mut path.effects {
                let (Effect::Let(_, term) | Effect::Set(_, term)) = effect else {
                    continue;
                };
                let value = fold.known(term, &registers, &temporaries);
                if let Some(Known::Position(position)) = value
                    && matches!(term, Term::Get(..) | Term::Call { .. })
                {
                    *term = Term::Const(Constant::String(field_name(position)));
                }
                if let (Effect::Let(temporary, _), Some(value)) = (effect, value) {
                    temporaries.insert(*temporary, value);
                }
            }
        },
    );
}

/// The program's permutation and what its reads look like.
struct Fold {
    cell: u32,
    count: usize,
    /// Registers holding `"length"`.
    lengths: BTreeSet<u8>,
    /// Functions that return the number at a position of the permutation they are given, by
    /// entry.
    helpers: HashMap<u32, usize>,
}

/// The most instructions a helper has.
const HELPER_LENGTH: usize = 32;

impl Fold {
    fn known(
        &self,
        term: &Term,
        registers: &Registers,
        temporaries: &HashMap<usize, Known>,
    ) -> Option<Known> {
        let known = |term| self.known(term, registers, temporaries);
        let number = |term| match known(term)? {
            Known::Number(number) => Some(number),
            _ => None,
        };
        Some(match term {
            Term::Cell(read) if *read == self.cell => Known::Fields,
            Term::Const(Constant::Number(number)) => Known::Number(*number),
            Term::Reg(register) => registers.get(*register)?.clone(),
            Term::Temp(temporary) => temporaries.get(temporary)?.clone(),
            // Programs hide some positions behind constant arithmetic, one operand of which can be
            // a function's `length`.
            Term::Unary(UnaryOperator::BitwiseNot, value) => {
                Known::Number(js::bit_not(number(value)?))
            }
            Term::Unary(UnaryOperator::UnaryNegation, value) => Known::Number(-number(value)?),
            Term::Binary(operator, left, right) => {
                Known::Number(js::arithmetic(*operator, number(left)?, number(right)?)?)
            }
            Term::Closure { pc, arity, .. } => Known::Function {
                arity: *arity,
                position: self.helpers.get(pc).copied(),
            },
            Term::Get(object, key) => match known(object)? {
                Known::Fields => {
                    let position = convert::index(number(key)?)?;
                    (position < self.count).then_some(Known::Position(position))?
                }
                Known::Function { arity, .. } if self.is_length(key) => Known::Number(arity.into()),
                _ => return None,
            },
            Term::Call {
                callee, arguments, ..
            } => match (known(callee)?, &arguments[..]) {
                (
                    Known::Function {
                        position: Some(position),
                        ..
                    },
                    [fields],
                ) if known(fields)? == Known::Fields => Known::Position(position),
                _ => return None,
            },
            _ => return None,
        })
    }

    fn is_length(&self, key: &Term) -> bool {
        match key {
            Term::Reg(register) => self.lengths.contains(register),
            key => key.string() == Some("length"),
        }
    }

    /// Registers keep the values they had when the instruction started until its effects end.
    fn step(&self, path: &Path, registers: &mut Registers) {
        let mut temporaries = HashMap::default();
        let mut writes = Vec::new();
        for effect in &path.effects {
            match effect {
                Effect::Let(temporary, term) => {
                    if let Some(value) = self.known(term, registers, &temporaries) {
                        temporaries.insert(*temporary, value);
                    }
                }
                Effect::Set(register, term) => {
                    writes.push((*register, self.known(term, registers, &temporaries)));
                }
                _ => {}
            }
        }
        for (register, value) in writes {
            registers.assign(register, value);
        }
    }

    /// Finds the functions of one parameter that return a number of the permutation given to
    /// them, as `(fields) => fields[2]`.
    fn helpers(&self, listing: &Listing) -> HashMap<u32, usize> {
        let mut functions = BTreeMap::new();
        for effect in listing
            .instructions
            .values()
            .flat_map(|each| each.effects())
        {
            effect.visit_terms(&mut |term| {
                if let Term::Closure { pc, parameters, .. } = term
                    && let [parameter] = parameters[..]
                {
                    functions.insert(*pc, parameter);
                }
            });
        }
        let helper = |(entry, parameter): (u32, u8)| {
            Some((entry, self.returned(listing, entry, parameter)?))
        };
        functions.into_iter().filter_map(helper).collect()
    }

    /// The position whose number the function at `entry` returns, given the permutation in the
    /// register `parameter`.
    fn returned(&self, listing: &Listing, entry: u32, parameter: u8) -> Option<usize> {
        let mut registers = Registers::new();
        registers.assign(parameter, Some(Known::Fields));
        let mut pc = entry;
        for _ in 0..HELPER_LENGTH {
            let mut paths = listing.instructions.get(&pc)?.paths.iter();
            let path = paths.find(|path| !matches!(path.exit, Exit::Throw))?;
            if paths.any(|path| !matches!(path.exit, Exit::Throw)) {
                return None;
            }
            self.step(path, &mut registers);
            match &path.exit {
                Exit::Next { pc: next, .. } => pc = *next,
                // The last assignment sets the register holding the result.
                Exit::Return => {
                    return path.effects.iter().rev().find_map(|effect| match effect {
                        Effect::Set(register, _) => match registers.get(*register)? {
                            Known::Position(position) => Some(*position),
                            _ => None,
                        },
                        _ => None,
                    });
                }
                _ => return None,
            }
        }
        None
    }
}

/// The registers the program's entry function sets to `"length"`, which others read it from.
fn length_registers(listing: &Listing) -> BTreeSet<u8> {
    let mut registers = BTreeSet::new();
    let mut reached = BTreeSet::new();
    let mut next = listing.functions.first().map(|entry| entry.pc);
    while let Some(pc) = next
        && reached.insert(pc)
        && let Some(instruction) = listing.instructions.get(&pc)
    {
        registers.extend(instruction.effects().filter_map(|effect| match effect {
            Effect::Set(register, value) if value.string() == Some("length") => Some(*register),
            _ => None,
        }));
        next = instruction.exits().next();
    }
    registers
}

/// Finds the cell the program stores the permutation in, and how many numbers it has: the one cell
/// set to a result of `JSON.parse`, and the longest permutation among the program's strings.
fn fields_cell(listing: &Listing) -> Option<(u32, usize)> {
    let mut permutations = BTreeSet::new();
    let mut parsed: Vec<u32> = Vec::new();
    // Registers holding what `JSON.parse` returned, in program order: the program stores it
    // right away.
    let mut results: BTreeSet<u8> = BTreeSet::new();
    let mut parsers: BTreeSet<u8> = BTreeSet::new();
    for instruction in listing.instructions.values() {
        for path in &instruction.paths {
            let mut temporaries = BTreeSet::new();
            for effect in &path.effects {
                match effect {
                    Effect::Let(temporary, term) if parses(term, &parsers) => {
                        temporaries.insert(*temporary);
                    }
                    Effect::Set(register, term) => {
                        if let Term::Const(Constant::String(text)) = term {
                            permutations.extend(permutation(text));
                        }
                        let result = match term {
                            Term::Temp(temporary) => temporaries.contains(temporary),
                            Term::Reg(source) => results.contains(source),
                            _ => false,
                        };
                        let parser = match term {
                            Term::Get(_, key) => key.string() == Some("parse"),
                            Term::Const(Constant::String(text)) => text == "parse",
                            Term::Reg(source) => parsers.contains(source),
                            _ => false,
                        };
                        for (set, holds) in [(&mut results, result), (&mut parsers, parser)] {
                            if holds {
                                set.insert(*register);
                            } else {
                                set.remove(register);
                            }
                        }
                    }
                    Effect::SetCell(cell, Term::Reg(register)) if results.contains(register) => {
                        parsed.push(*cell);
                    }
                    Effect::SetCell(cell, Term::Temp(temporary))
                        if temporaries.contains(temporary) =>
                    {
                        parsed.push(*cell);
                    }
                    _ => {}
                }
            }
        }
    }
    parsed.sort_unstable();
    parsed.dedup();
    match &parsed[..] {
        // Probes can hold shorter permutations, such as the order their rounds run in.
        [cell] => Some((*cell, *permutations.last()?)),
        _ => None,
    }
}

/// Whether `term` calls `JSON.parse`, directly or through a register.
fn parses(term: &Term, parsers: &BTreeSet<u8>) -> bool {
    let Term::Call { callee, .. } = term else {
        return false;
    };
    match &**callee {
        Term::Get(_, key) => match &**key {
            Term::Reg(register) => parsers.contains(register),
            key => key.string() == Some("parse"),
        },
        Term::Reg(register) => parsers.contains(register),
        _ => false,
    }
}

/// How many numbers the string descriptor `text` holds, if it is JSON for a permutation of them.
fn permutation(text: &str) -> Option<usize> {
    let text = listing::decode_string(text, "").ok()?;
    let numbers: Vec<usize> = serde_json::from_str(&text).ok()?;
    let mut sorted = numbers.clone();
    sorted.sort_unstable();
    (numbers.len() > 2 && sorted.iter().copied().eq(0..numbers.len())).then_some(numbers.len())
}

#[cfg(test)]
mod tests {
    use oxc::syntax::operator::BinaryOperator;

    use super::*;
    use crate::vm::{Instruction, Position};

    fn listing(effects: Vec<Vec<Effect>>) -> Listing {
        let mut listing = Listing {
            functions: vec![Position::new(0, 0)],
            ..Listing::default()
        };
        let last = effects.len() - 1;
        for (index, effects) in effects.into_iter().enumerate() {
            let pc = index as u32;
            let exit = if index == last {
                Exit::Return
            } else {
                Exit::Next { pc: pc + 1, key: 0 }
            };
            let path = Path {
                conditions: Vec::new(),
                effects,
                exit,
            };
            let instruction = Instruction {
                pc,
                key: 0,
                opcode: 0,
                paths: vec![path],
            };
            listing.instructions.insert(pc, instruction);
        }
        listing
    }

    #[test]
    fn names_reads_of_the_permutation() {
        let string = |text: &str| Term::Const(Constant::String(text.into()));
        let number = |number| Box::new(Term::Const(Constant::Number(number)));
        let reg = |register| Box::new(Term::Reg(register));
        let mut listing = listing(vec![
            vec![Effect::Set(1, string("\0\u{9}[2,0,3,1]\0\0"))],
            // The parsed string need not be the only permutation.
            vec![Effect::Set(8, string("\0\u{7}[1,0,2]\0\0"))],
            vec![Effect::Set(2, Term::Get(reg(9), Box::new(string("parse"))))],
            vec![
                Effect::Let(
                    0,
                    Term::Call {
                        callee: reg(2),
                        this: Some(reg(9)),
                        arguments: vec![Term::Reg(1)],
                    },
                ),
                Effect::Set(3, Term::Temp(0)),
            ],
            vec![Effect::SetCell(5, Term::Reg(3))],
            vec![Effect::Set(4, Term::Cell(5))],
            vec![Effect::Set(6, Term::Get(reg(4), number(1.0)))],
            vec![Effect::Set(
                10,
                Term::Get(
                    reg(4),
                    Box::new(Term::Binary(
                        BinaryOperator::BitwiseXOR,
                        number(1000.0),
                        number(1002.0),
                    )),
                ),
            )],
            vec![Effect::Set(4, Term::Reg(9))],
            vec![Effect::Set(7, Term::Get(reg(4), number(1.0)))],
        ]);
        fold_with_entries(&mut listing, &BTreeSet::new());
        let set = |pc: u32| listing.instructions[&pc].paths[0].effects[0].clone();
        assert_eq!(set(6), Effect::Set(6, string(&field_name(1))));
        assert_eq!(set(7), Effect::Set(10, string(&field_name(2))));
        assert!(matches!(set(9), Effect::Set(7, Term::Get(..))));
    }
}
