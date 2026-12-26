//! Prints a VM program's functions as compact pseudocode.
//!
//! `decompile <deobfuscated.js> <program.txt> [pc...]`
//!
//! Substitutes register values within straight-line code, shows each method call once instead of
//! as its receiver and type checks, and lists what registers hold where control flow joins.

use std::collections::{BTreeMap, BTreeSet};
use std::{env, fs};

use anyhow::{Context, Result};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use cfsolve::script::Source;
use cfsolve::vm::{Constant, Effect, Exit, Instruction, Listing, Path, Term};

fn main() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(run)?
        .join()
        .expect("decompiling does not panic")
}

fn run() -> Result<()> {
    let mut arguments = env::args().skip(1);
    let script = arguments.next().context("supply a deobfuscated script")?;
    let program = arguments.next().context("supply a program")?;
    let source = Source::try_new(&fs::read_to_string(&script)?)?;
    let machine = source.machine()?;
    let program = STANDARD.decode(fs::read_to_string(program)?.trim())?;
    let listing = machine.disassemble_from(&program, &[machine.entry()], &[])?;
    eprintln!(
        "{} instructions, {} functions, {} failures, {} hidden",
        listing.instructions.len(),
        listing.functions.len(),
        listing.failures.len(),
        listing.hidden.len()
    );
    for failure in &listing.failures {
        eprintln!("{failure}");
    }
    for hidden in &listing.hidden {
        eprintln!(
            "hidden at {} {:?} -> {}",
            hidden.compare, hidden.string, hidden.target
        );
    }
    if let Ok(range) = env::var("RAW") {
        let (from, to) = range.split_once('-').context("RAW is from-to")?;
        for (_, instruction) in listing
            .instructions
            .range(from.parse::<u32>()?..=to.parse::<u32>()?)
        {
            eprint!("{instruction}");
        }
    }
    let mut entries: Vec<u32> = arguments
        .map(|pc| pc.parse().context("a function's pc"))
        .collect::<Result<_>>()?;
    if entries.is_empty() {
        entries = listing
            .functions
            .iter()
            .map(|function| function.pc)
            .collect();
    }
    for entry in entries {
        function(&listing, entry);
    }
    Ok(())
}

/// The paths that do not just throw a type check's error, without the receiver-less variant of a
/// method call.
fn paths(instruction: &Instruction) -> Vec<&Path> {
    let mut paths: Vec<&Path> = instruction
        .paths
        .iter()
        .filter(|path| {
            !(path.exit == Exit::Throw
                && path.effects.iter().any(|effect| {
                    matches!(effect, Effect::Let(_, Term::New { callee, .. })
                        if callee.to_string() == "TypeError")
                }))
        })
        .collect();
    let exits: BTreeSet<_> = paths.iter().map(|path| path.exit.continues_at()).collect();
    let calls = paths
        .iter()
        .all(|path| path.effects.iter().any(|effect| effect.call().is_some()));
    if paths.len() > 1 && exits.len() == 1 && calls {
        paths = paths.split_off(paths.len() - 1);
    }
    paths
}

fn function(listing: &Listing, entry: u32) {
    // Blocks start at the entry, at branch targets, and where paths join.
    let mut reached = BTreeSet::new();
    let mut starts = BTreeSet::from([entry]);
    let mut incoming: BTreeMap<u32, usize> = BTreeMap::new();
    let mut pending = vec![entry];
    while let Some(pc) = pending.pop() {
        if !reached.insert(pc) {
            continue;
        }
        let Some(instruction) = listing.instructions.get(&pc) else {
            continue;
        };
        let mut targets = BTreeSet::new();
        for path in paths(instruction) {
            targets.extend(path.exit.continues_at().map(|next| next.pc));
            for effect in &path.effects {
                effect.visit_terms(&mut |term| {
                    if let Term::Array(frame) = term
                        && let Some(handler) = cfsolve::vm::catch_frame(frame)
                    {
                        starts.insert(handler.pc);
                        pending.push(handler.pc);
                    }
                });
            }
        }
        targets.extend(
            listing
                .hidden
                .iter()
                .filter(|hidden| hidden.compare == pc)
                .map(|hidden| hidden.target.pc),
        );
        if targets.len() > 1 {
            starts.extend(&targets);
        }
        for target in targets {
            *incoming.entry(target).or_default() += 1;
            pending.push(target);
        }
    }
    starts.extend(
        incoming
            .iter()
            .filter(|(_, count)| **count > 1)
            .map(|(pc, _)| *pc),
    );
    println!("\nfunction@{entry} ({} instructions)", reached.len());
    let mut order = vec![entry];
    let mut printed = BTreeSet::new();
    while let Some(start) = order.pop() {
        if !printed.insert(start) {
            continue;
        }
        println!("  L{start}:");
        let next = block(listing, start, &starts);
        order.extend(next.into_iter().rev());
        if order.is_empty() {
            order.extend(
                starts
                    .iter()
                    .find(|start| !printed.contains(start) && reached.contains(start)),
            );
        }
    }
}

/// Prints one block and returns where it leads.
fn block(listing: &Listing, start: u32, starts: &BTreeSet<u32>) -> Vec<u32> {
    let mut held: BTreeMap<u8, String> = BTreeMap::new();
    let mut set: BTreeSet<u8> = BTreeSet::new();
    let mut pc = start;
    loop {
        let Some(instruction) = listing.instructions.get(&pc) else {
            println!("    <no instruction at {pc}>");
            return vec![];
        };
        let paths = paths(instruction);
        let hidden: Vec<_> = listing
            .hidden
            .iter()
            .filter(|hidden| hidden.compare == pc)
            .collect();
        let flush = |held: &BTreeMap<u8, String>, set: &BTreeSet<u8>| {
            let values: Vec<String> = set
                .iter()
                .filter_map(|register| Some(format!("r{register}={}", held.get(register)?)))
                .collect();
            if !values.is_empty() {
                println!("    {{{}}}", values.join(", "));
            }
        };
        if let [path] = paths[..]
            && hidden.is_empty()
        {
            effects(path, pc, &mut held, &mut set);
            match path.exit.continues_at() {
                Some(next) if starts.contains(&next.pc) => {
                    flush(&held, &set);
                    println!("    -> L{}", next.pc);
                    return vec![next.pc];
                }
                Some(next) => pc = next.pc,
                None => {
                    flush(&held, &set);
                    println!(
                        "    {}",
                        if path.exit == Exit::Return {
                            "return r-last"
                        } else {
                            "throw"
                        }
                    );
                    return vec![];
                }
            }
            continue;
        }
        let mut next = Vec::new();
        for hit in &hidden {
            println!(
                "    if (hash matches {:?}) -> L{}",
                hit.string, hit.target.pc
            );
            next.push(hit.target.pc);
        }
        flush(&held, &set);
        for path in paths {
            let conditions: Vec<String> = path
                .conditions
                .iter()
                .map(|(condition, taken)| {
                    format!(
                        "{}{}",
                        if *taken { "" } else { "!" },
                        render(condition, pc, &held)
                    )
                })
                .collect();
            println!("    if ({})", conditions.join(" && "));
            let (mut held, mut set) = (held.clone(), BTreeSet::new());
            effects(path, pc, &mut held, &mut set);
            for register in &set {
                if let Some(value) = held.get(register) {
                    println!("      r{register}={value}");
                }
            }
            match path.exit.continues_at() {
                Some(target) => {
                    println!("      -> L{}", target.pc);
                    next.push(target.pc);
                }
                None => println!("      {:?}", path.exit),
            }
        }
        return next;
    }
}

fn effects(path: &Path, pc: u32, held: &mut BTreeMap<u8, String>, set: &mut BTreeSet<u8>) {
    for effect in &path.effects {
        match effect {
            Effect::Let(temp, term) => println!("    t{pc}_{temp} = {}", render(term, pc, held)),
            Effect::Set(register, term) => {
                let text = render(term, pc, held);
                // Values naming the register's old value no longer hold.
                let name = format!("r{register}");
                let stale: Vec<u8> = held
                    .iter()
                    .filter(|(_, value)| mentions(value, &name))
                    .map(|(register, _)| *register)
                    .collect();
                for other in stale {
                    let value = held.remove(&other).expect("the register is held");
                    if other != *register {
                        println!("    r{other} = {value}");
                    }
                }
                held.remove(register);
                if mentions(&text, &name) || text.len() > 140 {
                    println!("    r{register} = {text}");
                    set.remove(register);
                } else {
                    held.insert(*register, text);
                    set.insert(*register);
                }
            }
            Effect::SetProperty { object, key, value } => {
                let key = match &**key {
                    Term::Const(Constant::String(name)) => format!(".{name}"),
                    key => format!("[{}]", render(key, pc, held)),
                };
                println!(
                    "    {}{key} = {}",
                    render(object, pc, held),
                    render(value, pc, held)
                );
            }
            Effect::SetCell(cell, value) => println!("    c{cell} = {}", render(value, pc, held)),
            Effect::NewCell(cell) => println!("    new c{cell}"),
            Effect::Throw(value) => println!("    throw {}", render(value, pc, held)),
        }
    }
}

fn mentions(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| {
        let word = |character: char| character.is_ascii_alphanumeric() || character == '_';
        !text[..at].chars().next_back().is_some_and(word)
            && !text[at + name.len()..].chars().next().is_some_and(word)
    })
}

/// A term's text with registers replaced by what they hold and temporaries named by position.
fn render(term: &Term, pc: u32, held: &BTreeMap<u8, String>) -> String {
    let text = |term: &Term| render(term, pc, held);
    let list = |terms: &[Term]| terms.iter().map(text).collect::<Vec<_>>().join(", ");
    match term {
        Term::Reg(register) => held
            .get(register)
            .cloned()
            .unwrap_or_else(|| format!("r{register}")),
        Term::Temp(temp) => format!("t{pc}_{temp}"),
        Term::Get(object, key) => match &**key {
            Term::Const(Constant::String(name)) => format!("{}.{name}", text(object)),
            key => format!("{}[{}]", text(object), text(key)),
        },
        Term::Call {
            callee,
            this,
            arguments,
        } => match this {
            Some(this) => format!("{}.call({}; {})", text(callee), text(this), list(arguments)),
            None => format!("{}({})", text(callee), list(arguments)),
        },
        Term::New { callee, arguments } => format!("new {}({})", text(callee), list(arguments)),
        Term::Unary(operator, value) => format!("{} {}", operator.as_str(), text(value)),
        Term::Binary(operator, left, right) => {
            format!("({} {} {})", text(left), operator.as_str(), text(right))
        }
        Term::Logical(operator, left, right) => {
            format!("({} {} {})", text(left), operator.as_str(), text(right))
        }
        Term::Array(elements) => format!("[{}]", list(elements)),
        Term::Closure {
            pc,
            parameters,
            arity,
            ..
        } => {
            format!("function@{pc}/{arity} saving {}", parameters.len())
        }
        term => term.to_string(),
    }
}
