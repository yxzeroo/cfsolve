//! Reports how much of a deobfuscated script's VM the extractor and interpreter understand:
//! the entry point, the handlers, the setup that could not be evaluated, and the handlers a
//! program reaches that fail.
//!
//! `vm_status <deobfuscated.js> <program.txt>`

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::{Duration, Instant};
use std::{env, fs};

use anyhow::{Context, Result};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use cfsolve::script::Source;
use cfsolve::vm::{Exit, Position, Term};

fn main() -> Result<()> {
    // Deeply nested scripts need more stack than the main thread has.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(report)?
        .join()
        .expect("the report does not panic")
}

fn report() -> Result<()> {
    let mut arguments = env::args().skip(1);
    let script = arguments
        .next()
        .context("usage: vm_status <deobfuscated.js> <program.txt>")?;
    let program = arguments.next().context("supply a program")?;
    let text = fs::read_to_string(&script)?;
    let source = Source::try_new(&text)?;
    let machine = source.machine()?;
    let program = STANDARD.decode(fs::read_to_string(program)?.trim())?;
    println!("{}", machine.describe(&program));
    // Step through the program within a time budget, so a slow or endless handler shows itself.
    let budget = Duration::from_secs(
        env::var("SECONDS_LIMIT").map_or(8, |seconds| seconds.parse().expect("seconds")),
    );
    let started = Instant::now();
    let decode = machine.instructions(&program);
    println!("loaded in {:?}", started.elapsed());
    let mut queue = VecDeque::from([machine.entry()]);
    let mut seen = BTreeSet::new();
    let mut stops = BTreeMap::<String, (usize, u32)>::new();
    let mut times = BTreeMap::<u8, (Duration, usize)>::new();
    let mut decoded = 0;
    let show: usize = env::var("SHOW").map_or(0, |count| count.parse().expect("a count"));
    while let Some(at) = queue.pop_front() {
        if started.elapsed() > budget {
            println!("out of time with {} positions queued", queue.len());
            break;
        }
        if !seen.insert(at.pc) {
            continue;
        }
        let begun = Instant::now();
        let mut stop = |what: String| {
            let entry = stops.entry(what).or_insert((0, at.pc));
            entry.0 += 1;
        };
        match decode(at.pc, at.key) {
            Err(failure) => {
                let what = failure.to_string();
                let what = what.replacen(&format!("pc {}", at.pc), "pc", 1);
                stop(format!("FAIL {what}"));
            }
            Ok(instruction) => {
                let time = times.entry(instruction.opcode).or_default();
                time.0 += begun.elapsed();
                time.1 += 1;
                if decoded < show {
                    print!("{instruction}");
                }
                decoded += 1;
                for path in &instruction.paths {
                    if let Exit::Unfollowed { reason, .. } = &path.exit {
                        stop(format!(
                            "opcode {} unfollowed: {reason}",
                            instruction.opcode
                        ));
                    }
                    queue.extend(path.exit.continues_at());
                    for effect in &path.effects {
                        effect.visit_terms(&mut |term| {
                            if let Term::Closure { pc, key, .. } = term {
                                queue.push_back(Position::new(*pc, *key));
                            }
                        });
                    }
                }
            }
        }
    }
    println!("{decoded} instructions in {:?}", started.elapsed());
    let mut slow: Vec<_> = times.into_iter().collect();
    slow.sort_by_key(|(_, (time, _))| std::cmp::Reverse(*time));
    for (opcode, (time, count)) in slow.into_iter().take(6) {
        println!("  opcode {opcode}: {count} in {time:?}");
    }
    for (stop, (count, pc)) in stops {
        let stop: String = stop.chars().take(300).collect();
        println!("{count} x (first at {pc}) {stop}");
    }
    Ok(())
}
