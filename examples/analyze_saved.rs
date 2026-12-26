//! Analyzes a saved response program without the network.
//!
//! `analyze_saved <deobfuscated.js> <response.decoded.txt>` prints the probes the first response
//! collects. With `--widget`, reads an orchestrator's program that renders a widget instead.

use std::{env, fs};

use anyhow::{Context, Result};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use cfsolve::js::{JsObject, JsValue};
use cfsolve::script::Source;
use cfsolve::stage2::analysis;
use cfsolve::stage2::replay::Answers;

fn main() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(run)?
        .join()
        .expect("analyzing does not panic")
}

fn run() -> Result<()> {
    let mut arguments: Vec<String> = env::args().skip(1).collect();
    let widget = arguments.iter().any(|argument| argument == "--widget");
    arguments.retain(|argument| argument != "--widget");
    let [script, program] = &arguments[..] else {
        anyhow::bail!("usage: analyze_saved <deobfuscated.js> <program.txt> [--widget]");
    };
    let source = Source::try_new(&fs::read_to_string(script)?)?;
    let program = STANDARD.decode(fs::read_to_string(program)?.trim())?;
    if widget {
        println!("{}", analysis::describe_widget_program(&source, &program)?);
        return Ok(());
    }
    let analysis = analysis::analyze(&source, &program).context("analyzing the program")?;
    let mut known = 0;
    for (probe, evidence) in analysis.probes() {
        known += usize::from(probe.operation.is_some());
        let candidate = analysis.plan().vocabulary().candidate(probe.index - 1);
        if env::var_os("STRINGS").is_some() {
            println!("STRINGS {}", serde_json::to_string(&probe.features)?);
        }
        if let Ok(names) = env::var("NAMES") {
            for name in names.split(',') {
                let mapped = analysis
                    .plan()
                    .vocabulary()
                    .to_session(probe.index - 1, name);
                if mapped != name {
                    println!("  {} -> {}", &name[..9], mapped);
                }
            }
        }
        println!(
            "[{}] probe {} states {:?} reference {:?} strings {} writes {}: {}",
            candidate.map_or("-".to_owned(), |found| {
                format!("{} {:.2}", found.reference, found.similarity)
            }),
            probe.index,
            evidence.states,
            evidence.reference,
            probe.features.len(),
            probe.writes.fields.len(),
            probe
                .operation
                .as_ref()
                .map_or("UNKNOWN".to_owned(), |operation| operation
                    .kind()
                    .to_string()),
        );
    }
    println!(
        "{} probes, {known} recognized",
        analysis.plan().probes().len()
    );
    if let Ok(answers) = env::var("ANSWERS") {
        let answers: Answers = serde_json::from_str(&fs::read_to_string(answers)?)?;
        check(&analysis, &answers)?;
    }
    if env::var_os("ARTIFACT").is_some() {
        println!("{}", serde_json::to_string_pretty(&analysis.artifact())?);
    }
    Ok(())
}

/// Compares the fields each stored answer fills with those the probe's layout sends.
fn check(analysis: &analysis::Analysis, answers: &Answers) -> Result<()> {
    let plan = analysis.plan();
    let results = plan
        .results
        .as_ref()
        .context("the program lays out no results")?;
    for probe in plan.probes() {
        let at = probe.position();
        let sent: Vec<String> = results
            .positions(at)
            .context("a probe has no layout")?
            .into_iter()
            .map(|position| format!("_{position:024x}"))
            .collect();
        let short = |name: &str| match name.strip_prefix("_00000") {
            Some(hex) => format!("N{}", u32::from_str_radix(hex, 16).unwrap_or(999)),
            None => name.to_owned(),
        };
        let partner = plan.vocabulary().partner(at);
        let stored = partner.and_then(|partner| answers.probes.get(&partner));
        let Some(stored) = stored else {
            println!(
                "probe {} ref {partner:?} sends {}: no stored answer",
                probe.index,
                sent.len()
            );
            continue;
        };
        let mut lines = Vec::new();
        let mut filled = Vec::new();
        for (name, value) in &stored.fields {
            let mut one = JsObject::new();
            one.insert(name.clone(), value.clone());
            plan.vocabulary().rewrite_to_session(at, &mut one);
            let (session, value) = one.into_iter().next().context("a renamed field")?;
            let text = value.stringify().unwrap_or_default();
            let position = sent.iter().position(|field| *field == session);
            let named = position.map(|position| results.named_keys(at, position));
            // Names the value has that its layout does not write would be lost.
            let unknown: Vec<String> = keys(&value)
                .into_iter()
                .filter(|key| {
                    named
                        .as_ref()
                        .is_some_and(|named| !named.is_empty() && !named.contains(key))
                })
                .take(6)
                .collect();
            if position.is_none() || !unknown.is_empty() {
                lines.push(format!(
                    "    {} -> {} = {} unknown keys {unknown:?}",
                    &name[..9.min(name.len())],
                    short(&session),
                    text.chars().take(90).collect::<String>()
                ));
            }
            filled.push(session);
        }
        let missing: Vec<String> = sent
            .iter()
            .filter(|field| !filled.contains(field))
            .map(|field| short(field))
            .collect();
        let state = if lines.is_empty() && missing.is_empty() {
            "OK"
        } else {
            "DIFFERS"
        };
        println!(
            "probe {} ref {partner:?} sends {} stored {}: {state} missing {missing:?}",
            probe.index,
            sent.len(),
            stored.fields.len()
        );
        lines.iter().for_each(|line| println!("{line}"));
    }
    Ok(())
}

/// The property names in a value, at any depth.
fn keys(value: &JsValue) -> Vec<String> {
    match value {
        JsValue::Array(items) => items.iter().flat_map(keys).collect(),
        JsValue::Object(object) => object
            .iter()
            .flat_map(|(key, value)| std::iter::once(key.clone()).chain(keys(value)))
            .collect(),
        _ => Vec::new(),
    }
}
