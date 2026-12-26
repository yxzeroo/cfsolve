//! Compares the stack probe's recorded stacks, and those of checkbox clicks, with the ones rebuilt
//! from the same scripts. For a click, also prints what the checkbox program was read as.
//! Usage: stack_check <capture.json>...
//!
//! Each capture is a session's `capture.json` from the capture proxy, read by a Chromium browser.

use std::path::Path;
use std::{env, thread};

use anyhow::{Context, Result};
use cfsolve::capture::CapturedSession;
use cfsolve::js::JsValue;
use cfsolve::stage2::analysis;
use cfsolve::stage2::call_stack::{self, Geometry, Resumption};
use cfsolve::stage2::interaction;
use cfsolve::stage2::registry::Operation;

fn main() -> Result<()> {
    let runs: Vec<_> = env::args()
        .skip(1)
        .map(|path| {
            thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || (check(Path::new(&path)), path))
        })
        .collect::<Result<_, _>>()?;
    for run in runs {
        let (result, path) = run.join().expect("checking does not panic");
        match result {
            Ok(report) => println!("{path}\n{report}"),
            Err(error) => println!("{path}\n  {error:#}"),
        }
    }
    Ok(())
}

fn check(path: &Path) -> Result<String> {
    let capture = CapturedSession::read(path)?;
    let source = capture.source_beside(path)?;
    let analysis = analysis::analyze(&source, &capture.program()?)?;
    let javascript = capture.javascript()?;
    let (_, original_calls) = call_stack::deobfuscate_with_calls(javascript.clone())?;
    let (probe, fields) = analysis
        .plan()
        .probes()
        .iter()
        .find_map(|probe| match &probe.operation {
            Some(Operation::Stack { fields }) => Some((probe, fields)),
            _ => None,
        })
        .context("the program has no stack probe")?;
    let recorded = capture
        .probe_payload()?
        .get(&probe.index.to_string())
        .and_then(|record| record.get(fields.result.as_str()))
        .and_then(JsValue::as_str)
        .context("the capture has no stack")?;
    let calls = fields
        .calls
        .context("the probe's calls are not recovered")?;
    let geometry =
        call_stack::recover_probe(&javascript, &original_calls, calls, Resumption::Timer)?;
    let mut report = compare(&capture, &javascript, &geometry, recorded)?;
    if let [_, checkbox, _, ..] = &capture.programs()?[..] {
        let plan = interaction::recover(&source.disassemble(checkbox)?)?;
        report += &format!("{}\n", serde_json::to_string_pretty(&plan)?);
        let click = &plan.diagnostics;
        let recorded = capture
            .last_payload()
            .into_iter()
            .flat_map(|payload| payload.values())
            .filter_map(|record| record.get(click.stack.as_str())?.as_str())
            .find(|text| text.starts_with("Error"))
            .context("the capture has no click stack")?;
        let geometry =
            call_stack::recover(&javascript, &original_calls, click.construct, click.guarded)?;
        report += "  the click:\n";
        report += &compare(&capture, &javascript, &geometry, recorded)?;
    }
    Ok(report)
}

/// Compares the frames of `geometry` with those in the `recorded` stack.
fn compare(
    capture: &CapturedSession,
    javascript: &str,
    geometry: &Geometry,
    recorded: &str,
) -> Result<String> {
    // Positions count from the script's start in the document.
    let html = capture.iframe_html().replace("\r\n", "\n");
    let start = html
        .find(javascript)
        .context("the document does not hold the script")?;
    let line_start = html[..start].rfind('\n').map_or(0, |at| at + 1);
    let column = html[line_start..start].encode_utf16().count() as u32;
    let mut report = String::new();
    let mut same = 0;
    let frames: Vec<(String, u32)> = geometry
        .frames
        .iter()
        .map(|frame| {
            let offset = if frame.line == 0 { column } else { 0 };
            (frame.function.clone(), frame.column + offset + 1)
        })
        .collect();
    let recorded: Vec<(String, u32)> = recorded.lines().skip(1).map(parse).collect();
    for index in 0..frames.len().max(recorded.len()) {
        let (ours, theirs) = (frames.get(index), recorded.get(index));
        if ours == theirs {
            same += 1;
        } else {
            report += &format!("  frame {index}: {ours:?}\n     recorded {theirs:?}\n");
        }
    }
    Ok(format!(
        "  {same} of {} frames match\n{report}",
        recorded.len()
    ))
}

/// Reads `    at <name> (<url>:<line>:<column>)` or `    at <url>:<line>:<column>`.
fn parse(line: &str) -> (String, u32) {
    let line = line.trim().trim_start_matches("at ");
    let (name, place) = match line.split_once(" (") {
        Some((name, place)) => (name, place.trim_end_matches(')')),
        None => ("", line),
    };
    let column = place.rsplit(':').next().and_then(|text| text.parse().ok());
    (name.to_owned(), column.unwrap_or_default())
}
