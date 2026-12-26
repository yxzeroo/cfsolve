//! Store a real browser's probe answers for a device profile.
//! Usage: build_profile <capture.json> [cssom.json] [--also <capture.json>...] > answers.json
//!
//! The capture is a session's `capture.json` from the capture proxy, or what
//! `scripts/cdp_capture.mjs` writes: the iframe's HTML, its POSTs with their
//! responses, and the plaintext payloads. Each probe's record from the second
//! payload is stored under the reference build's names; see
//! `cfsolve::stage2::replay`. An adjacent `iframe.deobfuscated.js` (from
//! `capture_session`) is used instead of deobfuscating the capture's script.
//!
//! `cssom.json` lists the iframe's stylesheets as the browser serializes them, each as
//! `{"source": <the style element's text>, "rules": [<each rule's cssText>]}`. Captures after
//! `--also` are other sessions of the same device, whose durations and memory use are stored too.

use std::path::Path;
use std::{env, fs};

use anyhow::{Context, Result};
use cfsolve::capture::CapturedSession;
use cfsolve::stage2::replay::Answers;

fn main() -> Result<()> {
    let mut arguments: Vec<String> = env::args().skip(1).collect();
    let also = arguments.iter().position(|argument| argument == "--also");
    let also = also.map_or_else(Vec::new, |at| arguments.split_off(at).split_off(1));
    let mut arguments = arguments.into_iter();
    let path = arguments.next().context("supply a capture JSON file")?;
    let capture = CapturedSession::read(Path::new(&path))?;
    let source = capture.source_beside(Path::new(&path))?;
    let program = capture.program()?;
    let mut answers = Answers::capture(&source, &program, capture.probe_payload()?)?;
    if let Some(path) = arguments.next() {
        answers.measure_stylesheets(
            &source,
            &program,
            capture.iframe_html(),
            serde_json::from_str(&fs::read_to_string(path)?)?,
        )?;
    }
    for path in also {
        let capture = CapturedSession::read(Path::new(&path))?;
        let source = capture.source_beside(Path::new(&path))?;
        let other = Answers::capture(&source, &capture.program()?, capture.probe_payload()?)
            .with_context(|| format!("reading {path}"))?;
        answers.sample(&other);
    }
    println!("{}", serde_json::to_string_pretty(&answers)?);
    Ok(())
}
