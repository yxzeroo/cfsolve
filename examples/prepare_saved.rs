//! Extracts what the first payload needs from a saved deobfuscated script, without the network.
//!
//! `prepare_saved <deobfuscated.js> <url the script ran on>`

use std::{env, fs};

use anyhow::{Context, Result};
use cfsolve::challenge::program::PreparedSession;
use cfsolve::script::Source;
use url::Url;

fn main() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(run)?
        .join()
        .expect("preparing does not panic")
}

fn run() -> Result<()> {
    let mut arguments = env::args().skip(1);
    let script = arguments.next().context("supply a deobfuscated script")?;
    let url = Url::parse(&arguments.next().context("supply the script's URL")?)?;
    let source = Source::try_new(&fs::read_to_string(script)?)?;
    let prepared = PreparedSession::try_new(&source, &url)?;
    let program = prepared.program();
    println!("post to {}", program.request.url);
    println!("{} options", program.request.options.len());
    println!("{} payload fields", program.payload_fields.len());
    println!("installed {:?}", program.installed.window);
    println!("built {:?}", program.installed.built.keys());
    println!("{:#?}", program.serializer);
    let state = prepared.state()?;
    println!("state {state:#?}");
    match prepared.mapping() {
        Ok(_) => println!("extraParams mapping recovered"),
        Err(error) => println!("no extraParams mapping: {error:#}"),
    }
    Ok(())
}
