//! Runs a [`cfsolve::Browser`] session from a page or iframe URL. Builds the first payload and,
//! with `--solve`, answers the probe and checkbox programs.

mod cli;
mod io;

use std::sync::Arc;
use std::{env, fs};

use anyhow::{Context, Result};
use cfsolve::{Browser, Options, Outcome};
use mimalloc::MiMalloc;
use tokio::runtime::Builder;

use crate::cli::Entry;
use crate::io::Artifacts;

#[global_allocator]
static ALLOCATOR: MiMalloc = MiMalloc;

/// Asks Windows not to run this process on a hybrid processor's slow cores. It would, since the
/// process has no window and often waits for the network.
#[cfg(windows)]
fn prefer_fast_cores() {
    use windows_sys::Win32::System::Threading::{
        GetCurrentProcess, PROCESS_POWER_THROTTLING_CURRENT_VERSION,
        PROCESS_POWER_THROTTLING_EXECUTION_SPEED, PROCESS_POWER_THROTTLING_STATE,
        ProcessPowerThrottling, SetProcessInformation,
    };

    let state = PROCESS_POWER_THROTTLING_STATE {
        Version: PROCESS_POWER_THROTTLING_CURRENT_VERSION,
        ControlMask: PROCESS_POWER_THROTTLING_EXECUTION_SPEED,
        StateMask: 0,
    };
    // SAFETY: the pointer is to a live `PROCESS_POWER_THROTTLING_STATE`, which the call only reads,
    // and the size is its own. Windows versions without this setting refuse it, which changes
    // nothing.
    unsafe {
        SetProcessInformation(
            GetCurrentProcess(),
            ProcessPowerThrottling,
            (&raw const state).cast(),
            size_of_val(&state) as u32,
        );
    }
}

fn main() -> Result<()> {
    #[cfg(windows)]
    prefer_fast_cores();
    let Some(arguments) = cli::parse(env::args_os().skip(1))? else {
        println!("{}", cli::USAGE);
        return Ok(());
    };
    // Load the browser before any network access.
    let browser = Browser::read(&arguments.fingerprint)?;
    let trusted_root = arguments
        .trust_ca
        .map(|path| fs::read(&path).with_context(|| format!("reading {}", path.display())))
        .transpose()?;
    let artifacts = Artifacts::try_new(arguments.directory)?;
    let options = Options {
        proxy: arguments.proxy,
        trusted_root,
        sink: Some(Arc::new(artifacts)),
    };
    let runtime = Builder::new_multi_thread().enable_all().build()?;
    runtime.block_on(async {
        match arguments.entry {
            Entry::Iframe(iframe) => browser.prepare(iframe, &options).await,
            Entry::Page { url, widget } => {
                browser
                    .send_first_payload(&url, widget.as_ref(), &options)
                    .await
            }
            Entry::Solve(url) => {
                match browser.solve(&url, &options).await? {
                    Outcome::Token(token) => println!("{token}"),
                    Outcome::Cleared(cleared) => println!("cf_clearance={}", cleared.clearance),
                }
                Ok(())
            }
            Entry::Turnstile(turnstile) => {
                println!("{}", browser.solve_turnstile(turnstile, &options).await?);
                Ok(())
            }
        }
    })?;
    Ok(())
}
