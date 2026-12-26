//! Runs a challenge session through first-payload preparation, probe analysis, and optional
//! probe and checkbox solving. Challenge pages wrap the widget in a separate orchestrator
//! session.
//!
//! All POSTs share one client and encoder, preserving cookies, transport settings, and the seed
//! generated at session startup. Writes artifacts and progress to [`Sink`] immediately so
//! diagnostics survive later failures.

mod ahead;
mod challenge_page;
mod channel;
mod initial;
mod interaction;
mod probes;
mod sink;
mod stun;
mod timing;
mod widget;

pub use channel::Stage;
pub(crate) use initial::Navigation;
pub use sink::Sink;
pub(crate) use sink::{Discard, SinkFailed};
pub(crate) use widget::{
    Attempt, Embedding, Expect, native, navigate, prepare, send_first_payload,
};
pub use widget::{Clearance, Outcome};

#[cfg(test)]
mod tests {
    mod challenge_page;
}
