//! Reference probe strings and names used by recognizers and stored answers.
//!
//! Builds randomize fields, states, and options; [`super::vocabulary`] translates session names
//! to this reference. This module declares all reference names used by the crate. Tests check
//! them against their probe families so regenerating `reference.json` exposes stale
//! declarations.

use std::sync::LazyLock;

use serde::Deserialize;
use sha2::Sha256;

/// The reference build: each probe's collection strings, in program order.
#[derive(Deserialize)]
pub(crate) struct Reference {
    pub probes: Vec<Vec<String>>,
    /// Reference-text identifier used by stored answers.
    #[serde(skip)]
    pub digest: String,
}

/// The embedded reference build, parsed once.
pub(crate) static REFERENCE: LazyLock<Reference> = LazyLock::new(|| {
    use sha2::Digest;

    let text = include_str!("reference.json");
    let mut reference: Reference =
        serde_json::from_str(text).expect("the embedded reference is valid JSON");
    reference.digest = format!("{:x}", Sha256::digest(text))[..16].to_owned();
    reference
});

/// The challenge option (`_cf_chl_opt`) naming the platform segment of a probe's request path.
pub(crate) const PLATFORM_OPTION: &str = "_a192eab40513c3a19d77dcff";
/// The option holding the session's ray, which the worker fetch requests.
pub(crate) const RAY_OPTION: &str = "_ac09f09ddeb466f1228db6c4";
/// The option holding the nonce the worker fetch requests.
pub(crate) const NONCE_OPTION: &str = "_f708441d52143ac9786e5167";

pub(crate) const CLOCK_RESULT: &str = "_000000000000000000000000";
/// What the clock probe reports when its worker fails.
pub(crate) const CLOCK_FALLBACK: &str = "_a76612986c7a466d3c491ee8";

pub(crate) const DATES_TODAY: &str = "_000000000000000000000005";
pub(crate) const DATES_OFFSET: &str = "_000000000000000000000006";
pub(crate) const DATES_ZONE: &str = "_000000000000000000000007";
/// A new document's `lastModified`, the local time formatted `MM/DD/YYYY hh:mm:ss`.
pub(crate) const DATES_LAST_MODIFIED: &str = "_000000000000000000000008";
/// The probe's current `Date` in epoch milliseconds.
pub(crate) const DATES_NOW: &str = "_000000000000000000000009";

pub(crate) const DOM_MUTATION_RESULT: &str = "_000000000000000000000000";
/// What the probe's checks of the browser's DOM report.
pub(crate) const DOM_MUTATION_CHECKS: &str = "_000000000000000000000001";

// Environment and environment-audit names with session-specific replay patches.

/// The environment probe's `document.referrer`.
pub(crate) const ENVIRONMENT_REFERRER: &str = "_000000000000000000000001";
/// The audit's groups of readers, by the value they read.
pub(crate) const ENVIRONMENT_AUDIT_GROUPS: &str = "_000000000000000000000001";
/// The audit's measured values.
pub(crate) const ENVIRONMENT_AUDIT_VALUES: &str = "_000000000000000000000002";
/// Navigation decoded size minus a Server-Timing duration.
pub(crate) const ENVIRONMENT_AUDIT_REDUCTION: &str = "_a9ece56399af1cc3392eae7c";
/// Navigation decoded size.
pub(crate) const ENVIRONMENT_AUDIT_DECODED: &str = "_431c5b13707371c3e8d28d60";
/// Navigation encoded size.
pub(crate) const ENVIRONMENT_AUDIT_ENCODED: &str = "_b0e7adb8213be812c2426665";
/// Whether the probe's frame supports touch events.
pub(crate) const ENVIRONMENT_AUDIT_TOUCH: &str = "_f716d5414488236d6341c938";
/// The probe frame's `isSecureContext` value.
pub(crate) const ENVIRONMENT_AUDIT_SECURE: &str = "_2a205f586ce93cc526556e6c";
/// The value of `Notification.permission`.
pub(crate) const ENVIRONMENT_AUDIT_PERMISSION: &str = "_0b692c95cbd5ebeca755b317";

/// The isolation probe's results for blocked evaluation and cross-origin history writes.
pub(crate) const ISOLATION_FAILURE_FIELDS: [&str; 2] =
    ["_000000000000000000000002", "_000000000000000000000005"];
pub(crate) const STYLESHEETS_TEXT: &str = "_000000000000000000000002";
pub(crate) const STYLESHEETS_HASH: &str = "_000000000000000000000000";

/// The error-message probe's length in its record, and the payload field publishing it, which the
/// media and audio probes read.
pub(crate) const ERROR_MESSAGE_LENGTH_FIELD: &str = "_000000000000000000000000";
pub(crate) const ERROR_MESSAGE_LENGTH_RESULT: &str = "_df55aa16a77ed651cab2ca16";

pub(crate) const IMAGE_WIDTH: &str = "_000000000000000000000000";
pub(crate) const IMAGE_HEIGHT: &str = "_000000000000000000000001";
pub(crate) const IMAGE_TIMESTAMP: &str = "_000000000000000000000002";
/// The descriptions of the image's Server-Timing metrics named [`IMAGE_METRIC`].
pub(crate) const IMAGE_DESCRIPTIONS: &str = "_000000000000000000000003";
pub(crate) const IMAGE_METRIC: &str = "_4e57062bd91ca73ee25ea90d";
/// What the probe reports as both dimensions when the image fails to load.
pub(crate) const IMAGE_LOAD_ERROR: &str = "_32beca66d4f6b7055c3faaa7";
/// Dimension values reported before the image load finishes.
pub(crate) const IMAGE_PENDING: &str = "_6948f5251fb4182df9123e57";
/// The key the probe's worker replies with when its deadline passes.
pub(crate) const IMAGE_WORKER_TIMEOUT: &str = "_a7c8e26bbd8c6aa3be24cea5";
/// A name the probe shares with the other probes that await a promise.
pub(crate) const IMAGE_AWAITING: &str = "_a92c5aaa7ffe0a9e04a7e829";

pub(crate) const MEDIA_STATE: &str = "_000000000000000000000000";
/// The state the probe reports once it has a connection.
pub(crate) const MEDIA_CONNECTED: &str = "_f99b56fd120acc64617cb10e";
/// Whether the aspect ratio of a canvas's video track is rounded up from a limit just above 1.
pub(crate) const MEDIA_ASPECT_RATIO: &str = "_000000000000000000000010";
pub(crate) const MEDIA_CODECS: &str = "_000000000000000000000002";
pub(crate) const MEDIA_CANDIDATES: &str = "_000000000000000000000008";
pub(crate) const MEDIA_SDP: &str = "_000000000000000000000009";
pub(crate) const MEDIA_SUPPORT: &str = "_00000000000000000000000a";
pub(crate) const MEDIA_ICE_STATE: &str = "_00000000000000000000000f";
pub(crate) const MEDIA_UNAVAILABLE: &str = "_441a27615ffc742dc00465e4";
pub(crate) const MEDIA_CANDIDATE: &str = "_c5c07aec0d0f801b804029d7";
pub(crate) const MEDIA_CANDIDATE_TIME: &str = "_40f4a366fe5a276490e82dac";
pub(crate) const MEDIA_DATA_CHANNEL: &str = "_000000000000000000000007";
pub(crate) const MEDIA_REUSED: &str = "_00000000000000000000000b";
pub(crate) const MEDIA_PRIOR_COUNT: &str = "_00000000000000000000000c";
pub(crate) const MEDIA_FIRST_CANDIDATE: &str = "_00000000000000000000000d";
pub(crate) const MEDIA_ELAPSED: &str = "_00000000000000000000000e";
pub(crate) const MEDIA_CHANNEL_ERROR: &str = "_000000000000000000000003";
pub(crate) const MEDIA_SEED_OFFER_ERROR: &str = "_000000000000000000000004";
pub(crate) const MEDIA_SEED_GATHER_ERROR: &str = "_000000000000000000000006";

/// Recognition recovers the network information probe's output names from the probe itself.
#[cfg(test)]
pub(crate) const NETWORK_INFORMATION_OUTPUTS: [&str; 6] = [
    "_000000000000000000000000",
    "_000000000000000000000001",
    "_000000000000000000000002",
    "_000000000000000000000003",
    "_000000000000000000000004",
    "_000000000000000000000005",
];

/// The worker's response text, or a marker of its failure.
pub(crate) const PRIVATE_TOKEN_RESULT: &str = "_000000000000000000000001";
pub(crate) const PRIVATE_TOKEN_ELAPSED: &str = "_000000000000000000000004";
pub(crate) const PRIVATE_TOKEN_ERROR: &str = "_000000000000000000000000";
pub(crate) const PRIVATE_TOKEN_TOKEN: &str = "_000000000000000000000002";
pub(crate) const PRIVATE_TOKEN_TIMESTAMP: &str = "_000000000000000000000003";
/// The error the probe reports when its worker reaches its deadline.
pub(crate) const PRIVATE_TOKEN_TIMEOUT_ERROR: &str = "_7a0871f911f5a59ac7f8b833";
/// The result the probe reports when its worker fails, and before the status of a refused fetch.
pub(crate) const PRIVATE_TOKEN_FAILED: &str = "_3476c8de7a2fb724d841db26";
pub(crate) const PRIVATE_TOKEN_REFUSED: &str = "_2569be7b5a1536e459022242";
/// The response's `cf-chl-request-receipt` header.
pub(crate) const PRIVATE_TOKEN_RECEIPT: &str = "_000000000000000000000005";
/// The flag every reply of the probe's worker sets.
pub(crate) const PRIVATE_TOKEN_WORKER_REPLIED: &str = "_cb713f5d5fc6b73be697aa5e";
/// The reply field holding the worker fetch error.
pub(crate) const PRIVATE_TOKEN_WORKER_ERROR: &str = "_9642fe8b3f0fda788e01a189";

pub(crate) const WORKER_FETCH_STATUS: &str = "_000000000000000000000000";
pub(crate) const WORKER_FETCH_TOKEN: &str = "_000000000000000000000001";

pub(crate) const WORKER_NAVIGATOR_INDICATOR: &str = "_000000000000000000000000";
pub(crate) const WORKER_NAVIGATOR_RESULT: &str = "_000000000000000000000001";

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stage2::registry::Kind;

    #[test]
    fn every_name_is_in_its_familys_reference_probes() {
        let mut names = vec![
            (Kind::ClockResolution, CLOCK_RESULT),
            (Kind::ClockResolution, CLOCK_FALLBACK),
            (Kind::DateParsingOffsets, DATES_TODAY),
            (Kind::DateParsingOffsets, DATES_OFFSET),
            (Kind::DateParsingOffsets, DATES_ZONE),
            (Kind::DateParsingOffsets, DATES_LAST_MODIFIED),
            (Kind::DateParsingOffsets, DATES_NOW),
            (Kind::DomMutation, DOM_MUTATION_RESULT),
            (Kind::DomMutation, DOM_MUTATION_CHECKS),
            (Kind::Environment, ENVIRONMENT_REFERRER),
            (Kind::Stylesheets, STYLESHEETS_TEXT),
            (Kind::Stylesheets, STYLESHEETS_HASH),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_GROUPS),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_VALUES),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_REDUCTION),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_DECODED),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_ENCODED),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_TOUCH),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_SECURE),
            (Kind::EnvironmentAudit, ENVIRONMENT_AUDIT_PERMISSION),
            (Kind::ErrorMessageLength, ERROR_MESSAGE_LENGTH_RESULT),
            (Kind::Image, PLATFORM_OPTION),
            (Kind::Image, IMAGE_WIDTH),
            (Kind::Image, IMAGE_HEIGHT),
            (Kind::Image, IMAGE_TIMESTAMP),
            (Kind::Image, IMAGE_DESCRIPTIONS),
            (Kind::Image, IMAGE_METRIC),
            (Kind::Image, IMAGE_LOAD_ERROR),
            (Kind::Image, IMAGE_PENDING),
            (Kind::Image, IMAGE_WORKER_TIMEOUT),
            (Kind::Image, IMAGE_AWAITING),
            (Kind::Media, MEDIA_STATE),
            (Kind::Media, MEDIA_CONNECTED),
            (Kind::Media, MEDIA_ASPECT_RATIO),
            (Kind::Media, MEDIA_CODECS),
            (Kind::Media, MEDIA_CANDIDATES),
            (Kind::Media, MEDIA_SDP),
            (Kind::Media, MEDIA_SUPPORT),
            (Kind::Media, MEDIA_ICE_STATE),
            (Kind::Media, MEDIA_UNAVAILABLE),
            (Kind::Media, MEDIA_CANDIDATE),
            (Kind::Media, MEDIA_CANDIDATE_TIME),
            (Kind::Media, MEDIA_DATA_CHANNEL),
            (Kind::Media, MEDIA_REUSED),
            (Kind::Media, MEDIA_PRIOR_COUNT),
            (Kind::Media, MEDIA_FIRST_CANDIDATE),
            (Kind::Media, MEDIA_ELAPSED),
            (Kind::Media, MEDIA_CHANNEL_ERROR),
            (Kind::Media, MEDIA_SEED_OFFER_ERROR),
            (Kind::Media, MEDIA_SEED_GATHER_ERROR),
            (Kind::PrivateToken, PLATFORM_OPTION),
            (Kind::PrivateToken, PRIVATE_TOKEN_RESULT),
            (Kind::PrivateToken, PRIVATE_TOKEN_FAILED),
            (Kind::PrivateToken, PRIVATE_TOKEN_REFUSED),
            (Kind::PrivateToken, PRIVATE_TOKEN_RECEIPT),
            (Kind::PrivateToken, PRIVATE_TOKEN_ELAPSED),
            (Kind::PrivateToken, PRIVATE_TOKEN_ERROR),
            (Kind::PrivateToken, PRIVATE_TOKEN_TOKEN),
            (Kind::PrivateToken, PRIVATE_TOKEN_TIMESTAMP),
            (Kind::PrivateToken, PRIVATE_TOKEN_TIMEOUT_ERROR),
            (Kind::PrivateToken, PRIVATE_TOKEN_WORKER_REPLIED),
            (Kind::PrivateToken, PRIVATE_TOKEN_WORKER_ERROR),
            (Kind::WorkerFetch, PLATFORM_OPTION),
            (Kind::WorkerFetch, RAY_OPTION),
            (Kind::WorkerFetch, NONCE_OPTION),
            (Kind::WorkerFetch, WORKER_FETCH_STATUS),
            (Kind::WorkerFetch, WORKER_FETCH_TOKEN),
            (Kind::WorkerNavigator, WORKER_NAVIGATOR_INDICATOR),
            (Kind::WorkerNavigator, WORKER_NAVIGATOR_RESULT),
        ];
        names.extend(NETWORK_INFORMATION_OUTPUTS.map(|name| (Kind::NetworkInformation, name)));
        for (kind, name) in names {
            for &reference in kind.references() {
                assert!(
                    REFERENCE.probes[reference - 1]
                        .iter()
                        .any(|text| text == name),
                    "reference probe {reference} ({kind}) has no {name}: update the name to the \
                     reference build's"
                );
            }
        }
    }
}
