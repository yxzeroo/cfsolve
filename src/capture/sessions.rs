//! Tracks iframe sessions and writes their captures.
//!
//! Each rewritten iframe GET opens a session with the real modulus. Challenge POSTs use the
//! session bound to their ray, or bind to the latest unbound session. Shutdown writes the logs,
//! with the bodies still encrypted. [`read_payloads`] then runs the solver's extraction on a
//! logged session's original HTML and fills in its payloads. Extraction is slow, so running it
//! while the browser works would disturb the timings being captured.
//!
//! Each session directory holds the original and rewritten HTML, the full log `session.json`,
//! and `capture.json`, which `cargo run --example build_profile` turns into `answers.json`.
//!
//! A challenge page's own script has a session of its own, in `pages/page-NNNN`, which holds the
//! page and the original and rewritten script instead.

use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};
use std::{fs, str};

use anyhow::{Context, Result, bail, ensure};
use base64::Engine as _;
use base64::engine::general_purpose::STANDARD;
use num_bigint::BigUint;
use serde::{Serialize, Serializer};
use serde_json::{Value, json};
use url::Url;

use super::rsa::{ProxyKey, Rewrapped};
use crate::challenge::codec::{Envelope, SEED_LENGTH};
use crate::challenge::orchestrator::ChallengePage;
use crate::challenge::program::PreparedSession;
use crate::script::Source;
use crate::{challenge, stage2};

/// An iframe or challenge page script whose response was rewritten, starting a new session.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Iframe {
    #[serde(rename = "iframeUrl")]
    pub(super) url: String,
    #[serde(serialize_with = "lower_hex")]
    pub(super) real_modulus: BigUint,
    /// The challenge page that loads this script, unless this is an iframe.
    #[serde(skip)]
    pub(super) page: Option<ScriptPage>,
    #[serde(skip)]
    pub(super) original: String,
    #[serde(skip)]
    pub(super) rewritten: String,
    // Body sizes before and after rewriting, as observed by the browser.
    pub(super) upstream_encoded_bytes: u64,
    pub(super) upstream_decoded_bytes: u64,
    pub(super) observed_encoded_bytes: u64,
    pub(super) observed_decoded_bytes: u64,
}

/// A challenge page whose script was rewritten.
pub(super) struct ScriptPage {
    pub(super) html: String,
    pub(super) ray: String,
}

/// A challenge POST and its response.
#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Post {
    pub(super) url: String,
    pub(super) cf_chl: String,
    /// The unwrapped seed, in hex.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) seed: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) padding: Option<u8>,
    /// The body as the browser encrypted it, under the proxy modulus, in base64.
    pub(super) encrypted_body: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) error: Option<String>,
    pub(super) response_body: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) decoded_program: Option<String>,
}

/// `capture.json`: the iframe page and its POSTs. [`read_payloads`] fills in the payloads.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct CaptureJson<'session> {
    iframe_html: &'session str,
    posts: Vec<CapturedPost<'session>>,
    payloads: [(); 0],
}

/// A POST in `capture.json`. Unlike `session.json`, absent values are written as `null`.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct CapturedPost<'session> {
    url: &'session str,
    cf_chl: &'session str,
    seed: Option<&'session str>,
    padding: Option<u8>,
    error: Option<&'session str>,
    response_body: &'session str,
}

/// One iframe session, serialized as its `session.json`.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Session {
    #[serde(flatten)]
    iframe: Iframe,
    #[serde(serialize_with = "lower_hex")]
    proxy_modulus: BigUint,
    /// Whether every payload was read. Only complete sessions can become stored answers.
    complete: bool,
    /// The reason capture is incomplete.
    notes: Vec<String>,
    posts: Vec<Post>,
    /// The ray bound to this session's POSTs.
    #[serde(skip)]
    ray: Option<String>,
}

/// The proxy's sessions, indexed in the order they opened.
pub(super) struct Sessions {
    pub(super) proxy_key: ProxyKey,
    sessions: Mutex<Vec<Session>>,
}

impl Sessions {
    #[must_use]
    pub(super) fn new(proxy_key: ProxyKey) -> Self {
        Self {
            proxy_key,
            sessions: Mutex::default(),
        }
    }

    pub(super) fn lock(&self) -> MutexGuard<'_, Vec<Session>> {
        self.sessions.lock().expect("the session table lock")
    }

    /// Opens a session for `iframe`.
    pub(super) fn open(&self, iframe: Iframe) -> usize {
        let mut sessions = self.lock();
        let ray = iframe.page.as_ref().map(|page| page.ray.clone());
        sessions.push(Session {
            iframe,
            proxy_modulus: self.proxy_key.modulus.clone(),
            complete: false,
            notes: Vec::new(),
            posts: Vec::new(),
            ray,
        });
        sessions.len() - 1
    }

    /// Whether a session is bound to the ray of a POST to `url`.
    pub(super) fn is_bound(&self, url: &Url) -> bool {
        challenge::ray(url).is_ok_and(|ray| {
            let bound = |session: &Session| session.ray.as_deref() == Some(ray);
            self.lock().iter().any(bound)
        })
    }

    /// Finds the session for a POST to `url`. Binds a new ray to the latest unbound session.
    /// Returns `None` when no session is available.
    #[must_use]
    pub(super) fn bind(&self, url: &Url) -> Option<usize> {
        let ray = challenge::ray(url).ok()?;
        let mut sessions = self.lock();
        let bound = |session: &Session| session.ray.as_deref() == Some(ray);
        if let Some(index) = sessions.iter().position(bound) {
            return Some(index);
        }
        let index = sessions.iter().rposition(|session| session.ray.is_none())?;
        sessions[index].ray = Some(ray.to_owned());
        Some(index)
    }

    /// Re-encrypts session `index`'s POST seed with the real modulus.
    pub(super) fn rewrap(&self, index: usize, body: &[u8]) -> Result<Rewrapped> {
        let real = &self.lock()[index].iframe.real_modulus.clone();
        self.proxy_key.rewrap(body, real)
    }

    /// Writes each session's log under `out_dir` and returns the directories written.
    pub(super) fn write_all(&self, out_dir: &Path) -> Vec<PathBuf> {
        let mut written = Vec::new();
        let (mut iframes, mut pages) = (0.., 0..);
        for (index, session) in self.lock().iter().enumerate() {
            let dir = out_dir.join(match session.iframe.page {
                None => format!("sessions/session-{:04}", iframes.next().unwrap_or(index)),
                Some(_) => format!("pages/page-{:04}", pages.next().unwrap_or(index)),
            });
            match session.write(&dir) {
                Ok(()) => written.push(dir),
                Err(error) => eprintln!("session {index}: writing the log failed: {error:#}"),
            }
        }
        written
    }
}

impl Session {
    pub(super) fn record(&mut self, post: Post) {
        self.posts.push(post);
    }

    /// Writes the session files to `dir`.
    fn write(&self, dir: &Path) -> Result<()> {
        fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
        let [original, rewritten] = match &self.iframe.page {
            None => IFRAME_FILES,
            Some(page) => {
                write_file(&dir.join(PAGE_FILE), &page.html)?;
                SCRIPT_FILES
            }
        };
        write_file(&dir.join(original), &self.iframe.original)?;
        write_file(&dir.join(rewritten), &self.iframe.rewritten)?;
        let log = serde_json::to_string_pretty(self)?;
        write_file(&dir.join("session.json"), log)?;
        let page = self.iframe.page.as_ref();
        let mut capture = CaptureJson {
            iframe_html: page.map_or(&self.iframe.original, |page| &page.html),
            posts: Vec::new(),
            payloads: [],
        };
        for post in &self.posts {
            capture.posts.push(CapturedPost {
                url: &post.url,
                cf_chl: &post.cf_chl,
                seed: post.seed.as_deref(),
                padding: post.padding,
                error: post.error.as_deref(),
                response_body: &post.response_body,
            });
        }
        let capture = serde_json::to_string_pretty(&capture)?;
        write_file(&dir.join("capture.json"), capture)
    }
}

/// The original and rewritten document of an iframe session.
const IFRAME_FILES: [&str; 2] = ["original.html", "rewritten.html"];
/// The original and rewritten script of a challenge page's session.
const SCRIPT_FILES: [&str; 2] = ["original.js", "rewritten.js"];
/// The challenge page of a page session.
const PAGE_FILE: &str = "page.html";

/// Writes `contents` to `path`, naming the path in any error.
pub(super) fn write_file(path: &Path, contents: impl AsRef<[u8]>) -> Result<()> {
    fs::write(path, contents).with_context(|| format!("writing {}", path.display()))
}

fn lower_hex<S: Serializer>(number: &BigUint, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_str(&format_args!("{number:x}"))
}

/// Reads the payloads of the session logged in `session_dir`, using the parameters extraction
/// recovers from the original iframe or script and each POST's logged seed. Writes the completed session to
/// `out_dir`, which may be the same directory, and returns how many payloads were read. The
/// session is complete if every POST was forwarded and read.
///
/// Needs a deep stack; see [`crate::deep_stack`].
pub fn read_payloads(session_dir: &Path, out_dir: &Path) -> Result<usize> {
    let read = |name: &str| {
        let path = session_dir.join(name);
        fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let page = session_dir.join(PAGE_FILE).exists();
    let files = if page { SCRIPT_FILES } else { IFRAME_FILES };
    let original = read(files[0])?;
    let mut log: Value = serde_json::from_str(&read("session.json")?)?;
    let mut capture: Value = serde_json::from_str(&read("capture.json")?)?;

    let iframe = log["iframeUrl"]
        .as_str()
        .context("the log has no iframe URL")?;
    let iframe = Url::parse(iframe)?;
    let javascript = if page {
        ChallengePage::parse(&read(PAGE_FILE)?, &iframe)?
            .context("the logged page is not a challenge page")?
            .javascript(&original)
    } else {
        challenge::inline_javascript(&original)?
    };
    let source = Source::try_new(&crate::deobfuscate::deobfuscate(javascript)?.text)?;
    let program = PreparedSession::try_new(&source, &iframe)?.into_program();
    let codec = &program.codec;
    ensure!(
        log["realModulus"].as_str() == Some(&format!("{:x}", codec.modulus)),
        "extraction finds another modulus than the one the proxy swapped"
    );

    let posts = log["posts"].as_array().context("the log has no posts")?;
    let mut payloads = Vec::new();
    let mut notes = Vec::new();
    // The program answering a POST prepares the next one and lays out its results.
    let mut answer: Option<&str> = None;
    for post in posts {
        let text = |name: &str| post[name].as_str();
        let url = text("url").unwrap_or_default();
        let read_post = || -> Result<Value> {
            if let Some(error) = text("error") {
                bail!("{error}");
            }
            let seed = seed_bytes(text("seed").context("the POST has no logged seed")?)?;
            ensure!(
                seed[0] == codec.seed_marker,
                "the seed starts with {}, not the marker {}",
                seed[0],
                codec.seed_marker
            );
            let body = text("encryptedBody").context("the POST has no body")?;
            let body = STANDARD.decode(body).context("decoding the logged body")?;
            let message = Envelope::decode(&body)?.open(&seed, &codec.secret)?;
            let results = match answer {
                Some(program) => {
                    let program = STANDARD.decode(program).context("decoding the program")?;
                    stage2::analysis::results(&source, &program)
                        .context("reading the layouts of the results")?
                }
                None => None,
            };
            let payload = program.serializer.read(&message, results.as_ref())?;
            Ok(serde_json::to_value(payload)?)
        };
        match read_post() {
            Ok(payload) => payloads.push(json!({"url": url, "payload": payload})),
            Err(error) => notes.push(format!("POST {url}: {error:#}")),
        }
        answer = text("decodedProgram");
    }
    if posts.is_empty() {
        notes.push("the browser sent no POST".to_owned());
    }
    let count = payloads.len();
    log["complete"] = Value::from(notes.is_empty());
    log["notes"] = Value::from(notes);
    capture["payloads"] = Value::from(payloads);
    fs::create_dir_all(out_dir).with_context(|| format!("creating {}", out_dir.display()))?;
    if session_dir != out_dir {
        for name in files.into_iter().chain([PAGE_FILE]) {
            let from = session_dir.join(name);
            if from.exists() {
                fs::copy(&from, out_dir.join(name))
                    .with_context(|| format!("copying {}", from.display()))?;
            }
        }
    }
    for (name, value) in [("session.json", &log), ("capture.json", &capture)] {
        write_file(&out_dir.join(name), serde_json::to_string_pretty(value)?)?;
    }
    Ok(count)
}

/// Parses a seed the log holds as lowercase hex.
fn seed_bytes(hex: &str) -> Result<[u8; SEED_LENGTH]> {
    ensure!(
        hex.len() == 2 * SEED_LENGTH,
        "a {SEED_LENGTH}-byte value needs {} hex digits",
        2 * SEED_LENGTH
    );
    let mut seed = [0; SEED_LENGTH];
    for (byte, pair) in seed.iter_mut().zip(hex.as_bytes().chunks(2)) {
        *byte = u8::from_str_radix(str::from_utf8(pair)?, 16)?;
    }
    Ok(seed)
}
