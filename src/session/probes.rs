//! Answers the probes from stored device facts or current observations, and builds the probe
//! payload with record timestamps scheduled to finish just before it is sent.

use std::collections::BTreeMap;
use std::time::Duration;

use anyhow::{Context, Result, ensure};
use tokio::{task, time};
use url::Url;
use wreq::ws::message::Message;

use super::channel::Submission;
use super::stun::{self, StunAhead};
use super::timing::{self, Schedule, Timeline, Timer};
use super::widget::{Embedding, WidgetSession};
use crate::browser::{Profile, Solve};
use crate::challenge::{payload, source};
use crate::engine::Engine;
use crate::http::{self, FetchOptions};
use crate::js::{self, JsObject, JsValue, Options, Payload, Window, json};
use crate::performance_clock::{self, PerformanceClock};
use crate::resource_timing::LoadTiming;
use crate::stage2::call_stack;
use crate::stage2::payload::State;
use crate::stage2::probes::{
    clock, host_reachability, ice, image, media, performance, private_token, websocket_echo,
    worker_fetch,
};
use crate::stage2::records::{Probe, ProbePlan};
use crate::stage2::registry::{Facts, Kind, Observed, Operation, Treatment};
use crate::stage2::replay::{self, Replay};

/// Timeout for host reachability fetches. Browsers report these hosts as unreachable within
/// milliseconds.
const REACHABILITY_TIMEOUT: Duration = Duration::from_secs(5);

/// A probe kind's duration when nothing else gives one.
const DEFAULT_DURATION_MS: i64 = 2;

/// The probe payload and session state needed by the later interaction stage.
pub(crate) struct ProbeSubmission {
    pub payload: Submission,
    pub options: Options,
    pub window: Window,
    /// The window position and decorations the environment audit reported.
    pub geometry: BTreeMap<String, f64>,
}

/// Answers the first response's probe plan using `solve` facts. Schedules sending no earlier
/// than a browser could finish all probes.
pub(crate) async fn prepare(
    session: &WidgetSession<'_>,
    solve: &Solve,
    stun: Option<StunAhead>,
) -> Result<ProbeSubmission> {
    let (merged, profile) = (&session.merged, &solve.profile);
    let answers = solve.answers.as_ref();
    // Reuse widget answers on challenge pages when no separate answers are configured.
    let answers = match session.embedding {
        Embedding::Site => answers,
        Embedding::ChallengePage => solve.challenge_page_answers.as_ref().or(answers),
    };
    let engine = session.client.engine();
    let plan = session.analysis.plan();
    let mut options = session.request.options.clone();
    let mut observed = observe(session, plan, profile)?;
    observed.page_signals = Some(merged.page_signals.clone());
    let replay = answers.map(|answers| Replay::new(answers, plan));
    let planned = durations(plan, &profile.durations, &observed, replay.as_ref());
    // The program starts its first probe a fixed time after it arrives, while it was being read
    // here. If that took until after the first request a probe makes, the program arrived later.
    let startup_ms = i64::from(profile.startup_ms);
    let first_post = session
        .first_post
        .finishing_at(performance_clock::epoch_ms() - quiet_ms(plan, &planned) - startup_ms);
    let first_probe_at = first_post.ended_ms() as i64 + startup_ms;
    // The stack is needed only for the records, so rebuild it while the probes run.
    let probes = run_probes(
        session,
        plan,
        &options,
        profile,
        &mut observed,
        &planned,
        first_probe_at,
    );
    let ((schedule, fetches), stack, media) = tokio::try_join!(
        probes,
        probe_stack(session, plan),
        connect_media(session, plan, profile, stun)
    )?;
    observed.stack = stack;
    observed.media = media;
    let dates = plan.operation(Kind::DateParsingOffsets);
    observed.date_ms = dates.map(|(probe, _)| schedule.marks[probe.position()].start);
    if let (Some((probe, _)), Some(media)) = (plan.operation(Kind::Media), &mut observed.media) {
        media.begin_at(schedule.marks[probe.position()].start);
    }
    // Resource timings now include the first POST and probe requests.
    if let Some(timing) = &merged.state.timing {
        let mut resources = merged.resources.clone();
        let timeline = &merged.timeline;
        resources.push(timing.report(&timeline.resource(&first_post)));
        resources.extend(
            fetches
                .iter()
                .map(|fetch| timing.report(&timeline.resource(fetch))),
        );
        options.insert(timing.option.clone(), JsValue::Array(resources));
    }
    // The sender logged the first POST after sending it.
    if let Some(log) = &merged.state.post_log {
        log.record(&mut options, &first_post, &session.clock())?;
    }
    // Build window values from installed globals, values read by the first payload, then
    // profile overrides.
    let mut window = merged.window.clone();
    window.extend(merged.globals.clone());
    if let Some(log) = &merged.selector_log {
        window.insert(log.clone(), json!(plan.selector_log(&options)));
    }
    window.extend(profile.window.clone());
    observed.script_globals = source::script_globals(&session.fetched.source);

    if let Some((probe, Operation::PerformanceEntries { fields })) =
        plan.operation(Kind::PerformanceEntries)
    {
        observed.performance = Some(performance::Measurement::observed(
            plan,
            probe.index,
            &merged.timeline,
            &merged.navigation,
            &first_post,
            &fetches,
            &fields.mark_name(session.request.ray()?),
            schedule.marks[probe.position()].start,
            engine,
        ));
    }
    let mut globals = merged.audit_globals.0.clone();
    let facts = session.fetched.source.facts();
    let own = facts.globals.0.iter();
    globals.extend(own.map(|(name, signature)| (name.clone(), signature.clone())));
    let globals = replay::Globals(globals);
    let stored = replay::Session {
        iframe_html: &session.fetched.iframe.html,
        iframe_url: session.fetched.iframe.url.as_str(),
        referrer: session.fetched.referrer.as_deref().unwrap_or_default(),
        navigation: &session.fetched.iframe.navigation,
        options: &options,
        trace: facts.trace.as_ref(),
        controller: plan.controller_trace.as_deref(),
        globals: &globals,
        array_marker: facts.array_marker.as_deref(),
        record_names: session.encoder.record_names(),
        clock: &session.clock(),
        script: session.fetched.source.text(),
    };
    let records = records(
        plan,
        &profile.facts,
        &observed,
        replay.as_ref(),
        &stored,
        &schedule,
        engine,
    )?;
    let mut plaintext = plan.assemble(
        &State {
            environment: merged.environment(&options, &window),
            input: &merged.first,
        },
        records,
        &profile.document,
        profile.pending_ms.into(),
    )?;
    ensure!(
        plaintext.len() > plan.probes().len(),
        "the assembled payload holds nothing besides records"
    );
    payload::append_send_time_at(&mut plaintext, &merged.state, &options, schedule.send_at);
    let geometry = window_geometry(plan, replay.as_ref(), &plaintext);
    Ok(ProbeSubmission {
        payload: Submission {
            plaintext,
            globals: window.clone(),
            results: plan.results.clone(),
            send_at: schedule.send_at,
        },
        options,
        window,
        geometry,
    })
}

/// Refreshes the media probe's connection, if the plan has one. The iframe opened it when it sent
/// its first payload, so it can be gathered while the probes run.
async fn connect_media(
    session: &WidgetSession<'_>,
    plan: &ProbePlan,
    profile: &Profile,
    stun: Option<StunAhead>,
) -> Result<Option<media::Measurement>> {
    let (Some((probe, _)), Some(previous)) = (plan.operation(Kind::Media), &profile.facts.media)
    else {
        return Ok(None);
    };
    // STUN bypasses proxies, so behind one it would report another address than the requests
    // come from.
    let servers = if session.client.is_direct() {
        stun::servers(plan)
    } else {
        Vec::new()
    };
    let gathered = stun::addresses(stun, &servers, ice::hosts(previous)).await?;
    let media = ice::refresh(previous.clone(), &gathered, session.first_post.started_ms)
        .with_context(|| format!("refreshing probe {}'s media", probe.index))?;
    session.sink.json("media-measurement.json", &media)?;
    Ok(Some(media))
}

/// Collects the measurements that make no requests, except the stack and the media connection.
/// Probes with requests make them as they run; see [`run_probes`].
fn observe(session: &WidgetSession<'_>, plan: &ProbePlan, profile: &Profile) -> Result<Observed> {
    let mut observed = Observed::default();
    let facts = &profile.facts;
    let resolution = session.clock_resolution();
    if let Some((probe, Operation::Benchmark { fields })) = plan.operation(Kind::Benchmark) {
        let measured = fields
            .measure(&facts.benchmark_worker, resolution)
            .with_context(|| format!("running probe {}'s benchmark", probe.index))?;
        observed.benchmark = Some(measured);
    }
    // The worker compares 5000 consecutive clock-reading pairs. Chrome's call overhead usually
    // crosses a 100 µs boundary; faster native reads may miss all boundaries. Retry until a
    // pair crosses one.
    if plan.operation(Kind::ClockResolution).is_some() {
        let worker = PerformanceClock::started_now(resolution);
        let readings = (0..20)
            .map(|_| worker.back_to_back(clock::PAIRS))
            .find(|pairs| pairs.iter().any(|[before, after]| before < after))
            .unwrap_or_else(|| worker.back_to_back(clock::PAIRS));
        observed.clock = Some(readings);
    }
    Ok(observed)
}

/// Runs the WebSocket echo exchange. After opening, sends `String(performance.now())` and sends a
/// new reading after each echo. Closes the socket when enough echoes return or the timeout expires.
async fn echo_websocket(
    session: &WidgetSession<'_>,
    fields: &websocket_echo::Fields,
    options: &Options,
) -> Result<websocket_echo::Measurement> {
    use websocket_echo::{ECHOES, End, Measurement};

    let (client, iframe) = (session.client, &session.fetched.iframe);
    let url = fields.url(options, &iframe.url)?;
    let clock = PerformanceClock::from_epoch_origin(
        session.merged.timeline.origin_ms,
        session.clock_resolution(),
    );
    let started_ms = performance_clock::epoch_ms();
    let deadline = time::Instant::now() + Duration::from_millis(websocket_echo::TIMEOUT_MS);
    let constructed = clock.now();
    let mut measured = Measurement {
        end: End::TimedOut,
        sent: 0,
        received: 0,
        opened_ms: None,
        round_trips: Vec::new(),
        elapsed_ms: 0,
    };
    let mut socket = None;
    let exchange = async {
        let Ok(opened) = http::open_websocket(client, iframe, &url).await else {
            return End::Failed;
        };
        measured.opened_ms = Some(clock.now() - constructed);
        let socket = socket.insert(opened);
        while measured.sent < ECHOES {
            measured.sent += 1;
            let reading = js::string(Some(&json!(clock.now())));
            if socket.send(Message::text(reading)).await.is_err() {
                return End::Failed;
            }
            // Ping and pong frames do not trigger `message` events. Binary data converts to `NaN`.
            let echoed = loop {
                match socket.recv().await {
                    Some(Ok(Message::Text(text))) => break js::string_number(text.as_str()),
                    Some(Ok(Message::Binary(_))) => break f64::NAN,
                    Some(Ok(Message::Ping(_) | Message::Pong(_))) => {}
                    Some(Ok(Message::Close(_))) | None => return End::Closed,
                    Some(Err(_)) => return End::Failed,
                }
            };
            measured.received += 1;
            if echoed.is_finite() {
                measured.round_trips.push(clock.now() - echoed);
            }
        }
        End::Echoed
    };
    measured.end = time::timeout_at(deadline, exchange)
        .await
        .unwrap_or(End::TimedOut);
    measured.elapsed_ms = performance_clock::epoch_ms() - started_ms;
    if let Some(mut socket) = socket {
        // Ignore close errors because the result has already been recorded.
        let _ = socket.send(Message::Close(None)).await;
    }
    Ok(measured)
}

/// Rebuilds the stack probe result using the session script and engine's stack format. The VM
/// executes closures within its dispatch loop, so neither engine shows additional VM call levels.
async fn probe_stack(session: &WidgetSession<'_>, plan: &ProbePlan) -> Result<Option<String>> {
    let Some((probe, Operation::Stack { fields })) = plan.operation(Kind::Stack) else {
        return Ok(None);
    };
    let calls = fields.calls.with_context(|| {
        format!(
            "probe {}'s calls leading to `new Error()` have an unrecognized shape",
            probe.index
        )
    })?;
    let fetched = &session.fetched;
    let javascript = fetched.javascript.clone();
    let original_calls = fetched.original_calls.clone();
    let origin = fetched.script_position()?;
    let engine = session.client.engine();
    let stack = task::spawn_blocking(move || {
        let resumed = call_stack::Resumption::Timer;
        let geometry = call_stack::recover_probe(&javascript, &original_calls, calls, resumed)?;
        anyhow::Ok(geometry.format(&origin, engine))
    })
    .await
    .context("the stack recovery thread failed")?
    .with_context(|| format!("rebuilding probe {}'s stack", probe.index))?;
    Ok(Some(stack))
}

/// Chooses probe durations from completed work, `configured` profile values, stored answers, or
/// defaults, in that order.
fn durations(
    plan: &ProbePlan,
    configured: &BTreeMap<String, u32>,
    observed: &Observed,
    replay: Option<&Replay<'_>>,
) -> Vec<i64> {
    let duration = |probe: &Probe| {
        if let Some(family) = probe.operation.as_ref().map(Operation::family) {
            if let Some(measured) = observed.duration_ms(family) {
                return measured;
            }
            if let Some(&recorded) = configured.get(family.as_str()) {
                return i64::from(recorded);
            }
        }
        let stored = replay.and_then(|replay| replay.duration(probe));
        stored.unwrap_or(DEFAULT_DURATION_MS)
    };
    plan.probes().iter().map(duration).collect()
}

/// What a probe's requests returned.
enum Requested {
    PrivateToken(private_token::Measurement),
    WorkerFetch(worker_fetch::Measurement),
    HostReachability(Vec<host_reachability::Outcome>),
    WebSocketEcho(websocket_echo::Measurement),
    /// The image, and its load, which resource timing lists.
    Image(image::Measurement, LoadTiming),
}

impl Requested {
    fn observe(self, observed: &mut Observed, loads: &mut Vec<LoadTiming>) {
        match self {
            Self::PrivateToken(measured) => observed.private_token = Some(measured),
            Self::WorkerFetch(measured) => observed.worker_fetch = Some(measured),
            Self::HostReachability(outcomes) => observed.host_reachability = Some(outcomes),
            Self::WebSocketEcho(measured) => observed.websocket_echo = Some(measured),
            Self::Image(measured, load) => {
                observed.image = Some(measured);
                loads.push(load);
            }
        }
    }
}

/// Whether `probe` makes requests, which [`request`] does.
fn makes_requests(probe: &Probe) -> bool {
    matches!(
        probe.operation,
        Some(
            Operation::PrivateToken { .. }
                | Operation::WorkerFetch { .. }
                | Operation::Image { .. }
                | Operation::HostReachability { .. }
                | Operation::WebSocketEcho { .. }
        )
    )
}

/// How long the probes that last as `planned` run before the first one that makes requests.
fn quiet_ms(plan: &ProbePlan, planned: &[i64]) -> i64 {
    let mut timeline = Timeline::starting(0);
    for (probe, &planned_ms) in plan.probes().iter().zip(planned) {
        if makes_requests(probe) {
            break;
        }
        timeline.finish(planned_ms, None);
    }
    timeline.next_start
}

/// Runs the probes in order from `first_probe_at`. Returns the probes' marks and the loads resource
/// timing lists.
///
/// Probes that make requests finish without waiting for them, so the next ones run meanwhile. The
/// payload waits for them all.
async fn run_probes(
    session: &WidgetSession<'_>,
    plan: &ProbePlan,
    options: &Options,
    profile: &Profile,
    observed: &mut Observed,
    planned: &[i64],
    first_probe_at: i64,
) -> Result<(Schedule, Vec<LoadTiming>)> {
    let mut timeline = Timeline::starting(first_probe_at);
    let mut loads = Vec::new();
    let mut unfinished = Vec::new();
    for (probe, &planned_ms) in plan.probes().iter().zip(planned) {
        let start = timeline.next_start;
        let requested = async move {
            timing::skip_until(start);
            request(session, probe, options, profile).await
        };
        if makes_requests(probe) {
            unfinished.push(Box::pin(requested));
        }
        timeline.finish(planned_ms, None);
    }
    let waited = !unfinished.is_empty();
    for requested in timing::join_all(unfinished).await {
        if let Some(requested) = requested? {
            requested.observe(observed, &mut loads);
        }
    }
    let mut schedule = timeline.schedule(profile.pending_ms.into());
    if waited {
        // The program sends once it has handled the last response.
        let handled = performance_clock::epoch_ms() + 2;
        schedule.send_at = schedule.send_at.max(handled);
    }
    Ok((schedule, loads))
}

/// Makes `probe`'s requests as the iframe would. Returns nothing for probes without requests.
async fn request(
    session: &WidgetSession<'_>,
    probe: &Probe,
    options: &Options,
    profile: &Profile,
) -> Result<Option<Requested>> {
    let (client, iframe) = (session.client, &session.fetched.iframe);
    Ok(Some(match &probe.operation {
        Some(Operation::PrivateToken { fields }) => {
            let url = fields.url(options, &probe.input, &iframe.url)?;
            let started_ms = performance_clock::epoch_ms();
            // The worker calls `r.text()` before posting results. Treat body-read failures
            // like fetch failures because both reject the promise chain.
            let fetched = http::fetch_from_worker(client, iframe, &url, FetchOptions::NoCache);
            let outcome = async {
                let response = fetched.await?;
                let status = response.status();
                let receipt = response.headers().get(private_token::RECEIPT_HEADER);
                anyhow::Ok(private_token::WorkerOutcome::Response {
                    ok: status.is_success(),
                    status: status.as_u16(),
                    receipt: receipt.map(http::header_text),
                    text: response.text().await?,
                })
            }
            .await
            .unwrap_or_else(|error| private_token::WorkerOutcome::Rejected {
                worker_error: error.to_string(),
            });
            Requested::PrivateToken(private_token::Measurement {
                outcome,
                started_ms,
                finished_ms: performance_clock::epoch_ms(),
            })
        }
        Some(Operation::WorkerFetch { .. }) if profile.facts.worker_fetch_rejected => {
            Requested::WorkerFetch(worker_fetch::Measurement::Rejected)
        }
        Some(Operation::HostReachability { fields }) => {
            // CORS rejects a response that does not allow the iframe's origin. The worker rejects
            // redirects, and responses without a successful status.
            let origin = iframe.url.origin().ascii_serialization();
            let mut outcomes = Vec::new();
            for url in &fields.urls {
                let url = Url::parse(url).context("parsing a host reachability URL")?;
                // These hosts have revoked certificates, which browsers refuse. This client checks
                // no revocation, so it would be answered. The attempt tells nothing new, so nothing
                // waits for it.
                let revoked = url
                    .host_str()
                    .is_some_and(|host| host.ends_with(".cloudflarecaptcha.com"));
                if revoked {
                    let client = client.clone();
                    task::spawn(async move { client.refuse(&url).await });
                    outcomes.push(host_reachability::Outcome::Rejected);
                    continue;
                }
                let timer = Timer::start();
                let options = FetchOptions::NoStoreWithoutCredentials;
                let fetched = http::fetch_from_worker(client, iframe, &url, options);
                outcomes.push(match time::timeout(REACHABILITY_TIMEOUT, fetched).await {
                    Ok(Ok(response))
                        if response.status().is_success()
                            && *response.uri() == url.as_str()
                            && response
                                .headers()
                                .get("access-control-allow-origin")
                                .and_then(|allowed| allowed.to_str().ok())
                                .is_some_and(|allowed| allowed == "*" || allowed == origin) =>
                    {
                        host_reachability::Outcome::Answered {
                            elapsed_ms: timer.elapsed_ms() as i64,
                        }
                    }
                    _ => host_reachability::Outcome::Rejected,
                });
            }
            Requested::HostReachability(outcomes)
        }
        Some(Operation::WebSocketEcho { fields }) => {
            Requested::WebSocketEcho(echo_websocket(session, fields, options).await?)
        }
        Some(Operation::WorkerFetch { fields }) => {
            let url = fields.url(options)?;
            let options = FetchOptions::NoStoreWithoutCredentials;
            let fetched = http::fetch_from_worker(client, iframe, &url, options).await;
            Requested::WorkerFetch(match fetched {
                Ok(response) => worker_fetch::Measurement::Response {
                    status: response.status().as_u16(),
                    headers: http::text_headers(response.headers())
                        .map(|(name, value)| (name.to_owned(), value))
                        .collect(),
                },
                Err(_) => worker_fetch::Measurement::Rejected,
            })
        }
        Some(Operation::Image { fields }) => {
            let url = fields.url(options, &probe.input, &iframe.url)?;
            let timer = Timer::start();
            let response = http::fetch_image(client, iframe, &url).await?;
            let waiting_ms = timer.elapsed_ms();
            let ok = response.status().is_success();
            let (body, network) = http::read_encoded(response)
                .await
                .context("reading a challenge image")?;
            let load = timer.phased(url.as_str(), waiting_ms, network.encoded_bytes);
            let measured =
                image::Measurement::loaded(ok.then_some(&body[..]), network.descriptions);
            Requested::Image(measured, load)
        }
        _ => return Ok(None),
    }))
}

/// Builds probe records with scheduled timestamps. Stored answers use `stored` and preserve the
/// browser's field order. Current measurements use the write order recovered from the program.
fn records(
    plan: &ProbePlan,
    facts: &Facts,
    observed: &Observed,
    replay: Option<&Replay<'_>>,
    stored: &replay::Session<'_>,
    schedule: &Schedule,
    engine: Engine,
) -> Result<JsObject> {
    let record = |probe: &Probe| {
        let operation = probe
            .operation
            .as_ref()
            .with_context(|| format!("probe {} matches no known collector", probe.index))?;
        match operation.kind().treatment() {
            Treatment::Replayed => replay
                .context("the fingerprint names no stored answers")?
                .answer(probe, stored, schedule.marks[probe.position()].start),
            Treatment::Computed => {
                let mut fields = operation.collect(facts, observed, engine)?;
                plan.vocabulary()
                    .rewrite_to_session(probe.position(), &mut fields);
                Ok(probe.writes.arrange(fields))
            }
        }
    };
    let mut clock = schedule
        .marks
        .iter()
        .flat_map(|marks| [marks.start, marks.end]);
    plan.collect_records_with(
        |probe| {
            let family = probe
                .operation
                .as_ref()
                .map_or("unknown", |operation| operation.family().as_str());
            record(probe).with_context(|| format!("answering probe {} ({family})", probe.index))
        },
        || {
            clock
                .next()
                .expect("the schedule has one pair of marks per probe")
        },
    )
}

/// Window dimensions and position already reported by the environment audit.
fn window_geometry(
    plan: &ProbePlan,
    replay: Option<&Replay<'_>>,
    payload: &Payload,
) -> BTreeMap<String, f64> {
    let groups = replay
        .and_then(|replay| replay.audit_groups(plan, payload))
        .into_iter()
        .flatten();
    let mut geometry = BTreeMap::new();
    for (value, names) in groups {
        let (Ok(value), Some(names)) = (value.parse::<f64>(), names.as_array()) else {
            continue;
        };
        if !value.is_finite() {
            continue;
        }
        for name in ["outerWidth", "outerHeight", "screenX", "screenY"] {
            if names.iter().any(|item| item.as_str() == Some(name)) {
                geometry.insert(name.into(), value);
            }
        }
    }
    geometry
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_profile_duration_overrides_the_default_for_its_family() {
        let plan: ProbePlan = js::from_value(json!({
            "record_fields":{"counter":"counter", "token":"token", "input":"input",
                "status":"status", "message":"message", "started":"started",
                "finished":"finished", "duration":"duration"},
            "payload":{"template":{"fields":{}}, "published":[], "footer":{}, "pending":null},
            "probes": [
                {"index":1, "token":"t", "input":null, "operation":{"kind":"empty"}, "features":[]},
                {"index":2, "token":"t", "input":null, "operation":null, "features":[]},
            ],
        }))
        .unwrap();
        let observed = Observed::default();
        let mut configured = BTreeMap::new();
        assert_eq!(durations(&plan, &configured, &observed, None), [2, 2]);
        configured.insert("empty".into(), 7);
        assert_eq!(durations(&plan, &configured, &observed, None), [7, 2]);
    }
}
