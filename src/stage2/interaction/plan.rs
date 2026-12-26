//! Recovers the checkbox program's plan and assembles its payload.

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};
use oxc::syntax::operator::BinaryOperator;
use serde::{Deserialize, Serialize};

use super::{click, diagnostics, initialization, ui};
use crate::candidates;
use crate::challenge::wire::Results;
use crate::js::{JsObject, JsValue, Payload, json};
use crate::listing::Index;
use crate::listing::query::Store;
use crate::stage2::payload::{
    self, Document, Environment, Layout, RecordTemplate, Recovered, State,
};
use crate::stage2::proof::{Proof, ProofFields};
use crate::stage2::queries;
use crate::stage2::records::{ArrangedFields, COMPLETED_STATUS, Completion};
use crate::vm::{Constant, Effect, Listing, Term};

/// Recovered checkbox record fields and rules for filling them.
#[derive(Debug, Deserialize, Serialize)]
pub struct Plan {
    /// Payload field holding the number of earlier records.
    pub counter: String,
    /// How long the click handler waits before launching the proof.
    pub click_delay_ms: u64,
    pub record: RecordTemplate,
    pub payload: Layout,
    pub proof: Proof,
    pub click: click::Plan,
    pub ui: ui::Plan,
    pub diagnostics: diagnostics::Plan,
    pub initialization: initialization::Plan,
    pub proof_fields: ProofFields,
    pub envelope: Completion,
    /// How the program writes the record, if it does so itself.
    #[serde(skip)]
    pub results: Option<Results>,
}

impl Plan {
    /// Appends the checkbox record built from measured `fields`, preserving earlier records.
    pub fn append_record(
        &self,
        input: &Payload,
        fields: JsObject,
        started_ms: i64,
        finished_ms: i64,
    ) -> Result<Payload> {
        let counter = input
            .get(&self.counter)
            .and_then(JsValue::as_u64)
            .context("checkbox program input has no integer record counter")?
            + 1;
        ensure!(
            !input.contains_key(&counter.to_string()),
            "checkbox program would overwrite an existing record"
        );
        let created = [
            (self.record.token_field.clone(), json!(self.record.token)),
            (self.record.input_field.clone(), self.record.input.clone()),
        ];
        // The record's own start mark is removed before it is sent.
        let record = self.envelope.complete(
            created,
            ArrangedFields {
                early: fields,
                ..ArrangedFields::default()
            },
            &[self.record.started_field.as_str()],
            started_ms,
            finished_ms,
        )?;
        let mut payload = input.clone();
        payload.insert(self.counter.clone(), JsValue::from(counter));
        payload.insert(counter.to_string(), JsValue::Object(record));
        Ok(payload)
    }

    /// Refreshes fields published before the sender call from this program's layout, keeping
    /// earlier records. Both steps read the payload as it was before either writes.
    pub fn finish_payload(
        &self,
        mut payload: Payload,
        environment: Environment<'_>,
        document: &Document,
    ) -> Result<Payload> {
        let state = State {
            environment,
            input: &payload,
        };
        let mut writes = self.payload.publication(&state, document)?;
        // Click completion resumes the sender without the pending-probe callback, preserving
        // the earlier wait duration.
        writes.extend(self.payload.footer(&state, None)?);
        payload.extend(writes);
        Ok(payload)
    }
}

/// Analyzes a returned checkbox program's listing.
pub fn recover(listing: &Listing) -> Result<Plan> {
    ensure!(
        listing.failures.is_empty(),
        "checkbox program has undecoded instructions"
    );
    let index = Index::new(listing);
    let strings = index.strings();
    ensure!(
        strings.values().any(|text| *text == "click"),
        "program is not a checkbox program"
    );
    let Recovered {
        pool,
        counter,
        layout: payload,
        record,
        literals,
    } = payload::recover_unique(&index, "checkbox program")?;
    let (&config_pc, config) = strings
        .iter()
        .find(|(_, text)| text.starts_with("var ") && text.ends_with(':'))
        .context("checkbox program has no proof worker configuration")?;
    let proof = proof(&index, pool, config_pc, config)?;
    let envelope = envelope(&index, &record)?;
    let click = click::recover(&index)?;
    let diagnostics = diagnostics::recover(&index)?;
    let proof_fields = proof_fields(&index, config_pc)?;
    let initialization = initialization::recover(
        &index,
        &literals,
        &diagnostics,
        &proof_fields,
        &click.output,
    )?;
    Ok(Plan {
        results: Results::recover(index.listing())
            .context("reading the layout of the checkbox record")?,
        counter,
        click_delay_ms: click_delay(&index, &diagnostics.stack)?,
        record,
        payload,
        proof,
        click,
        ui: ui::recover(&index)?,
        diagnostics,
        initialization,
        proof_fields,
        envelope,
    })
}

/// The click handler schedules the proof launcher after its diagnostic writes.
fn click_delay(index: &Index<'_>, stack_field: &str) -> Result<u64> {
    let store = index
        .stores()
        .iter()
        .find(|store| store.key == stack_field)
        .context("click handler has no stack write")?;
    let mut delays = BTreeSet::new();
    for (pc, effect) in index.effects_in(store.pc..index.function_at(store.pc).end) {
        effect.visit_terms(&mut |term| {
            if let Term::Call {
                callee, arguments, ..
            } = term
                && index.method(pc, callee).as_deref() == Some("setTimeout")
                && let Some((_, Term::Const(Constant::Number(delay)))) = arguments
                    .get(1)
                    .and_then(|argument| index.dereference(pc, argument))
                && delay >= 0.0
                && delay < u64::MAX as f64
                && delay.fract() == 0.0
            {
                delays.insert(delay as u64);
            }
        });
    }
    candidates::exactly_one(delays, "click handler proof delay")
}

/// The checkbox program record's status, message and clock fields.
fn envelope(index: &Index<'_>, record: &RecordTemplate) -> Result<Completion> {
    let stores = index.stores();
    // The status is followed by an empty message.
    let message_after = |status: &Store| {
        let next = stores.iter().find(|store| {
            store.pc >= status.pc && store.object == status.object && store.key != status.key
        })?;
        (index.text(next.pc, &next.value).as_deref() == Some("")).then_some(next)
    };
    // Look for field names throughout the program; they are not limited to the header.
    let status = candidates::exactly_one(
        stores.iter().filter(|store| {
            let value = index.dereference(store.pc, &store.value);
            matches!(value, Some((_, Term::Const(Constant::Number(status))))
                if status == f64::from(COMPLETED_STATUS))
                && message_after(store).is_some()
        }),
        "completed status write",
    )?;
    let message = message_after(status).context("checkbox program has no completion message")?;
    // The record's own start mark is cleared after its clock marks are written.
    let removed = stores
        .iter()
        .find(|store| {
            store.key == record.started_field
                && matches!(
                    index.dereference(store.pc, &store.value),
                    Some((_, Term::Const(Constant::Undefined)))
                )
        })
        .context("checkbox program does not remove its initial clock mark")?;
    let epilogue = index.entry_at_or_before(removed.pc).unwrap_or(0)..removed.pc;
    let marked: Vec<&Store> = stores
        .iter()
        .filter(|store| store.object == removed.object && epilogue.contains(&store.pc))
        .collect();
    let [started, finished, duration] = queries::clock_marks(index, &marked)?;
    Ok(Completion {
        status: status.key.clone(),
        message: message.key.clone(),
        started: started.key.clone(),
        finished: finished.key.clone(),
        duration: duration.key.clone(),
    })
}

/// The fields the proof's success callback assigns.
fn proof_fields(index: &Index<'_>, config_pc: u32) -> Result<ProofFields> {
    let stores = index.stores();
    // The error callback writes a fixed diagnostic into the same field that
    // the success callback fills with the winning nonce.
    let failure = stores
        .iter()
        .find(|store| {
            index.text(store.pc, &store.value).as_deref()
                == Some("the force is not strong with this one")
        })
        .context("proof failure callback not found")?;
    let success = stores
        .iter()
        .find(|store| store.pc < failure.pc && store.key == failure.key)
        .context("proof success callback not found")?;
    let callback = index
        .function_range(success.pc)
        .context("proof callback has no function entry or end")?;
    let (mut hashes, mut workers, mut elapsed, mut finished) = (None, None, None, None);
    let fields: Vec<_> = stores
        .iter()
        .filter(|store| callback.contains(&store.pc) && store.object == success.object)
        .collect();
    ensure!(
        fields.len() == 5,
        "proof callback does not have five record writes"
    );
    for store in fields {
        if store.key == success.key {
            continue;
        }
        let Term::Reg(register) = &store.value else {
            bail!("proof result is not register-held");
        };
        let (_, value) = index
            .assignment(store.pc, *register)
            .context("proof result has no assignment")?;
        let destination = match value {
            Term::Cell(_) => &mut hashes,
            Term::Reg(_) => &mut workers,
            Term::Binary(BinaryOperator::Subtraction, _, _) => &mut elapsed,
            _ if index.is_date_now(store.pc, &store.value) => &mut finished,
            _ => bail!("unrecognized proof callback write {}", store.key),
        };
        ensure!(
            destination.replace(store.key.clone()).is_none(),
            "ambiguous proof callback projection"
        );
    }
    let before = index
        .entry_at_or_before(config_pc)
        .context("proof has no worker setup function")?;
    let requested = stores
        .iter()
        .filter(|store| (before..config_pc).contains(&store.pc))
        .filter(|store| {
            let value = index.dereference(store.pc, &store.value);
            matches!(value, Some((pc, Term::Call { callee, .. }))
                if index.method(pc, &callee).as_deref() == Some("min"))
        });
    let requested = candidates::exactly_one(requested, "requested worker count projection")?;
    // Require worker-setup structure to distinguish this call from an unrelated numeric
    // `min()`.
    let mut reads_concurrency = false;
    for (_, effect) in index.effects_in(before..config_pc) {
        effect.visit_terms(&mut |term| {
            reads_concurrency |=
                matches!(term, Term::Get(_, key) if key.string() == Some("hardwareConcurrency"));
        });
    }
    ensure!(
        reads_concurrency,
        "proof worker count does not read hardware concurrency"
    );
    Ok(ProofFields {
        nonce: success.key.clone(),
        hashes: hashes.context("proof has no hash count projection")?,
        workers: workers.context("proof has no completed worker count projection")?,
        elapsed: elapsed.context("proof has no elapsed projection")?,
        finished: finished.context("proof has no completion time projection")?,
        requested_workers: requested.key.clone(),
    })
}

/// Reads the worker's settings from the declaration the program writes before the worker's source:
/// `var <name>={<budget>:100,<prefix>:'<option>|<now>|<iteration>|',<suffix>:'...'};`, joined from
/// literals and computed values. `config` is its first part, up to the budget.
fn proof(index: &Index<'_>, pool: &str, config_pc: u32, config: &str) -> Result<Proof> {
    let function = index.function_at(config_pc);
    // The program joins the parts step by step; the last sum has all of them.
    let parts = index
        .effects_in(config_pc..function.end)
        .filter_map(|(pc, effect)| match effect {
            Effect::Set(_, value @ Term::Binary(BinaryOperator::Addition, _, _)) => {
                Some(queries::summands(index, pc, value))
            }
            _ => None,
        })
        .filter(|parts| {
            let first = parts.first();
            first.is_some_and(|(pc, term)| index.text(*pc, term).as_deref() == Some(config))
        })
        .max_by_key(Vec::len)
        .context("the proof configuration is never joined")?;
    let literal = |(pc, term): &(u32, Term)| queries::literal(index, pool, *pc, term);
    // A quoted member starts with `',<name>:'`.
    let opens = |part: &(u32, Term)| {
        literal(part).is_some_and(|text| {
            text.as_str()
                .is_some_and(|text| text.starts_with("',") && text.ends_with(":'"))
        })
    };
    let quoted: Vec<&[(u32, Term)]> = {
        let mut starts: Vec<usize> = (0..parts.len()).filter(|at| opens(&parts[*at])).collect();
        // The first member is a number, so its successor starts with `,` alone.
        let second = parts.iter().position(|part| {
            literal(part).is_some_and(|text| {
                text.as_str()
                    .is_some_and(|text| text.starts_with(',') && text.ends_with(":'"))
            })
        });
        starts.splice(0..0, second);
        let ends = starts.iter().skip(1).copied().chain([parts.len()]);
        starts
            .iter()
            .zip(ends)
            .map(|(start, end)| &parts[start + 1..end])
            .collect()
    };
    let budget_ms = parts
        .get(1)
        .and_then(literal)
        .and_then(|budget| budget.as_f64())
        .context("the proof budget is not a number")?;
    ensure!(
        budget_ms.is_finite() && budget_ms >= 0.0,
        "invalid proof time budget"
    );
    let prefix_of = |member: &&[(u32, Term)]| {
        let (pc, term) = member.first()?;
        let option = queries::option_read(index, *pc, term)?;
        let [bar, clock, second, iteration, third, ..] = &member[1..] else {
            return None;
        };
        let bars = [bar, second, third].into_iter();
        (bars.filter_map(literal).filter(|text| text == "|").count() == 3
            && index.is_date_now(clock.0, &clock.1))
        .then_some((option, literal(iteration)?.as_u64()?))
    };
    let (prefix_option, iteration) =
        candidates::exactly_one(quoted.iter().filter_map(prefix_of), "proof prefix")?;
    let suffixes = quoted
        .iter()
        .filter(|member| prefix_of(member).is_none())
        .filter_map(|member| literal(member.first()?)?.as_str().map(str::to_owned));
    let suffix = candidates::exactly_one(suffixes, "proof suffix")?;
    Ok(Proof {
        budget_ms,
        suffix,
        prefix_option,
        iteration,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js;
    use crate::js::{Options, Window};

    fn fixture() -> Plan {
        js::from_value(json!({
            "counter": "count",
            "click_delay_ms": 250,
            "record": {"token_field": "token", "token": "new-session-token",
                "input_field": "input", "input": "new-input-token",
                "started_field": "temporary_start"},
            "payload": {"template": {"fields": {}}, "published": [], "footer": {},
                "pending": null},
            "proof": {"budget_ms": 0, "suffix": "", "prefix_option": "", "iteration": 0},
            "click": {"output": "click", "fields": {}},
            "ui": {"output": "ui"},
            "diagnostics": {"stack": "", "construct": 0, "guarded": false, "console": "",
                "stack_untouched": "", "stack_touched": "", "programmatic": ""},
            "initialization": {"literals": {}, "setup": "", "ready": "", "proof_started": ""},
            "proof_fields": {"nonce": "", "hashes": "", "workers": "", "elapsed": "",
                "finished": "", "requested_workers": ""},
            "envelope": {"status": "status", "message": "message", "started": "start",
                "finished": "end", "duration": "duration"},
        }))
        .unwrap()
    }

    #[test]
    fn checkbox_program_appends_its_record_after_previous_ones() {
        let plan = fixture();
        let input: Payload =
            js::from_value(json!({"count": 1, "1": {"previous": true}, "session": "kept"}))
                .unwrap();
        let mut fields = JsObject::from_iter([("click".to_owned(), json!({}))]);
        let payload = plan.append_record(&input, fields.clone(), 100, 98).unwrap();
        // The record's own start mark is not sent.
        assert_eq!(
            JsValue::from(payload),
            json!({"count": 2, "1": {"previous": true}, "session": "kept", "2": {
                "token": "new-session-token", "input": "new-input-token", "status": 3,
                "message": "", "click": {}, "start": 100, "end": 98, "duration": -2}})
        );
        fields.insert("token".into(), json!("stale-token"));
        assert!(plan.append_record(&input, fields, 100, 98).is_err());
    }

    #[test]
    fn checkbox_program_refreshes_footer_and_omits_undefined_writes() {
        let missing = json!({"kind": "read", "scope": "window", "path": ["missing"]});
        let mut plan = fixture();
        plan.payload = js::from_value(json!({"template": {"fields": {}}, "pending": "pending",
            "published": [["stale_published", missing],
                ["resources", {"kind": "read", "scope": "options", "path": ["resources"]}]],
            "footer": {"session": {"kind": "literal", "value": "new-token"},
                "stale_footer": missing}}))
        .unwrap();
        let input: Payload = js::from_value(json!({"count":2, "1":{"previous":true},
            "2":{"new":true}, "session":"old-token", "stale_footer":true, "stale_published":true,
            "resources":["previous-resource"], "pending":15}))
        .unwrap();
        let options: Options = js::from_value(json!({"resources":[]})).unwrap();
        let empty = Window::new();
        let environment = Environment {
            options: &options,
            window: &empty,
            calls: &empty,
        };
        let mut result = plan
            .finish_payload(input, environment, &Document::default())
            .unwrap();
        // The stale fields are assigned `undefined`, which serialization leaves out.
        result.retain(|_, value| !value.is_undefined());
        assert_eq!(
            JsValue::from(result),
            json!({"count": 2, "1": {"previous": true}, "2": {"new": true},
                "session": "new-token", "resources": ["previous-resource"], "pending": 15})
        );
    }
}
