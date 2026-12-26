//! Runs the returned worker's timed SHA-256 nonce search using recovered checkbox proof
//! settings.

use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, anyhow};
use serde::{Deserialize, Serialize};
use sha2::Sha256;

use super::worker_timing::Samples;
use crate::js::{JsObject, JsValue, Options};

/// Search input: nonce prefix and counter, plus a suffix included in the digest.
#[derive(Debug)]
pub struct Challenge {
    pub prefix: String,
    pub suffix: String,
}

/// First nonce achieving the best leading-zero score, with the total digest count.
#[derive(Debug, Default)]
pub struct Answer {
    /// Includes the session prefix, as in the worker's response.
    pub nonce: String,
    pub hashes: u64,
    pub leading_zeros: u32,
}

fn leading_zeros(digest: &[u8]) -> u32 {
    let zero_bytes = digest.iter().take_while(|&&byte| byte == 0).count();
    zero_bytes as u32 * 8
        + digest
            .get(zero_bytes)
            .map_or(0, |byte| byte.leading_zeros())
}

impl Challenge {
    /// Runs one worker, which computes `hashes` digests from the nonce `start`.
    fn search_from(&self, start: u32, hashes: u64) -> Answer {
        use sha2::Digest;

        let mut answer = Answer::default();
        for next in u64::from(start)..u64::from(start) + hashes {
            let nonce = format!("{}{next}", self.prefix);
            let digest = Sha256::new()
                .chain_update(nonce.as_bytes())
                .chain_update(self.suffix.as_bytes())
                .finalize();
            let zeros = leading_zeros(&digest);
            // The JS worker starts its best score at -1 and retains the first
            // nonce on ties. All real digest scores are nonnegative.
            if answer.hashes == 0 || zeros > answer.leading_zeros {
                answer.nonce = nonce;
                answer.leading_zeros = zeros;
            }
            answer.hashes += 1;
        }
        answer
    }

    /// Runs workers with independent budgets and incrementing nonces, and returns the best answer
    /// with the time a browser would have taken. Each worker computes as many digests as a
    /// browser's does within `budget`, only faster. On equal scores, the first worker wins.
    pub fn search(
        &self,
        starts: &[u32],
        budget: Duration,
        costs: &WorkerCosts,
    ) -> Result<(Answer, Duration)> {
        // The workers are created together, so they share one start-up delay.
        let startup =
            Samples::try_new(&costs.startup_ms, 1000.0, "proof worker startup")?.pick()?;
        let digest = Samples::try_new(&costs.digest_us, 1e6, "proof digest round trip")?;
        let digests: Vec<Duration> = starts
            .iter()
            .map(|_| digest.pick())
            .collect::<Result<_>>()?;
        let answers: Vec<Answer> = thread::scope(|scope| {
            let workers: Vec<_> = starts
                .iter()
                .zip(&digests)
                .map(|(&start, &digest)| {
                    scope.spawn(move || self.search_from(start, hashes(budget, digest)))
                })
                .collect();
            workers
                .into_iter()
                .map(|worker| worker.join().map_err(|_| anyhow!("a proof worker failed")))
                .collect::<Result<_>>()
        })?;
        let total = answers.iter().map(|answer| answer.hashes).sum();
        let best = answers
            .into_iter()
            .reduce(|best, answer| {
                if answer.leading_zeros > best.leading_zeros {
                    answer
                } else {
                    best
                }
            })
            .context("proof workers produced no answer")?;
        // A worker stops after the digest that uses up its budget.
        let last = digests.into_iter().max().unwrap_or_default();
        let took = startup
            .checked_add(budget)
            .and_then(|took| took.checked_add(last))
            .context("the proof's duration is out of range")?;
        Ok((
            Answer {
                hashes: total,
                ..best
            },
            took,
        ))
    }
}

/// How many digests a worker computes that checks its `budget` after each, one taking `digest`.
fn hashes(budget: Duration, digest: Duration) -> u64 {
    if digest.is_zero() {
        return 1;
    }
    (budget.as_secs_f64() / digest.as_secs_f64())
        .ceil()
        .max(1.0) as u64
}

/// Measured proof-worker timing samples: delay from worker creation to budget start, and
/// average digest round-trip time calculated as budget divided by hash count. Each run chooses
/// a sample to reflect variation in machine load.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct WorkerCosts {
    pub startup_ms: Vec<f64>,
    pub digest_us: Vec<f64>,
}

/// Worker count: `min(32, max(1, ceil(hardwareConcurrency * .75 || 6)))`.
fn workers(hardware_concurrency: f64) -> usize {
    let mut scaled = hardware_concurrency * 0.75;
    if scaled == 0.0 || scaled.is_nan() {
        scaled = 6.0;
    }
    scaled.ceil().clamp(1.0, 32.0) as usize
}

/// Fields assigned by the proof's success callback, separate from the ordinary worker's message
/// keys.
#[derive(Debug, Deserialize, Serialize)]
pub struct ProofFields {
    pub nonce: String,
    pub hashes: String,
    pub workers: String,
    pub elapsed: String,
    pub finished: String,
    pub requested_workers: String,
}

impl ProofFields {
    /// Builds success callback fields from `answer`, found using `workers` workers.
    #[must_use]
    pub fn finish(
        &self,
        answer: &Answer,
        workers: usize,
        elapsed_ms: f64,
        finished_ms: i64,
    ) -> JsObject {
        JsObject::from_iter([
            (self.requested_workers.clone(), JsValue::from(workers)),
            (self.nonce.clone(), JsValue::String(answer.nonce.clone())),
            (self.hashes.clone(), JsValue::from(answer.hashes)),
            (self.workers.clone(), JsValue::from(workers)),
            (self.elapsed.clone(), JsValue::from(elapsed_ms)),
            (self.finished.clone(), JsValue::from(finished_ms)),
        ])
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Proof {
    pub budget_ms: f64,
    pub suffix: String,
    pub prefix_option: String,
    pub iteration: u64,
}

impl Proof {
    /// Builds search input from `options` for a proof starting at `now_ms`.
    pub fn challenge(&self, options: &Options, now_ms: i64) -> Result<Challenge> {
        let prefix = options
            .get(&self.prefix_option)
            .and_then(JsValue::as_str)
            .context("proof prefix option is missing or not a string")?;
        Ok(Challenge {
            prefix: format!("{prefix}|{now_ms}|{}|", self.iteration),
            suffix: self.suffix.clone(),
        })
    }

    /// Runs the bounded worker search from fresh random nonces. Reports the actual number of
    /// hashes computed.
    pub fn search(
        &self,
        options: &Options,
        started_ms: i64,
        hardware_concurrency: f64,
        costs: &WorkerCosts,
    ) -> Result<ProofSearch> {
        let count = workers(hardware_concurrency);
        let mut random: Vec<u8> = vec![0; count * 4];
        getrandom::fill(&mut random).context("selecting proof starting nonces")?;
        let (chunks, _) = random.as_chunks::<4>();
        let starts: Vec<u32> = chunks
            .iter()
            .map(|bytes| u32::from_le_bytes(*bytes) % 10_000)
            .collect();
        let budget = Duration::try_from_secs_f64(self.budget_ms / 1000.0)
            .context("proof time budget is out of range")?;
        let (answer, took) = self
            .challenge(options, started_ms)?
            .search(&starts, budget, costs)?;
        Ok(ProofSearch {
            answer,
            workers: count,
            took,
        })
    }
}

pub struct ProofSearch {
    pub answer: Answer,
    pub workers: usize,
    /// How long a browser's workers would have taken, which is longer than these did.
    pub took: Duration,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js::{self, json};

    /// Checks that the workers compute as many digests as a browser's would, and report the time
    /// it would take: the start-up, then the budget.
    #[test]
    fn workers_hash_as_much_as_a_browser_in_its_time() {
        let costs = WorkerCosts {
            startup_ms: vec![15.0],
            digest_us: vec![100.0],
        };
        let challenge = Challenge {
            prefix: "ray|1|0|".into(),
            suffix: "suffix".into(),
        };
        let (answer, took) = challenge
            .search(&[1, 2, 3], Duration::from_millis(20), &costs)
            .unwrap();
        assert_eq!(took, Duration::from_micros(15_000 + 20_000 + 100));
        assert_eq!(answer.hashes, 3 * 200);
        assert!(answer.nonce.starts_with("ray|1|0|"));
        // The score is the nonce's own.
        use sha2::Digest;
        let digest = Sha256::digest(format!("{}suffix", answer.nonce));
        assert_eq!(leading_zeros(&digest), answer.leading_zeros);
    }

    #[test]
    fn search_prefixes_nonces_with_the_session_ray_and_start_time() {
        let proof: Proof = js::from_value(json!({"budget_ms": 0, "suffix": "suffix",
            "prefix_option": "ray", "iteration": 2}))
        .unwrap();
        let options: Options = js::from_value(json!({"ray": "current-ray"})).unwrap();
        let challenge = proof.challenge(&options, 1_791_415_784_000).unwrap();
        assert_eq!(challenge.prefix, "current-ray|1791415784000|2|");
        assert_eq!(challenge.suffix, "suffix");
        assert!(proof.challenge(&Options::new(), 0).is_err());
        assert!(
            proof
                .challenge(&js::from_value(json!({"ray": 42})).unwrap(), 0)
                .is_err()
        );
        let free = WorkerCosts {
            startup_ms: vec![0.0],
            digest_us: vec![0.0],
        };
        let ProofSearch {
            answer, workers, ..
        } = proof.search(&options, 123, 4.0, &free).unwrap();
        assert_eq!(workers, 3, "ceil(4 * .75)");
        assert_eq!(
            answer.hashes, 3,
            "a zero budget still hashes once per worker"
        );
        assert!(answer.nonce.starts_with("current-ray|123|2|"));
    }
}
