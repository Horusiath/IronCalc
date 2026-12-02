//! What one fuzz run does, and the environment overrides that widen or pin the default sweep.

use std::ops::Range;
use std::str::FromStr;

use super::ops::OpWeights;

#[derive(Debug, Clone)]
pub(crate) struct FuzzConfig {
    pub seed: u64,
    /// Local ops in the script; syncs are extra.
    pub steps: usize,
    pub peers: usize,
    /// Per local step, the chance of a full exchange first: 0.0 partitions the peers until the
    /// end, 1.0 runs them in lockstep.
    pub sync_chance: f64,
    pub max_rows: i32,
    pub max_cols: i32,
    pub max_sheets: usize,
    pub weights: OpWeights,
    /// Compare the peers after every exchange that left nothing in flight, not only at the end.
    pub check_on_every_sync: bool,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        FuzzConfig {
            seed: 0,
            steps: 300,
            peers: 2,
            sync_chance: 0.3,
            max_rows: 12,
            max_cols: 6,
            max_sheets: 3,
            weights: OpWeights::default(),
            check_on_every_sync: false,
        }
    }
}

fn env<T: FromStr>(name: &str) -> Option<T> {
    let value = std::env::var(name).ok()?;
    match value.parse() {
        Ok(v) => Some(v),
        Err(_) => panic!("{name}={value} does not parse"),
    }
}

/// The configs a sweep runs: `seeds` × `syncs` at `steps` each, unless the environment narrows or
/// widens it. `COLLAB_FUZZ_SEED` is the first seed and `COLLAB_FUZZ_CASES` how many consecutive
/// seeds follow it (one when only the seed is given, to replay a failure); `COLLAB_FUZZ_STEPS` and
/// `COLLAB_FUZZ_SYNC` replace the length and the sync chances.
pub(crate) fn from_env(seeds: Range<u64>, steps: usize, syncs: &[f64]) -> Vec<FuzzConfig> {
    let first = env::<u64>("COLLAB_FUZZ_SEED");
    let cases = env::<u64>("COLLAB_FUZZ_CASES");
    let seeds = match (first, cases) {
        (Some(s), c) => s..s + c.unwrap_or(1),
        (None, Some(c)) => seeds.start..seeds.start + c,
        (None, None) => seeds,
    };
    let steps = env("COLLAB_FUZZ_STEPS").unwrap_or(steps);
    let syncs = match env::<f64>("COLLAB_FUZZ_SYNC") {
        Some(s) => vec![s],
        None => syncs.to_vec(),
    };
    let mut configs = Vec::new();
    for seed in seeds {
        for &sync_chance in &syncs {
            configs.push(FuzzConfig {
                seed,
                steps,
                sync_chance,
                ..FuzzConfig::default()
            });
        }
    }
    configs
}
