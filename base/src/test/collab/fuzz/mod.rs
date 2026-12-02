#![allow(clippy::unwrap_used)]

pub(crate) mod config;
pub(crate) mod harness;
pub(crate) mod ops;

use config::{from_env, FuzzConfig};
use harness::run;

/// The CI sweep: a few seeds at each sync regime, sized to stay near 5 s in a debug build (lockstep
/// costs ~3 ms a step there). The environment overrides it to replay a failure or to widen it
/// locally (see [`from_env`]).
#[test]
fn fixed_seeds() {
    for cfg in from_env(0..8, 150, &[0.0, 0.3, 1.0]) {
        run(&cfg);
    }
}

/// Longer scripts and many more seeds, comparing after every quiet exchange too, so a divergence
/// is caught near the step that caused it. Best run with `--release`.
#[test]
#[ignore = "long sweep, run with --ignored"]
fn long_sweep() {
    for cfg in from_env(0..200, 1000, &[0.0, 0.3, 1.0]) {
        run(&FuzzConfig {
            check_on_every_sync: true,
            ..cfg
        });
    }
}
