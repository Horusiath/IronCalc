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

/// Shrunk scripts of past failures, replayed as they were printed.
#[test]
fn replay_pinned() {
    use ops::{Op, Step};
    let local = |peer, op| Step::Local { peer, op };
    let scripts = [
        // A delete left a cell holding only the default style, which hid its column's style.
        vec![
            local(
                1,
                Op::SetInput {
                    sheet: 0,
                    row: 12,
                    col: 2,
                    text: "=A1".to_string(),
                },
            ),
            local(
                1,
                Op::InsertRows {
                    sheet: 0,
                    row: 8,
                    count: 1,
                },
            ),
            local(1, Op::Undo),
            local(
                0,
                Op::SetInput {
                    sheet: 0,
                    row: 3,
                    col: 4,
                    text: "=C9&\" \"&$D2".to_string(),
                },
            ),
            local(
                0,
                Op::DeleteCols {
                    sheet: 0,
                    col: 1,
                    count: 3,
                },
            ),
            local(
                1,
                Op::DeleteRows {
                    sheet: 0,
                    row: 1,
                    count: 1,
                },
            ),
            local(0, Op::Undo),
            local(
                1,
                Op::SetStyle {
                    sheet: 0,
                    row: 10,
                    col: 1,
                    width: 2,
                    height: 3,
                    path: "num_fmt",
                    value: "0.00%",
                },
            ),
            local(1, Op::Undo),
            local(
                0,
                Op::DeleteCols {
                    sheet: 0,
                    col: 1,
                    count: 1,
                },
            ),
            local(
                0,
                Op::SetStyle {
                    sheet: 0,
                    row: 1,
                    col: 1,
                    width: 1,
                    height: 1048576,
                    path: "num_fmt",
                    value: "0.00%",
                },
            ),
        ],
        // A row style undone on a concurrently deleted row left an all-default row record.
        vec![
            local(
                0,
                Op::SetInput {
                    sheet: 0,
                    row: 7,
                    col: 5,
                    text: "=AND(A5>0,F$2<10)".to_string(),
                },
            ),
            local(
                1,
                Op::InsertRows {
                    sheet: 0,
                    row: 4,
                    count: 1,
                },
            ),
            local(
                0,
                Op::DeleteRows {
                    sheet: 0,
                    row: 5,
                    count: 1,
                },
            ),
            local(
                1,
                Op::SetInput {
                    sheet: 0,
                    row: 11,
                    col: 5,
                    text: "hello".to_string(),
                },
            ),
            local(
                1,
                Op::InsertRows {
                    sheet: 0,
                    row: 3,
                    count: 3,
                },
            ),
            local(
                1,
                Op::InsertRows {
                    sheet: 0,
                    row: 4,
                    count: 3,
                },
            ),
            local(
                1,
                Op::SetStyle {
                    sheet: 0,
                    row: 12,
                    col: 1,
                    width: 16384,
                    height: 1,
                    path: "fill.fg_color",
                    value: "#FFFF00",
                },
            ),
            local(1, Op::Undo),
        ],
        // A value tombstone newer than a row delete kept a cell with no style of its own.
        vec![
            local(1, Op::AddSheet),
            local(
                1,
                Op::SetStyle {
                    sheet: 1,
                    row: 4,
                    col: 3,
                    width: 3,
                    height: 1,
                    path: "fill.fg_color",
                    value: "#FFFF00",
                },
            ),
            local(
                1,
                Op::SetStyle {
                    sheet: 1,
                    row: 1,
                    col: 3,
                    width: 1,
                    height: 1048576,
                    path: "num_fmt",
                    value: "0.00%",
                },
            ),
            local(
                1,
                Op::DeleteRows {
                    sheet: 1,
                    row: 2,
                    count: 1,
                },
            ),
            local(
                0,
                Op::SetInput {
                    sheet: 0,
                    row: 10,
                    col: 2,
                    text: "-0.75".to_string(),
                },
            ),
            local(
                1,
                Op::SetInput {
                    sheet: 1,
                    row: 3,
                    col: 3,
                    text: "=IF(D$12>2,\"big\",C6)".to_string(),
                },
            ),
            Step::Sync { from: 1, to: 0 },
            local(
                0,
                Op::DeleteRows {
                    sheet: 1,
                    row: 3,
                    count: 3,
                },
            ),
            local(1, Op::Undo),
        ],
        // Rows appended at the live tail but before a deleted range corner did not re-lower it.
        vec![
            local(
                0,
                Op::SetInput {
                    sheet: 0,
                    row: 7,
                    col: 1,
                    text: "=SUM(C$6:$C11)".to_string(),
                },
            ),
            Step::Sync { from: 0, to: 1 },
            local(
                1,
                Op::DeleteRows {
                    sheet: 0,
                    row: 10,
                    count: 3,
                },
            ),
            local(
                0,
                Op::InsertRows {
                    sheet: 0,
                    row: 11,
                    count: 3,
                },
            ),
        ],
        // The same on columns: an appended column sorting before a deleted range corner.
        vec![
            local(1, Op::AddSheet),
            Step::Sync { from: 1, to: 0 },
            local(
                0,
                Op::SetInput {
                    sheet: 1,
                    row: 2,
                    col: 5,
                    text: "=SUM(E$6:$F6)".to_string(),
                },
            ),
            local(
                0,
                Op::DeleteCols {
                    sheet: 1,
                    col: 6,
                    count: 3,
                },
            ),
            local(
                1,
                Op::InsertCols {
                    sheet: 1,
                    col: 6,
                    count: 1,
                },
            ),
        ],
    ];
    let cfg = FuzzConfig {
        check_on_every_sync: true,
        ..FuzzConfig::default()
    };
    for script in &scripts {
        harness::run_script(script, &cfg);
    }
}
