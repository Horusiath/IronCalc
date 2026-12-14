use std::collections::BTreeSet;
use std::fmt::Debug;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::collab::log::Commit;
use crate::collab::model::{ColSpan, CollabModel, Stable};
use crate::expressions::types::Area;
use crate::types::{Col, Row, Style, Workbook, Worksheet};
use crate::UserModel;
use rand::{RngExt, SeedableRng};

use super::config::FuzzConfig;
use super::ops::{next_op, Op, Rng, Step};

struct Peers {
    models: Vec<UserModel<'static, Stable>>,
    /// `outbox[from][to]`: batches `from` flushed that `to` has not received yet.
    outbox: Vec<Vec<Vec<Vec<u8>>>>,
    /// Every batch peer 0 holds, in the order it got them: its own as flushed, the others' as
    /// delivered. The fresh-replay oracle is fed exactly this.
    log0: Vec<Vec<u8>>,
}

impl Peers {
    /// `n` peers with sessions `1..=n`, all holding the one sheet peer 0 created.
    fn new(n: usize) -> Result<Self, String> {
        let models = (1..=n as u32)
            .map(|session| UserModel::<Stable>::from_model(CollabModel::new(session)))
            .collect();
        let mut peers = Peers {
            models,
            outbox: vec![vec![Vec::new(); n]; n],
            log0: Vec::new(),
        };
        peers.models[0].new_sheet()?;
        peers.drain()?;
        Ok(peers)
    }

    fn sync(&mut self, from: usize, to: usize) -> Result<(), String> {
        let bytes = self.models[from].flush_send_queue();
        let commits: Vec<Commit> = bitcode::decode(&bytes).map_err(|e| e.to_string())?;
        if !commits.is_empty() {
            for (other, queue) in self.outbox[from].iter_mut().enumerate() {
                if other != from {
                    queue.push(bytes.clone());
                }
            }
            if from == 0 {
                self.log0.push(bytes);
            }
        }
        for batch in std::mem::take(&mut self.outbox[from][to]) {
            self.models[to]
                .apply_external_diffs(&batch)
                .map_err(|e| format!("peer {to} rejected a batch from peer {from}: {e}"))?;
            if to == 0 {
                self.log0.push(batch);
            }
        }
        Ok(())
    }

    /// All pending commits send and applied on all peers.
    fn done(&self) -> bool {
        self.outbox.iter().flatten().all(Vec::is_empty)
            && self
                .models
                .iter()
                .all(|m| m.get_model().local.pending.is_empty())
    }

    /// The final exchange: sync all in-flight pending updates.
    fn drain(&mut self) -> Result<(), String> {
        let n = self.models.len();
        for (from, to) in pairs(n) {
            self.sync(from, to)?;
        }
        if self.done() {
            Ok(())
        } else {
            Err("queues did not drain".to_string())
        }
    }
}

/// Every ordered pair of distinct peers.
fn pairs(n: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..n).flat_map(move |from| {
        (0..n)
            .filter(move |&to| to != from)
            .map(move |to| (from, to))
    })
}

fn apply_op(model: &mut UserModel<Stable>, op: &Op) {
    let area = |sheet, row, column, width, height| Area {
        sheet,
        row,
        column,
        width,
        height,
    };
    let _ = match op {
        Op::SetInput {
            sheet,
            row,
            col,
            text,
        } => model.set_user_input(*sheet, *row, *col, text),
        Op::Clear {
            sheet,
            row,
            col,
            width,
            height,
            all: true,
        } => model.range_clear_all(&area(*sheet, *row, *col, *width, *height)),
        Op::Clear {
            sheet,
            row,
            col,
            width,
            height,
            all: false,
        } => model.range_clear_contents(&area(*sheet, *row, *col, *width, *height)),
        Op::InsertRows { sheet, row, count } => model.insert_rows(*sheet, *row, *count),
        Op::DeleteRows { sheet, row, count } => model.delete_rows(*sheet, *row, *count),
        Op::InsertCols { sheet, col, count } => model.insert_columns(*sheet, *col, *count),
        Op::DeleteCols { sheet, col, count } => model.delete_columns(*sheet, *col, *count),
        Op::AddSheet => model.new_sheet(),
        Op::RenameSheet { sheet, name } => model.rename_sheet(*sheet, name),
        Op::Undo => model.undo(),
        Op::Redo => model.redo(),
        Op::SetStyle {
            sheet,
            row,
            col,
            width,
            height,
            path,
            value,
        } => model.update_range_style(&area(*sheet, *row, *col, *width, *height), path, value),
        Op::ClearFormatting {
            sheet,
            row,
            col,
            width,
            height,
        } => model.range_clear_formatting(&area(*sheet, *row, *col, *width, *height)),
        Op::RowHeight {
            sheet,
            row,
            count,
            height,
        } => model.set_rows_height(*sheet, *row, *row + *count - 1, *height),
    };
}

/// Executes one step; a panic anywhere below becomes an `Err` so the report still gets printed.
fn exec(peers: &mut Peers, step: &Step, cfg: &FuzzConfig) -> Result<(), String> {
    let outcome = catch_unwind(AssertUnwindSafe(|| match step {
        Step::Local { peer, op } => {
            apply_op(&mut peers.models[*peer], op);
            Ok(())
        }
        Step::Sync { from, to } => {
            peers.sync(*from, *to)?;
            if cfg.check_on_every_sync && peers.done() {
                check_peers(peers)?;
            }
            Ok(())
        }
    }));
    outcome.unwrap_or_else(|payload| Err(format!("panic: {}", panic_message(&payload))))
}

fn panic_message(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "non-string payload".to_string()
    }
}

/// The final exchange and every check, panic-guarded like [`exec`].
fn finish(peers: &mut Peers) -> Result<(), String> {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        peers.drain()?;
        check_peers(peers)?;
        check_fresh_replay(peers)
    }));
    outcome.unwrap_or_else(|payload| Err(format!("panic: {}", panic_message(&payload))))
}

/// Checks 1 and 2: every peer agrees with peer 0 on everything a user can observe and on every
/// replicated register, see [`differences`].
///
/// Every peer evaluates first. The wrapper does not evaluate after every mutator (`rename_sheet`
/// does not), so an author can hold stale cached values its receivers recomputed; that is an
/// evaluation-scheduling matter, not divergence.
fn check_peers(peers: &mut Peers) -> Result<(), String> {
    for model in &mut peers.models {
        model.evaluate();
    }
    let (first, rest) = peers.models.split_at(1);
    let a = first[0].get_model();
    for (i, b) in rest.iter().enumerate() {
        if let Some(diff) = differences(a, b.get_model()) {
            return Err(format!("peer 0 (a) vs peer {} (b): {diff}", i + 1));
        }
    }
    Ok(())
}

/// Check 3: a replica that authored nothing, fed peer 0's log in peer 0's order, lands on peer 0.
/// Catches state that depends on having authored rather than received.
fn check_fresh_replay(peers: &Peers) -> Result<(), String> {
    let mut fresh = CollabModel::new(peers.models.len() as u32 + 1);
    for bytes in &peers.log0 {
        let commits: Vec<Commit> = bitcode::decode(bytes).map_err(|e| e.to_string())?;
        fresh
            .apply_batch(&commits)
            .map_err(|e| format!("fresh replica rejected a batch: {e}"))?;
    }
    fresh.evaluate();
    differences(peers.models[0].get_model(), &fresh).map_or(Ok(()), |diff| {
        Err(format!("peer 0 (a) vs fresh replica (b): {diff}"))
    })
}

/// What a replica-local style index means.
fn style_of(m: &CollabModel, s: i32) -> Option<Style> {
    m.workbook.styles.get_style(s).ok()
}

/// `Debug` of both sides when they differ, cut short: a register can print for pages.
fn field<T: PartialEq + Debug>(label: &str, a: &T, b: &T) -> Option<String> {
    let cut = |v: &T| {
        let s = format!("{v:?}");
        match s.char_indices().nth(1500) {
            Some((i, _)) => format!("{}...", &s[..i]),
            None => s,
        }
    };
    (a != b).then(|| format!("{label}: a = {} b = {}", cut(a), cut(b)))
}

fn differences(a: &CollabModel, b: &CollabModel) -> Option<String> {
    let (wa, wb) = (&a.workbook, &b.workbook);
    if wa.worksheets.len() != wb.worksheets.len() {
        let names = |w: &Workbook<Stable>| -> Vec<String> {
            w.worksheets.iter().map(|s| s.name.clone()).collect()
        };
        return field("sheets", &names(wa), &names(wb));
    }
    for (i, (x, y)) in wa.worksheets.iter().zip(&wb.worksheets).enumerate() {
        let sheet = i as u32;
        let f = |name: &str| format!("sheet {i} {name}");
        let found = field(&f("name"), &x.name, &y.name)
            .or_else(|| field(&f("sheet_id"), &x.sheet_id, &y.sheet_id))
            .or_else(|| {
                // Both sides' positions, so a cell present on one side only is reported too.
                let positions: BTreeSet<(i32, i32)> = (x.sheet_data.cells())
                    .chain(y.sheet_data.cells())
                    .map(|(r, c, _)| (r, c))
                    .collect();
                positions.into_iter().find_map(|(r, c)| {
                    let read = |m: &CollabModel| {
                        (
                            m.get_formatted_cell_value(sheet, r, c),
                            m.get_cell_formula(sheet, r, c),
                            m.get_style_for_cell(sheet, r, c),
                        )
                    };
                    field(&f(&format!("cell ({r},{c})")), &read(a), &read(b))
                })
            })
            .or_else(|| field(&f("index.rows"), &x.index.rows, &y.index.rows))
            .or_else(|| field(&f("index.cols"), &x.index.cols, &y.index.cols))
            .or_else(|| {
                field(
                    &f("index.registers"),
                    &x.index.registers,
                    &y.index.registers,
                )
            })
            .or_else(|| field(&f("index.parents"), &x.index.parents, &y.index.parents))
            .or_else(|| {
                let hidden = |m: &CollabModel, w: &Worksheet<Stable>| {
                    let mut v: Vec<_> = (w.index.hidden_rows.iter())
                        .map(|(k, r)| (k.clone(), Row { s: 0, ..r.clone() }, style_of(m, r.s)))
                        .collect();
                    v.sort_by(|p, q| p.0.cmp(&q.0));
                    v
                };
                field(&f("index.hidden_rows"), &hidden(a, x), &hidden(b, y))
            })
            .or_else(|| {
                let covered = |m: &CollabModel, w: &Worksheet<Stable>| {
                    let mut v: Vec<_> = (w.index.covered.iter())
                        .map(|(at, s)| (*at, style_of(m, *s)))
                        .collect();
                    v.sort_by_key(|p| p.0);
                    v
                };
                field(&f("index.covered"), &covered(a, x), &covered(b, y))
            })
            .or_else(|| field(&f("index.merges"), &x.index.merges, &y.index.merges))
            .or_else(|| {
                let spans = |m: &CollabModel, w: &Worksheet<Stable>| {
                    let mut v: Vec<_> = (w.index.col_spans.iter())
                        .map(|(k, c)| {
                            let style = c.style.and_then(|s| style_of(m, s));
                            (
                                k.clone(),
                                ColSpan {
                                    style: None,
                                    ..c.clone()
                                },
                                style,
                            )
                        })
                        .collect();
                    v.sort_by(|p, q| p.0.cmp(&q.0));
                    v
                };
                field(&f("index.col_spans"), &spans(a, x), &spans(b, y))
            })
            .or_else(|| field(&f("index.comments"), &x.index.comments, &y.index.comments))
            .or_else(|| field(&f("index.links"), &x.index.links, &y.index.links))
            .or_else(|| {
                field(
                    &f("index.cf_ranges"),
                    &x.index.cf_ranges,
                    &y.index.cf_ranges,
                )
            })
            .or_else(|| {
                let rows = |m: &CollabModel, w: &Worksheet<Stable>| -> Vec<_> {
                    (w.rows.iter())
                        .map(|r| (Row { s: 0, ..r.clone() }, style_of(m, r.s)))
                        .collect()
                };
                field(&f("rows"), &rows(a, x), &rows(b, y))
            })
            .or_else(|| {
                let cols = |m: &CollabModel, w: &Worksheet<Stable>| -> Vec<_> {
                    (w.cols.iter())
                        .map(|c| {
                            let style = c.style.and_then(|s| style_of(m, s));
                            (
                                Col {
                                    style: None,
                                    ..c.clone()
                                },
                                style,
                            )
                        })
                        .collect()
                };
                field(&f("cols"), &cols(a, x), &cols(b, y))
            })
            .or_else(|| field(&f("merged_cells"), &x.merged_cells, &y.merged_cells))
            .or_else(|| field(&f("comments"), &x.comments, &y.comments))
            .or_else(|| field(&f("links"), &x.links, &y.links))
            .or_else(|| {
                field(
                    &f("conditional_formatting"),
                    &x.conditional_formatting,
                    &y.conditional_formatting,
                )
            })
            .or_else(|| field(&f("state"), &x.state, &y.state))
            .or_else(|| field(&f("color"), &x.color, &y.color))
            .or_else(|| field(&f("frozen_rows"), &x.frozen_rows, &y.frozen_rows))
            .or_else(|| field(&f("frozen_columns"), &x.frozen_columns, &y.frozen_columns))
            .or_else(|| {
                field(
                    &f("show_grid_lines"),
                    &x.show_grid_lines,
                    &y.show_grid_lines,
                )
            });
        if found.is_some() {
            return found;
        }
    }
    let (ma, mb) = (&wa.meta, &wb.meta);
    field(
        "meta.sheet_existence",
        &ma.sheet_existence,
        &mb.sheet_existence,
    )
    .or_else(|| {
        field(
            "meta.sheet_positions",
            &ma.sheet_positions,
            &mb.sheet_positions,
        )
    })
    .or_else(|| field("meta.sheet_names", &ma.sheet_names, &mb.sheet_names))
    .or_else(|| field("meta.props", &ma.props, &mb.props))
    .or_else(|| field("meta.defined_names", &ma.defined_names, &mb.defined_names))
    .or_else(|| field("meta.named_styles", &ma.named_styles, &mb.named_styles))
    .or_else(|| field("defined_names", &wa.defined_names, &wb.defined_names))
    .or_else(|| field("name", &wa.name, &wb.name))
}

fn fail(cfg: &FuzzConfig, script: &[Step], at: usize, msg: &str) -> ! {
    let lines: Vec<String> = script
        .iter()
        .enumerate()
        .map(|(i, s)| format!("  [{i}] {s:?}"))
        .collect();
    let at = if at == script.len() {
        "the final exchange".to_string()
    } else {
        format!("step {at}")
    };
    panic!(
        "collab fuzz failed at {at}\n\
         seed={} steps={} sync_chance={} peers={} rows={} cols={} sheets={} \
         check_on_every_sync={} weights={:?}\n\
         replay: COLLAB_FUZZ_SEED={} COLLAB_FUZZ_STEPS={} COLLAB_FUZZ_SYNC={} \
         cargo test -p ironcalc_base collab::fuzz::{} -- --nocapture{}\n\
         first difference: {msg}\n\
         script:\n{}",
        cfg.seed,
        cfg.steps,
        cfg.sync_chance,
        cfg.peers,
        cfg.max_rows,
        cfg.max_cols,
        cfg.max_sheets,
        cfg.check_on_every_sync,
        cfg.weights,
        cfg.seed,
        cfg.steps,
        cfg.sync_chance,
        // `long_sweep` is the one that compares on every exchange; a failure it caught may not
        // reproduce through `fixed_seeds`.
        if cfg.check_on_every_sync {
            "long_sweep"
        } else {
            "fixed_seeds"
        },
        if cfg.check_on_every_sync {
            " --ignored"
        } else {
            ""
        },
        lines.join("\n"),
    )
}

fn try_script(script: &[Step], cfg: &FuzzConfig) -> Result<(), (usize, String)> {
    let mut peers = Peers::new(cfg.peers).map_err(|e| (0, e))?;
    for (i, step) in script.iter().enumerate() {
        exec(&mut peers, step, cfg).map_err(|e| (i, e))?;
    }
    finish(&mut peers).map_err(|e| (script.len(), e))
}

pub(crate) fn run_script(script: &[Step], cfg: &FuzzConfig) {
    if let Err((at, e)) = try_script(script, cfg) {
        fail(cfg, script, at, &e);
    }
}

/// Delta debugging over the steps: drops chunks of halving size and keeps every drop after which
/// the script still fails. Steps left dangling by a drop stay valid as scripts go: an `Undo` with
/// nothing to undo is a no-op, a `sheet` past the count is an emit-side `Err`.
fn shrink(script: &[Step], cfg: &FuzzConfig) -> (Vec<Step>, usize, String) {
    let mut script = script.to_vec();
    let mut outcome = None;
    let mut chunk = script.len() / 2;
    while chunk >= 1 {
        let mut start = 0;
        while start < script.len() {
            let end = (start + chunk).min(script.len());
            let mut candidate = script[..start].to_vec();
            candidate.extend_from_slice(&script[end..]);
            match try_script(&candidate, cfg) {
                Err((at, e)) => {
                    script = candidate;
                    outcome = Some((at, e));
                }
                Ok(()) => start = end,
            }
        }
        chunk /= 2;
    }
    let (at, e) = outcome.unwrap_or_else(|| {
        let (at, e) = try_script(&script, cfg).expect_err("the unshrunk script failed");
        (at, e)
    });
    (script, at, e)
}

/// Generates and executes a script from `cfg.seed`: before each local op, with `sync_chance`, a
/// full exchange; then the op, drawn against the acting peer's state as it is now. A failing
/// script is shrunk before it is reported, so the report shows the few steps that matter.
pub(crate) fn run(cfg: &FuzzConfig) {
    let mut rng = Rng::seed_from_u64(cfg.seed);
    let mut peers = Peers::new(cfg.peers).unwrap_or_else(|e| fail(cfg, &[], 0, &e));
    let mut script = Vec::new();
    let mut failure = None;
    'gen: for _ in 0..cfg.steps {
        let mut steps = Vec::new();
        if rng.random_bool(cfg.sync_chance) {
            steps.extend(pairs(cfg.peers).map(|(from, to)| Step::Sync { from, to }));
        }
        let peer = rng.random_range(0..cfg.peers);
        let op = next_op(&mut rng, cfg, &peers.models[peer]);
        steps.push(Step::Local { peer, op });
        for step in steps {
            script.push(step);
            if let Err(e) = exec(&mut peers, &script[script.len() - 1], cfg) {
                failure = Some((script.len() - 1, e));
                break 'gen;
            }
        }
    }
    if failure.is_none() {
        if let Err(e) = finish(&mut peers) {
            failure = Some((script.len(), e));
        }
    }
    if let Some((at, e)) = failure {
        eprintln!(
            "collab fuzz: seed {} failed at step {at} ({e}); shrinking {} steps",
            cfg.seed,
            script.len()
        );
        let (small, at, e) = shrink(&script, cfg);
        fail(cfg, &small, at, &e);
    }
}
