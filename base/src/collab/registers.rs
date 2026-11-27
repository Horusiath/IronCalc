use std::collections::HashMap;

use bitcode::{Decode, Encode};

use crate::collab::fractional_index::FractionalKey;
use crate::collab::hlc::Hlc;
use crate::collab::log::Timestamp;
use crate::collab::patch::{PropKind, Property};
use crate::collab::run_tree::{Run, RunTree};

/// Zeroes every non-zero stamp of `rope` in rows `[at, at + count)` whose `hlc` is at most `stamp`.
fn clear_obsolete(rope: &mut RunTree, at: u32, count: u32, stamp: Hlc) {
    let end = at.saturating_add(count);
    let obsolete: Vec<(u32, u32)> = rope
        .runs_from(at)
        .take_while(|(start, _)| *start < end)
        .filter(|(_, run)| run.ts != Timestamp::ZERO && run.ts.hlc <= stamp)
        .map(|(start, run)| {
            let (lo, hi) = (start.max(at), (start + run.len).min(end));
            (lo, hi - lo)
        })
        .collect();
    for (row, count) in obsolete {
        rope.set_range(row, count, Timestamp::ZERO);
    }
}

/// Worksheet's cell timestamps, stored in column-first order,
/// one for cell values + one per each style property.
#[derive(Clone, Debug, Default, PartialEq, Encode, Decode)]
pub struct CellRegisters {
    columns: HashMap<FractionalKey, ColumnRegisters>,
}

#[derive(Clone, Debug, Default, PartialEq, Encode, Decode)]
struct ColumnRegisters {
    /// Cell timestamps for cell values.
    values: RunTree,
    /// Sorted by kind; no empty tree.
    styles: Vec<(PropKind, RunTree)>,
}

impl ColumnRegisters {
    fn style(&self, kind: PropKind) -> Option<&RunTree> {
        let at = (self.styles).binary_search_by_key(&kind.rank(), |(k, _)| k.rank());
        at.ok().map(|i| &self.styles[i].1)
    }

    /// The rope of `kind`, created empty when absent.
    fn style_mut(&mut self, kind: PropKind) -> &mut RunTree {
        let i = match (self.styles).binary_search_by_key(&kind.rank(), |(k, _)| k.rank()) {
            Ok(i) => i,
            Err(i) => {
                self.styles.insert(i, (kind, RunTree::new()));
                i
            }
        };
        &mut self.styles[i].1
    }

    fn ropes(&self) -> impl Iterator<Item = &RunTree> {
        std::iter::once(&self.values).chain(self.styles.iter().map(|(_, t)| t))
    }

    fn ropes_mut(&mut self) -> impl Iterator<Item = &mut RunTree> {
        std::iter::once(&mut self.values).chain(self.styles.iter_mut().map(|(_, t)| t))
    }

    fn prune(&mut self) {
        self.styles.retain(|(_, t)| !t.is_empty());
    }

    fn is_empty(&self) -> bool {
        self.values.is_empty() && self.styles.is_empty()
    }
}

impl CellRegisters {
    /// The timestamp of the last write to the value of the cell at `row` in column `col`, zero when
    /// it was never written.
    pub fn value(&self, col: &FractionalKey, row: u32) -> Timestamp {
        self.columns
            .get(col)
            .map_or(Timestamp::ZERO, |column| column.values.get(row))
    }

    /// The timestamp of the last write to style attribute `kind` of the cell at `row` in column
    /// `col`, zero when it was never written.
    pub fn style(&self, col: &FractionalKey, row: u32, kind: PropKind) -> Timestamp {
        (self.columns.get(col))
            .and_then(|column| column.style(kind))
            .map_or(Timestamp::ZERO, |rope| rope.get(row))
    }

    /// The style attributes of one cell that were ever written, with the timestamp of the last write.
    pub fn styles_of(
        &self,
        col: &FractionalKey,
        row: u32,
    ) -> impl Iterator<Item = (PropKind, Timestamp)> + '_ {
        (self.columns.get(col).into_iter())
            .flat_map(|column| column.styles.iter())
            .map(move |(kind, rope)| (*kind, rope.get(row)))
            .filter(|(_, ts)| *ts != Timestamp::ZERO)
    }

    /// Runs `f` on column `col`, created when absent, and prunes what it left empty.
    fn update<R>(&mut self, col: &FractionalKey, f: impl FnOnce(&mut ColumnRegisters) -> R) -> R {
        let column = self.columns.entry(col.clone()).or_default();
        let result = f(column);
        column.prune();
        if column.is_empty() {
            self.columns.remove(col);
        }
        result
    }

    pub fn set_value(&mut self, col: &FractionalKey, row: u32, ts: Timestamp) {
        self.set_value_range(col, row, 1, ts);
    }

    pub fn set_value_range(&mut self, col: &FractionalKey, row: u32, count: u32, ts: Timestamp) {
        if ts == Timestamp::ZERO && !self.columns.contains_key(col) {
            return;
        }
        self.update(col, |column| column.values.set_range(row, count, ts));
    }

    pub fn set_style(&mut self, col: &FractionalKey, row: u32, kind: PropKind, ts: Timestamp) {
        self.set_style_range(col, row, 1, kind, ts);
    }

    pub fn set_style_range(
        &mut self,
        col: &FractionalKey,
        row: u32,
        count: u32,
        kind: PropKind,
        ts: Timestamp,
    ) {
        if ts == Timestamp::ZERO && !self.columns.contains_key(col) {
            return;
        }
        self.update(col, |column| {
            column.style_mut(kind).set_range(row, count, ts)
        });
    }

    /// Whether a write to the cell's value stamped `ts` wins, recording `ts` when it does: it loses
    /// only to a strictly newer timestamp already there.
    pub fn wins_value(&mut self, col: &FractionalKey, row: u32, ts: &Timestamp) -> bool {
        if *ts < self.value(col, row) {
            return false;
        }
        self.set_value(col, row, *ts);
        true
    }

    /// The `props` a write stamped `ts` wins, by the same rule as [`Self::wins_value`], recording
    /// `ts` for each.
    pub fn winning_styles<'p>(
        &mut self,
        col: &FractionalKey,
        row: u32,
        props: &'p [Property],
        ts: &Timestamp,
    ) -> Vec<&'p Property> {
        let won: Vec<&Property> = (props.iter())
            .filter(|p| *ts >= self.style(col, row, p.kind()))
            .collect();
        if !won.is_empty() {
            self.update(col, |column| {
                for p in &won {
                    column.style_mut(p.kind()).set(row, *ts);
                }
            });
        }
        won
    }

    /// Inserts `count` never-written rows before `at` in every column.
    pub fn insert_rows(&mut self, at: u32, count: u32) {
        for column in self.columns.values_mut() {
            column.ropes_mut().for_each(|rope| rope.insert(at, count));
        }
    }

    /// Removes rows `[at, at + count)` from every column, with their timestamps.
    pub fn remove_rows(&mut self, at: u32, count: u32) {
        for column in self.columns.values_mut() {
            column.ropes_mut().for_each(|rope| rope.remove(at, count));
            column.prune();
        }
        self.columns.retain(|_, column| !column.is_empty());
    }

    /// Moves row `from` to `to` in every column, as `Vec::remove(from)` then `Vec::insert(to)`.
    pub fn move_row(&mut self, from: u32, to: u32) {
        for column in self.columns.values_mut() {
            for rope in column.ropes_mut() {
                let ts = rope.get(from);
                rope.remove(from, 1);
                rope.insert(to, 1);
                rope.set(to, ts);
            }
        }
    }

    /// Zeroes, in every column, every timestamp of rows `[at, at + count)` at or before `stamp`.
    pub fn clear_obsolete_rows(&mut self, at: u32, count: u32, stamp: Hlc) {
        for column in self.columns.values_mut() {
            column
                .ropes_mut()
                .for_each(|rope| clear_obsolete(rope, at, count, stamp));
            column.prune();
        }
        self.columns.retain(|_, column| !column.is_empty());
    }

    /// Zeroes every timestamp of column `col` at or before `stamp`.
    pub fn clear_obsolete_column(&mut self, col: &FractionalKey, stamp: Hlc) {
        if !self.columns.contains_key(col) {
            return;
        }
        self.update(col, |column| {
            column
                .ropes_mut()
                .for_each(|rope| clear_obsolete(rope, 0, u32::MAX, stamp));
        });
    }

    /// Every non-zero run of every rope, with its column and first row.
    pub fn runs(&self) -> impl Iterator<Item = (&FractionalKey, u32, Run)> + '_ {
        self.columns.iter().flat_map(|(col, column)| {
            column
                .ropes()
                .flat_map(RunTree::runs)
                .filter(|(_, run)| run.ts != Timestamp::ZERO)
                .map(move |(row, run)| (col, row, run))
        })
    }
}

/// A run being accumulated by [`SeedRuns`].
#[derive(Clone, Copy)]
struct Open {
    start: u32,
    len: u32,
    ts: Timestamp,
}

/// Extends `open` with `row` stamped `ts` when it continues it, otherwise starts a new run there
/// and returns the completed one.
fn feed(open: &mut Option<Open>, row: u32, ts: Timestamp) -> Option<Open> {
    match open {
        Some(o) if o.ts == ts && o.start.checked_add(o.len) == Some(row) => {
            o.len += 1;
            None
        }
        _ => open.replace(Open {
            start: row,
            len: 1,
            ts,
        }),
    }
}

#[derive(Default)]
struct OpenColumn {
    value: Option<Open>,
    styles: Vec<(PropKind, Option<Open>)>,
}

#[derive(Default)]
pub struct SeedRuns {
    open: HashMap<FractionalKey, OpenColumn>,
}

impl SeedRuns {
    fn column(&mut self, col: &FractionalKey) -> &mut OpenColumn {
        self.open.entry(col.clone()).or_default()
    }

    pub fn value(
        &mut self,
        cells: &mut CellRegisters,
        col: &FractionalKey,
        row: u32,
        ts: Timestamp,
    ) {
        if let Some(run) = feed(&mut self.column(col).value, row, ts) {
            cells.set_value_range(col, run.start, run.len, run.ts);
        }
    }

    pub fn style(
        &mut self,
        cells: &mut CellRegisters,
        col: &FractionalKey,
        row: u32,
        kind: PropKind,
        ts: Timestamp,
    ) {
        let column = self.column(col);
        let open = match column.styles.iter().position(|(k, _)| *k == kind) {
            Some(i) => &mut column.styles[i].1,
            None => {
                column.styles.push((kind, None));
                let last = column.styles.len() - 1;
                &mut column.styles[last].1
            }
        };
        if let Some(run) = feed(open, row, ts) {
            cells.set_style_range(col, run.start, run.len, kind, run.ts);
        }
    }

    /// Writes the runs still open.
    pub fn finish(self, cells: &mut CellRegisters) {
        for (col, column) in self.open {
            if let Some(run) = column.value {
                cells.set_value_range(&col, run.start, run.len, run.ts);
            }
            for (kind, run) in column.styles {
                if let Some(run) = run {
                    cells.set_style_range(&col, run.start, run.len, kind, run.ts);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;

    fn ts(n: u64) -> Timestamp {
        Timestamp::new(Hlc::new(n), 1)
    }

    fn key(n: u8) -> FractionalKey {
        FractionalKey::from(vec![n])
    }

    fn rope_runs(cells: &CellRegisters, col: &FractionalKey) -> Vec<(u32, Run)> {
        let mut runs: Vec<(u32, Run)> = cells
            .runs()
            .filter(|(c, ..)| *c == col)
            .map(|(_, row, run)| (row, run))
            .collect();
        runs.sort_by_key(|(row, _)| *row);
        runs
    }

    #[test]
    fn wins_value_older_loses_equal_and_newer_win() {
        let c = key(1);
        let mut cells = CellRegisters::default();
        assert!(cells.wins_value(&c, 3, &ts(5)));
        assert_eq!(cells.value(&c, 3), ts(5));
        assert!(!cells.wins_value(&c, 3, &ts(4)));
        assert_eq!(cells.value(&c, 3), ts(5));
        assert!(cells.wins_value(&c, 3, &ts(5)));
        assert!(cells.wins_value(&c, 3, &ts(6)));
        assert_eq!(cells.value(&c, 3), ts(6));
        // Other cells are untouched.
        assert_eq!(cells.value(&c, 2), Timestamp::ZERO);
        assert_eq!(cells.value(&key(2), 3), Timestamp::ZERO);
    }

    #[test]
    fn winning_styles_filters_per_kind() {
        let c = key(1);
        let mut cells = CellRegisters::default();
        cells.set_style(&c, 0, PropKind::FontBold, ts(5));
        let props = [Property::FontBold(true), Property::FontItalic(true)];
        let won = cells.winning_styles(&c, 0, &props, &ts(4));
        assert_eq!(won, vec![&props[1]]);
        assert_eq!(cells.style(&c, 0, PropKind::FontBold), ts(5));
        assert_eq!(cells.style(&c, 0, PropKind::FontItalic), ts(4));
        let won = cells.winning_styles(&c, 0, &props, &ts(5));
        assert_eq!(won.len(), 2);
        assert_eq!(cells.style(&c, 0, PropKind::FontItalic), ts(5));
        let mut of: Vec<_> = cells.styles_of(&c, 0).collect();
        of.sort_by_key(|(k, _)| k.rank());
        assert_eq!(
            of,
            vec![(PropKind::FontBold, ts(5)), (PropKind::FontItalic, ts(5))]
        );
        assert_eq!(cells.styles_of(&c, 1).count(), 0);
    }

    #[test]
    fn zeroing_back_prunes_to_default() {
        let c = key(1);
        let mut cells = CellRegisters::default();
        cells.set_value(&c, 10, ts(1));
        cells.set_style_range(&c, 0, 5, PropKind::FillColor, ts(2));
        assert_ne!(cells, CellRegisters::default());
        cells.set_value(&c, 10, Timestamp::ZERO);
        cells.set_style_range(&c, 0, 5, PropKind::FillColor, Timestamp::ZERO);
        assert_eq!(cells, CellRegisters::default());
        // A zero write to nothing stores nothing.
        cells.set_style(&key(2), 3, PropKind::NumFmt, Timestamp::ZERO);
        assert_eq!(cells, CellRegisters::default());
    }

    #[test]
    fn row_shifts_apply_to_every_column() {
        let (a, b) = (key(1), key(2));
        let mut cells = CellRegisters::default();
        cells.set_value(&a, 2, ts(1));
        cells.set_style(&b, 2, PropKind::FontBold, ts(2));
        cells.insert_rows(1, 3);
        assert_eq!(cells.value(&a, 5), ts(1));
        assert_eq!(cells.style(&b, 5, PropKind::FontBold), ts(2));
        assert_eq!(cells.value(&a, 2), Timestamp::ZERO);
        cells.remove_rows(0, 2);
        assert_eq!(cells.value(&a, 3), ts(1));
        assert_eq!(cells.style(&b, 3, PropKind::FontBold), ts(2));
        // Row 3 to row 0, then row 0 back to row 4.
        cells.move_row(3, 0);
        assert_eq!(cells.value(&a, 0), ts(1));
        assert_eq!(cells.style(&b, 0, PropKind::FontBold), ts(2));
        assert_eq!(cells.value(&a, 3), Timestamp::ZERO);
        cells.move_row(0, 4);
        assert_eq!(cells.value(&a, 4), ts(1));
        assert_eq!(cells.style(&b, 4, PropKind::FontBold), ts(2));
        assert_eq!(cells.value(&a, 0), Timestamp::ZERO);
        // Removing the only written row leaves nothing.
        cells.remove_rows(4, 1);
        assert_eq!(cells, CellRegisters::default());
    }

    #[test]
    fn clear_obsolete_rows_keeps_newer_stamps() {
        let (a, b) = (key(1), key(2));
        let mut cells = CellRegisters::default();
        cells.set_value_range(&a, 0, 10, ts(3));
        cells.set_value(&a, 5, ts(9));
        cells.set_style_range(&b, 0, 10, PropKind::FontBold, ts(5));
        cells.clear_obsolete_rows(4, 3, Hlc::new(5));
        for row in [0, 3, 7, 9] {
            assert_eq!(cells.value(&a, row), ts(3));
            assert_eq!(cells.style(&b, row, PropKind::FontBold), ts(5));
        }
        assert_eq!(cells.value(&a, 4), Timestamp::ZERO);
        assert_eq!(cells.value(&a, 5), ts(9));
        assert_eq!(cells.value(&a, 6), Timestamp::ZERO);
        for row in 4..7 {
            assert_eq!(cells.style(&b, row, PropKind::FontBold), Timestamp::ZERO);
        }
    }

    #[test]
    fn clear_obsolete_column_prunes() {
        let (a, b) = (key(1), key(2));
        let mut cells = CellRegisters::default();
        cells.set_value_range(&a, 0, 10, ts(3));
        cells.set_style(&a, 20, PropKind::FontBold, ts(4));
        cells.set_value(&b, 1, ts(2));
        cells.clear_obsolete_column(&a, Hlc::new(4));
        assert_eq!(rope_runs(&cells, &a), vec![]);
        assert_eq!(cells.value(&b, 1), ts(2));
        cells.clear_obsolete_column(&b, Hlc::new(1));
        assert_eq!(cells.value(&b, 1), ts(2));
        cells.clear_obsolete_column(&b, Hlc::new(2));
        assert_eq!(cells, CellRegisters::default());
    }

    #[test]
    fn seed_runs_join_consecutive_rows() {
        let c = key(1);
        let mut cells = CellRegisters::default();
        let mut seed = SeedRuns::default();
        for row in 0..100 {
            seed.value(&mut cells, &c, row, ts(1));
            seed.style(&mut cells, &c, row, PropKind::FontBold, ts(1));
        }
        for row in 200..300 {
            seed.value(&mut cells, &c, row, ts(1));
        }
        seed.finish(&mut cells);
        let mut expected = CellRegisters::default();
        expected.set_value_range(&c, 0, 100, ts(1));
        expected.set_value_range(&c, 200, 100, ts(1));
        expected.set_style_range(&c, 0, 100, PropKind::FontBold, ts(1));
        assert_eq!(cells, expected);
        let runs = rope_runs(&cells, &c);
        assert_eq!(
            runs,
            vec![
                (
                    0,
                    Run {
                        len: 100,
                        ts: ts(1)
                    }
                ),
                (
                    0,
                    Run {
                        len: 100,
                        ts: ts(1)
                    }
                ),
                (
                    200,
                    Run {
                        len: 100,
                        ts: ts(1)
                    }
                ),
            ]
        );
    }

    #[test]
    fn seed_runs_match_cell_by_cell_writes() {
        let c = key(1);
        let writes = [(5, ts(1)), (3, ts(1)), (4, ts(1)), (5, ts(2)), (6, ts(2))];
        let mut seeded = CellRegisters::default();
        let mut seed = SeedRuns::default();
        let mut expected = CellRegisters::default();
        for (row, stamp) in writes {
            seed.value(&mut seeded, &c, row, stamp);
            expected.set_value(&c, row, stamp);
        }
        seed.finish(&mut seeded);
        assert_eq!(seeded, expected);
    }

    #[test]
    fn bitcode_round_trip() {
        let mut cells = CellRegisters::default();
        cells.set_value_range(&key(1), 0, 1_000, ts(1));
        cells.set_value(&key(1), 500, ts(2));
        cells.set_style_range(&key(2), 10, 20, PropKind::FontBold, ts(3));
        cells.set_style(&key(2), 15, PropKind::NumFmt, ts(4));
        let bytes = bitcode::encode(&cells);
        let decoded: CellRegisters = bitcode::decode(&bytes).unwrap();
        assert_eq!(decoded, cells);
    }
}
