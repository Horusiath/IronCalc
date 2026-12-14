//! Merged cells under stable addressing: a merge is one commit, a merged range is a register.

use crate::collab::codec::KeyList;
use crate::collab::fractional_index::FractionalIndex;
use crate::collab::log::Timestamp;
use crate::collab::model::{CollabModel, StableCellAddress, StableRange};
use crate::collab::patch::{group_cell_styles, group_cell_values, CellTarget, Patch, Property};
use crate::expressions::types::Area;
use crate::merged_cells::{merge_across_ranges, merge_down_ranges};
use crate::types::{Alignment, Cell, HorizontalAlignment};
use std::cmp::Ordering;

/// The keys of ordinals `first..=last` on `index`, and the tail keys that have to be inserted
/// first for the whole span to be addressable.
fn axis_keys(index: &FractionalIndex, first: i32, last: i32) -> (KeyList, KeyList) {
    let planned = KeyList(index.plan_virtual(last as usize).into());
    let len = index.len() as i32;
    let keys: KeyList = (first..=last)
        .map(|o| match index.key(o as usize - 1) {
            Some(key) => key.clone(),
            None => planned[(o - len - 1) as usize].clone(),
        })
        .collect();
    (keys, planned)
}

/// Whether two ordinal rectangles `(row1, column1, row2, column2)` overlap.
fn intersects(a: (i32, i32, i32, i32), b: (i32, i32, i32, i32)) -> bool {
    a.0 <= b.2 && b.0 <= a.2 && a.1 <= b.3 && b.1 <= a.3
}

/// A stored merge, the rectangle it currently covers and the stamp of the write that made it.
struct MergeEntry {
    timestamp: Timestamp,
    range: StableRange,
    area: (i32, i32, i32, i32),
}
impl MergeEntry {
    fn new(range: StableRange, area: (i32, i32, i32, i32), timestamp: Timestamp) -> Self {
        MergeEntry {
            range,
            area,
            timestamp,
        }
    }
}
impl Eq for MergeEntry {}
impl PartialEq for MergeEntry {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl PartialOrd for MergeEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for MergeEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.timestamp.cmp(&other.timestamp) {
            Ordering::Equal => match self.range.rows.cmp(&other.range.rows) {
                Ordering::Equal => self.range.cols.cmp(&other.range.cols),
                ord => ord,
            },
            ord => ord,
        }
    }
}

impl CollabModel<'_> {
    /// Merges `range` into a single merged cell anchored at its top-left corner, following the
    /// rules of [`Model::merge_cells`](crate::Model::merge_cells).
    pub fn merge_cells(&mut self, range: &Area) -> Result<(), String> {
        self.merge_with(range, false)
    }

    /// [`Self::merge_cells`], centering the merged cell horizontally ("merge & center").
    pub fn merge_cells_center(&mut self, range: &Area) -> Result<(), String> {
        self.merge_with(range, true)
    }

    /// Merges each row of `range` separately ("merge across"); every row is validated up front.
    pub fn merge_cells_across(&mut self, range: &Area) -> Result<(), String> {
        let ranges = merge_across_ranges(range)?;
        for range in &ranges {
            self.check_merge(range)?;
        }
        for range in &ranges {
            self.merge_cells(range)?;
        }
        Ok(())
    }

    /// Merges each column of `range` separately ("merge down"); every column is validated up front.
    pub fn merge_cells_down(&mut self, range: &Area) -> Result<(), String> {
        let ranges = merge_down_ranges(range)?;
        for range in &ranges {
            self.check_merge(range)?;
        }
        for range in &ranges {
            self.merge_cells(range)?;
        }
        Ok(())
    }

    /// Unmerges every stored range whose rectangle intersects `range`, content and styles kept.
    pub fn unmerge_cells(&mut self, range: &Area) -> Result<(), String> {
        let Area {
            sheet,
            row,
            column,
            width,
            height,
        } = *range;
        if row < 1 || column < 1 || width < 1 || height < 1 {
            return Err("Invalid range".to_string());
        }
        let id = self.sheet_of(sheet)?;
        let worksheet = self.workbook.worksheet(sheet)?;
        let rect = (row, column, row + height - 1, column + width - 1);
        // The keys a patch names come from the source, so a merge is found by what it resolves to.
        let patches: Vec<Patch> = (worksheet.index.merges.iter())
            .filter(|range| {
                range
                    .merged_rect(&worksheet.index)
                    .is_some_and(|stored| intersects(stored, rect))
            })
            .map(|range| Patch::SetMergedRange {
                sheet: id,
                range: range.clone(),
                merged: false,
                prev: true,
            })
            .collect();
        if patches.is_empty() {
            return Ok(());
        }
        self.commit_local(patches);
        Ok(())
    }

    /// Merges `range` as one commit:
    /// 1. content and link of its single content cell move to the anchor
    /// 2. covered cells are cleared
    /// 3. merged style is stamped on every cell of the range and the range itself is registered
    ///    as merged.
    fn merge_with(&mut self, range: &Area, center: bool) -> Result<(), String> {
        let Area {
            sheet,
            row,
            column,
            width,
            height,
        } = *range;
        self.check_merge_range(range)?;
        let content_cell = self.merge_range_content_cell(range)?;
        let (source_row, source_column) = content_cell.unwrap_or((row, column));
        let mut merged_style = self.get_style_for_cell(sheet, source_row, source_column)?;
        if center {
            let alignment = merged_style
                .alignment
                .get_or_insert_with(Alignment::default);
            alignment.horizontal = HorizontalAlignment::Center;
        }
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let index = &self.workbook.worksheets[i].index;
        let (row_keys, planned_rows) = axis_keys(&index.rows, row, row + height - 1);
        let (col_keys, planned_cols) = axis_keys(&index.cols, column, column + width - 1);

        let mut patches = Vec::new();
        if !planned_rows.is_empty() {
            patches.push(Patch::InsertRows {
                sheet: id,
                keys: planned_rows,
            });
        }
        if !planned_cols.is_empty() {
            patches.push(Patch::InsertColumns {
                sheet: id,
                keys: planned_cols,
            });
        }
        let at_of = |r: i32, c: i32| -> StableCellAddress {
            (
                row_keys[(r - row) as usize].clone(),
                col_keys[(c - column) as usize].clone(),
            )
        };
        let anchor = at_of(row, column);
        if (source_row, source_column) != (row, column) {
            let source = at_of(source_row, source_column);
            match self.workbook.worksheets[i]
                .cell(source_row, source_column)
                .as_deref()
            {
                Some(Cell::CellFormula { .. }) | Some(Cell::ArrayFormula { .. }) => {
                    // Formulas are stored relative to their cell: re-enter the text at the anchor
                    // so the formula stays as written.
                    let text = self.get_localized_cell_content(sheet, source_row, source_column)?;
                    let input =
                        self.input_patches(sheet, row, column, &text, merged_style.clone())?;
                    patches.extend(input);
                }
                Some(_) => patches.push(Patch::SetCellValue {
                    sheet: id,
                    at: CellTarget::Cell(anchor.clone()),
                    value: self.cell_input(i, &source),
                    ts: None,
                    prev: vec![self.cell_input(i, &anchor)],
                }),
                None => {}
            }
            let links = &self.workbook.worksheets[i].index.links;
            if let Some(link) = links.get(&source).cloned() {
                let prev = links.get(&anchor).cloned();
                patches.push(Patch::SetCellLink {
                    sheet: id,
                    at: anchor.clone(),
                    link: Some(link),
                    prev,
                });
            }
        }

        let mut clears = Vec::new();
        let mut links = Vec::new();
        for r in row..row + height {
            for c in column..column + width {
                let at = at_of(r, c);
                if (r, c) == (row, column) {
                    continue;
                }
                if self.workbook.worksheets[i].cell(r, c).is_some() {
                    clears.push((at.clone(), None, self.cell_input(i, &at)));
                }
                if let Some(link) = self.workbook.worksheets[i].index.links.get(&at).cloned() {
                    links.push(Patch::SetCellLink {
                        sheet: id,
                        at,
                        link: None,
                        prev: Some(link),
                    });
                }
            }
        }
        patches.extend(group_cell_values(id, clears));
        patches.extend(links);

        let mut writes = Vec::with_capacity((width * height) as usize);
        for r in row..row + height {
            for c in column..column + width {
                let at = at_of(r, c);
                let mut style = merged_style.clone();
                if r != row {
                    style.border.top = None;
                }
                if r != row + height - 1 {
                    style.border.bottom = None;
                }
                if c != column {
                    style.border.left = None;
                }
                if c != column + width - 1 {
                    style.border.right = None;
                }
                // Every attribute is stamped: a cleared cell keeps no style of its own, and the
                // merged style has to outrank whatever the anchor's own write left behind.
                let stored = self.cell_style_at(i, &at).unwrap_or_default();
                writes.push((at, Property::all(&style), Property::all(&stored)));
            }
        }
        patches.extend(group_cell_styles(id, writes));

        let last = at_of(row + height - 1, column + width - 1);
        patches.push(Patch::SetMergedRange {
            sheet: id,
            range: StableRange {
                rows: Some((anchor.0.clone(), last.0)),
                cols: Some((anchor.1.clone(), last.1)),
            },
            merged: true,
            prev: false,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Unmerges duplicate and overlapping merges after a delivered batch.
    pub(crate) fn reconcile_merges(&mut self) {
        let mut cancelled = Vec::new();
        for worksheet in &self.workbook.worksheets {
            let index = &worksheet.index;
            if index.merges.len() < 2 {
                continue;
            }
            let live: Vec<MergeEntry> = (index.merges.iter())
                .filter_map(|range| {
                    let rect = range.merged_rect(index)?;
                    let ts = index
                        .registers
                        .merges
                        .get(range)
                        .copied()
                        .unwrap_or_default();
                    Some(MergeEntry::new(range.clone(), rect, ts))
                })
                .collect();
            // Same rectangle written twice: the oldest write stands, the others are cancelled.
            let mut kept: Vec<&MergeEntry> = Vec::new();
            let mut out = Vec::new();
            for entry in &live {
                match kept.iter().position(|other| other.area == entry.area) {
                    Some(at) => {
                        if entry < kept[at] {
                            out.push(kept[at].range.clone());
                            kept[at] = entry;
                        } else {
                            out.push(entry.range.clone());
                        }
                    }
                    None => kept.push(entry),
                }
            }
            // Merges that overlap without being the same rectangle cancel each other.
            for (at, entry) in kept.iter().enumerate() {
                if kept
                    .iter()
                    .enumerate()
                    .any(|(other, o)| other != at && intersects(entry.area, o.area))
                {
                    out.push(entry.range.clone());
                }
            }

            cancelled.extend(out.into_iter().map(|range| Patch::SetMergedRange {
                sheet: worksheet.sheet_id,
                range,
                merged: false,
                prev: true,
            }));
        }
        if !cancelled.is_empty() {
            self.commit_local(cancelled);
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;
    use crate::collab::log::Commit;
    use crate::collab::model::Stable;
    use crate::collab::patch::{invert_patches, CellTarget};
    use crate::types::MergedCell;
    use crate::types::Worksheet;
    use crate::UserModel;

    fn area(row: i32, column: i32, width: i32, height: i32) -> Area {
        Area {
            sheet: 0,
            row,
            column,
            width,
            height,
        }
    }

    /// A delivered batch: what the framework hands to a replica, reconciliation included.
    fn deliver(model: &mut CollabModel<'_>, commits: &[Commit]) {
        model.apply_batch(commits).unwrap();
    }

    fn rects(sheet: &Worksheet<Stable>) -> Vec<(i32, i32, i32, i32)> {
        let mut out: Vec<_> = (sheet.merged_cells.iter())
            .map(|m| (m.row, m.column, m.last_row(), m.last_column()))
            .collect();
        out.sort();
        out
    }

    fn converged(a: &CollabModel<'_>, b: &CollabModel<'_>) {
        let (sa, sb) = (&a.workbook.worksheets[0], &b.workbook.worksheets[0]);
        assert_eq!(rects(sb), rects(sa));
        assert_eq!(sb.index.registers.merges, sa.index.registers.merges);
        for row in 1..=6 {
            for col in 1..=6 {
                assert_eq!(
                    b.get_formatted_cell_value(0, row, col),
                    a.get_formatted_cell_value(0, row, col),
                    "value at row {row} column {col}"
                );
                assert_eq!(
                    b.get_style_for_cell(0, row, col),
                    a.get_style_for_cell(0, row, col),
                    "style at row {row} column {col}"
                );
            }
        }
    }

    #[test]
    fn same_merge_both_orders() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 3, 3, "x".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, &a.flush());

        a.merge_cells(&area(2, 2, 2, 2)).unwrap();
        deliver(&mut b, &a.flush());
        a.evaluate();
        b.evaluate();
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(0, 2, 2), Ok("x".to_string()));
            assert_eq!(m.get_merged_cells(0).unwrap().len(), 1);
        }
        converged(&a, &b);

        b.unmerge_cells(&area(2, 2, 2, 2)).unwrap();
        deliver(&mut a, &b.flush());
        a.evaluate();
        b.evaluate();
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(0, 2, 2), Ok("x".to_string()));
            assert!(m.get_merged_cells(0).unwrap().is_empty());
        }
        converged(&a, &b);
    }

    #[test]
    fn undo_of_merge_converges() {
        let mut a = UserModel::new_empty_with_session("model", "en", "UTC", "en", 1).unwrap();
        let mut b = UserModel::new_empty_with_session("model", "en", "UTC", "en", 2).unwrap();
        a.set_user_input(0, 3, 3, "x").unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        a.set_selected_cell(3, 3).unwrap();
        a.merge_cells(&area(2, 2, 2, 2)).unwrap();
        // A covered cell cannot stay selected: the selection snaps to the anchor.
        assert_eq!(a.get_selected_cell(), (0, 2, 2));
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        assert_eq!(b.get_formatted_cell_value(0, 2, 2).unwrap(), "x");
        assert_eq!(b.get_merged_cells(0).unwrap().len(), 1);

        a.undo().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for m in [&a, &b] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            assert_eq!(m.get_formatted_cell_value(0, 3, 3).unwrap(), "x");
            assert_eq!(m.get_formatted_cell_value(0, 2, 2).unwrap(), "");
        }
    }

    /// `(is_block, cells)` of every style target in a commit, sorted.
    fn style_shapes(commit: &Commit) -> Vec<(bool, usize)> {
        let mut shapes: Vec<(bool, usize)> = (commit.patches.iter())
            .filter_map(|p| match p {
                Patch::SetCellStyle { at, .. } => {
                    Some((matches!(at, CellTarget::Block(..)), at.len()))
                }
                _ => None,
            })
            .collect();
        shapes.sort();
        shapes
    }

    fn styles(model: &CollabModel<'_>) -> Vec<crate::types::Style> {
        let cells = (1..=6).flat_map(|row| (1..=6).map(move |col| (row, col)));
        cells
            .map(|(row, col)| model.get_style_for_cell(0, row, col).unwrap())
            .collect()
    }

    #[test]
    fn merge_styles_emit_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "x".to_string()).unwrap();
        a.update_range_style(&area(1, 1, 1, 1), "font.b", "true")
            .unwrap();
        a.flush();
        let before = styles(&a);
        a.merge_cells(&area(1, 1, 3, 4)).unwrap();
        let commits = a.flush();
        // A1 held the bold already; the rest share one write, column A short of its first row.
        assert_eq!(
            style_shapes(&commits[0]),
            [(false, 1), (true, 3), (true, 8)]
        );
        assert!(matches!(
            commits[0].patches.last(),
            Some(Patch::SetMergedRange { .. })
        ));
        assert!(a.get_style_for_cell(0, 4, 3).unwrap().font.b);
        a.commit_local(invert_patches(&commits[0].patches));
        assert_eq!(styles(&a), before);
        assert!(a.get_merged_cells(0).unwrap().is_empty());

        // Borders stay on the edges, so only the interior shares a write.
        let mut boxed = a.get_style_for_cell(0, 1, 1).unwrap();
        let thin = Some(crate::types::BorderItem {
            style: crate::types::BorderStyle::Thin,
            color: crate::types::Color::Rgb("#000000".to_string()),
        });
        let border = &mut boxed.border;
        (border.top, border.bottom) = (thin.clone(), thin.clone());
        (border.left, border.right) = (thin.clone(), thin);
        a.set_cell_style(0, 1, 1, &boxed).unwrap();
        a.flush();
        a.merge_cells(&area(1, 1, 4, 4)).unwrap();
        let shapes = style_shapes(&a.flush()[0]);
        assert_eq!(shapes.iter().map(|(_, cells)| cells).sum::<usize>(), 16);
        assert!(shapes.contains(&(true, 4)), "{shapes:?}");
        assert_eq!(shapes.len(), 9);
    }

    #[test]
    fn merge_clears_values_as_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        // B2 holds the content and a link; the other cells hold a style only, C1 nothing.
        for (row, column) in [(1, 2), (2, 1), (2, 3), (3, 1), (3, 2), (3, 3)] {
            a.update_range_style(&area(row, column, 1, 1), "font.b", "true")
                .unwrap();
        }
        a.set_user_input(0, 2, 2, "x".to_string()).unwrap();
        let link = crate::types::Link::External {
            target: "https://ironcalc.com".to_string(),
            tooltip: None,
        };
        a.set_cell_link(0, 2, 2, link.clone()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, &a.flush());
        let contents = |m: &CollabModel<'_>| {
            let cells = (1..=3).flat_map(|row| (1..=3).map(move |col| (row, col)));
            let shown = cells.map(|(row, col)| m.get_localized_cell_content(0, row, col));
            shown.collect::<Result<Vec<_>, _>>().unwrap()
        };
        let before = contents(&a);

        a.merge_cells(&area(1, 1, 3, 3)).unwrap();
        let commits = a.flush();
        // C1 holds nothing: column B has rows 1..=3, columns A and C share rows 2..=3.
        let values: Vec<(bool, usize)> = (commits[0].patches.iter())
            .filter_map(|p| match p {
                Patch::SetCellValue {
                    at, value: None, ..
                } => Some((matches!(at, CellTarget::Block(..)), at.len())),
                _ => None,
            })
            .collect();
        assert_eq!(values, [(true, 3), (true, 4)]);
        assert_eq!(a.get_cell_link(0, 2, 2), Ok(None));
        deliver(&mut b, &commits);
        converged(&a, &b);

        let merged = contents(&a);
        let undo = invert_patches(&commits[0].patches);
        a.commit_local(undo.clone());
        assert_eq!(contents(&a), before);
        assert_eq!(a.get_cell_link(0, 2, 2), Ok(Some(link)));
        deliver(&mut b, &a.flush());
        converged(&a, &b);
        a.commit_local(invert_patches(&undo));
        assert_eq!(contents(&a), merged);
        deliver(&mut b, &a.flush());
        converged(&a, &b);
    }

    #[test]
    fn merge_past_tail_is_one_commit() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        let mut b = CollabModel::new(2);
        deliver(&mut b, &a.flush());

        a.merge_cells(&area(20, 1, 2, 2)).unwrap();
        let commits = a.flush();
        assert_eq!(commits.len(), 1);
        let patches = &commits[0].patches;
        assert!(matches!(patches[0], Patch::InsertRows { .. }));
        assert!(matches!(patches[1], Patch::InsertColumns { .. }));
        assert!(matches!(
            patches[patches.len() - 1],
            Patch::SetMergedRange { merged: true, .. }
        ));
        deliver(&mut b, &commits);
        for m in [&a, &b] {
            assert_eq!(
                m.get_merged_cells(0).unwrap(),
                vec![MergedCell {
                    row: 20,
                    column: 1,
                    width: 2,
                    height: 2
                }]
            );
        }
        converged(&a, &b);

        let mut a = UserModel::new_empty_with_session("model", "en", "UTC", "en", 1).unwrap();
        let mut b = UserModel::new_empty_with_session("model", "en", "UTC", "en", 2).unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        a.merge_cells(&area(20, 1, 2, 2)).unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        let rows_reached = a.model.workbook.worksheets[0].index.rows.len();
        assert_eq!(rows_reached, 21);

        a.undo().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for m in [&a, &b] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            // The rows the merge materialized are virtual, anybody's: undo leaves them, empty.
            assert_eq!(
                m.model.workbook.worksheets[0].index.rows.len(),
                rows_reached
            );
        }
    }

    #[test]
    fn overlapping_merges_cancel() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 2, "x".to_string()).unwrap();
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        let mut c = CollabModel::new(3);
        deliver(&mut b, &setup);
        deliver(&mut c, &setup);

        a.merge_cells(&area(1, 1, 2, 2)).unwrap();
        b.merge_cells(&area(2, 2, 2, 2)).unwrap();
        let from_a = a.flush();
        let from_b = b.flush();
        deliver(&mut b, &from_a);
        deliver(&mut a, &from_b);

        // The cancel each peer emitted, delivered to the other and then again: it is idempotent.
        let cancel_a = a.flush();
        let cancel_b = b.flush();
        assert!(!cancel_a.is_empty() && !cancel_b.is_empty());
        deliver(&mut b, &cancel_a);
        deliver(&mut a, &cancel_b);
        deliver(&mut b, &cancel_a);
        deliver(&mut a, &cancel_b);

        // C sees the same commits in another order, and cancels the same pair.
        deliver(&mut c, &from_b);
        deliver(&mut c, &from_a);
        deliver(&mut c, &cancel_b);
        deliver(&mut c, &cancel_a);
        let cancel_c = c.flush();
        deliver(&mut a, &cancel_c);
        deliver(&mut b, &cancel_c);
        assert!(a.flush().is_empty() && b.flush().is_empty() && c.flush().is_empty());
        for m in [&mut a, &mut b, &mut c] {
            m.evaluate();
        }
        for m in [&a, &b, &c] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            // A's merge moved the value to its anchor before either merge was cancelled.
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("x".to_string()));
        }
        converged(&a, &b);
        converged(&a, &c);
    }

    #[test]
    fn identical_merges_keep_one() {
        for (row, height) in [(1, 2), (20, 2)] {
            let mut a = CollabModel::new(1);
            a.new_sheet();
            let mut b = CollabModel::new(2);
            deliver(&mut b, &a.flush());

            let range = area(row, 1, 2, height);
            a.merge_cells(&range).unwrap();
            b.merge_cells(&range).unwrap();
            let from_a = a.flush();
            let from_b = b.flush();
            deliver(&mut b, &from_a);
            deliver(&mut a, &from_b);

            // The duplicate is dropped by the rule, not by a commit.
            assert!(a.local.pending.is_empty() && b.local.pending.is_empty());
            for m in [&a, &b] {
                assert_eq!(m.get_merged_cells(0).unwrap().len(), 1);
            }
            a.evaluate();
            b.evaluate();
            converged(&a, &b);
        }
    }

    #[test]
    fn covered_cell_guard_and_remote_write() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "anchor".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, &a.flush());

        a.merge_cells(&area(1, 1, 2, 2)).unwrap();
        assert_eq!(
            a.set_user_input(0, 2, 2, "no".to_string()),
            Err("Cannot edit a cell that is part of a merged cell".to_string())
        );
        // B has not seen the merge yet, so its write into the covered cell stands.
        b.set_user_input(0, 2, 2, "late".to_string()).unwrap();
        let merge = a.flush();
        let write = b.flush();
        deliver(&mut b, &merge);
        deliver(&mut a, &write);
        a.evaluate();
        b.evaluate();
        for m in [&a, &b] {
            assert_eq!(m.get_merged_cells(0).unwrap().len(), 1);
            assert_eq!(
                m.get_formatted_cell_value(0, 1, 1),
                Ok("anchor".to_string())
            );
        }
        converged(&a, &b);

        a.unmerge_cells(&area(1, 1, 2, 2)).unwrap();
        deliver(&mut b, &a.flush());
        a.evaluate();
        b.evaluate();
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(0, 2, 2), Ok("late".to_string()));
        }
        converged(&a, &b);
    }

    #[test]
    fn shrunk_merge_vanishes_and_returns() {
        let mut a = UserModel::new_empty_with_session("model", "en", "UTC", "en", 1).unwrap();
        let mut b = UserModel::new_empty_with_session("model", "en", "UTC", "en", 2).unwrap();
        a.set_user_input(0, 2, 2, "x").unwrap(); // B2='x'
        a.merge_cells(&area(2, 2, 1, 2)).unwrap(); // B2:B3
        a.delete_rows(0, 3, 1).unwrap(); // remove row which was part of merged cells
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for m in [&mut a, &mut b] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            assert!(m.model.workbook.worksheets[0]
                .merged_cell_containing(2, 2)
                .is_none());
        }

        // A undoes delete rows
        a.undo().unwrap();
        // B changes the value
        b.set_user_input(0, 2, 2, "y").unwrap(); // B2='y'
        b.evaluate();
        assert_eq!(b.get_formatted_cell_value(0, 2, 2), Ok("y".to_string()));
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        a.apply_external_diffs(&b.flush_send_queue()).unwrap();

        for m in [&a, &b] {
            assert_eq!(
                m.get_merged_cells(0).unwrap(),
                vec![MergedCell {
                    row: 2,
                    column: 2,
                    width: 1,
                    height: 2
                }]
            );
            assert_eq!(m.get_formatted_cell_value(0, 2, 2).unwrap(), "y");
        }
        converged(&a.model, &b.model);
    }

    #[test]
    fn revived_merge_over_a_newer_one_cancels_both() {
        let mut a = UserModel::new_empty_with_session("model", "en", "UTC", "en", 1).unwrap();
        let mut b = UserModel::new_empty_with_session("model", "en", "UTC", "en", 2).unwrap();
        a.set_user_input(0, 2, 2, "x").unwrap(); // B2='x'
        a.merge_cells(&area(2, 2, 1, 2)).unwrap(); // B2:B3
        a.delete_rows(0, 3, 1).unwrap(); // remove row with covered cell
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        // B2:B3 is collapsed to a single cell, so B2:C2 is a valid merge.
        b.merge_cells(&area(2, 2, 2, 1)).unwrap(); // B2:C2
        a.apply_external_diffs(&b.flush_send_queue()).unwrap();

        // A undoes delete row
        a.undo().unwrap();
        assert!(a.get_merged_cells(0).unwrap().is_empty());
        assert!(a.model.local.pending.iter().any(|commit| commit
            .patches
            .iter()
            .any(|patch| matches!(patch, Patch::SetMergedRange { merged: false, .. }))));

        let cancel = a.flush_send_queue();
        b.apply_external_diffs(&cancel).unwrap();
        for m in [&a, &b] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            assert_eq!(m.get_formatted_cell_value(0, 2, 2).unwrap(), "x");
        }
        converged(&a.model, &b.model);
    }

    #[test]
    fn merge_follows_a_concurrently_moved_corner() {
        use crate::collab::spill::test::{converged, deliver, peer};
        let (mut a, mut b) = (peer(1), peer(2));
        a.new_sheet().unwrap();
        for row in 1..=5 {
            a.set_user_input(0, row, 1, &row.to_string()).unwrap();
        }
        deliver(&mut a, &mut b);

        a.merge_cells(&area(2, 2, 2, 2)).unwrap(); // B2:C3
        b.move_rows_action(0, 3, 1, 2).unwrap(); // row 3 to row 5, the merge unseen
        let (from_a, from_b) = (a.flush_send_queue(), b.flush_send_queue());
        b.apply_external_diffs(&from_a).unwrap();
        a.apply_external_diffs(&from_b).unwrap();

        let expected = vec![MergedCell {
            row: 2,
            column: 2,
            width: 2,
            height: 4,
        }];
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(0, 5, 1).unwrap(), "3");
            assert_eq!(m.get_merged_cells(0).unwrap(), expected);
        }
        converged(&mut a, &mut b);
    }

    #[test]
    fn merge_deleted_whole_comes_back_with_its_undo() {
        use crate::collab::spill::test::{converged, deliver, peer};
        let (mut a, mut b) = (peer(1), peer(2));
        a.new_sheet().unwrap();
        a.set_user_input(0, 2, 2, "x").unwrap();
        a.set_user_input(0, 5, 1, "below").unwrap();
        a.merge_cells(&area(2, 2, 2, 2)).unwrap(); // B2:C3
        deliver(&mut a, &mut b);

        a.delete_rows(0, 2, 2).unwrap();
        deliver(&mut a, &mut b);
        for m in [&a, &b] {
            assert!(m.get_merged_cells(0).unwrap().is_empty());
            assert_eq!(m.get_formatted_cell_value(0, 3, 1).unwrap(), "below");
        }

        a.undo().unwrap();
        deliver(&mut a, &mut b);
        let expected = vec![MergedCell {
            row: 2,
            column: 2,
            width: 2,
            height: 2,
        }];
        for m in [&a, &b] {
            assert_eq!(m.get_merged_cells(0).unwrap(), expected);
            assert_eq!(m.get_formatted_cell_value(0, 2, 2).unwrap(), "x");
        }
        converged(&mut a, &mut b);
    }

    #[test]
    fn move_splitting_merge_refused() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 1, "x".to_string()).unwrap();
        a.merge_cells(&area(2, 1, 1, 2)).unwrap();

        assert_eq!(
            a.move_rows_action(0, 3, 1, 5),
            Err("Cannot move rows because that would split a merged cell".to_string())
        );
        a.move_rows_action(0, 2, 2, 5).unwrap();
        a.evaluate();
        assert_eq!(
            a.get_merged_cells(0).unwrap(),
            vec![MergedCell {
                row: 7,
                column: 1,
                width: 1,
                height: 2
            }]
        );
        assert_eq!(a.get_formatted_cell_value(0, 7, 1), Ok("x".to_string()));
    }
}
