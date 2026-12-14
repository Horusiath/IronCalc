use crate::collab::model::Stable;
use crate::constants::{LAST_COLUMN, LAST_ROW};
use crate::expressions::utils::number_to_column;
use crate::UserModel;

use super::config::FuzzConfig;
use rand::distr::weighted::WeightedIndex;
use rand::distr::Distribution;
use rand::rngs::StdRng;
use rand::seq::IndexedRandom;
use rand::RngExt;

pub(crate) type Rng = StdRng;

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Op {
    SetInput {
        sheet: u32,
        row: i32,
        col: i32,
        text: String,
    },
    /// `range_clear_all` when `all`, else `range_clear_contents`. A 1×1 area is the single-cell
    /// clear: the wrapper has no separate per-cell call.
    Clear {
        sheet: u32,
        row: i32,
        col: i32,
        width: i32,
        height: i32,
        all: bool,
    },
    InsertRows {
        sheet: u32,
        row: i32,
        count: i32,
    },
    DeleteRows {
        sheet: u32,
        row: i32,
        count: i32,
    },
    InsertCols {
        sheet: u32,
        col: i32,
        count: i32,
    },
    DeleteCols {
        sheet: u32,
        col: i32,
        count: i32,
    },
    AddSheet,
    RenameSheet {
        sheet: u32,
        name: String,
    },
    Undo,
    Redo,
    /// `update_range_style`; a height of `LAST_ROW` or width of `LAST_COLUMN` is a whole column
    /// or row.
    SetStyle {
        sheet: u32,
        row: i32,
        col: i32,
        width: i32,
        height: i32,
        path: &'static str,
        value: &'static str,
    },
    /// `range_clear_formatting`; whole columns and rows as in [`Op::SetStyle`].
    ClearFormatting {
        sheet: u32,
        row: i32,
        col: i32,
        width: i32,
        height: i32,
    },
    /// `set_rows_height` over `count` rows from `row`.
    RowHeight {
        sheet: u32,
        row: i32,
        count: i32,
        height: f64,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Step {
    Local {
        peer: usize,
        op: Op,
    },
    /// Flushes `from`'s queue and delivers everything `to` has not yet received from it.
    Sync {
        from: usize,
        to: usize,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct OpWeights {
    pub set_input: u32,
    pub clear: u32,
    pub insert_rows: u32,
    pub delete_rows: u32,
    pub insert_cols: u32,
    pub delete_cols: u32,
    pub add_sheet: u32,
    pub rename_sheet: u32,
    pub undo: u32,
    pub redo: u32,
    pub set_style: u32,
    pub clear_formatting: u32,
    pub row_height: u32,
}

impl Default for OpWeights {
    fn default() -> Self {
        OpWeights {
            set_input: 40,
            clear: 6,
            insert_rows: 6,
            delete_rows: 6,
            insert_cols: 4,
            delete_cols: 4,
            add_sheet: 2,
            rename_sheet: 3,
            undo: 6,
            redo: 3,
            set_style: 6,
            clear_formatting: 3,
            row_height: 3,
        }
    }
}

impl OpWeights {
    fn table(&self) -> [u32; 13] {
        [
            self.set_input,
            self.clear,
            self.insert_rows,
            self.delete_rows,
            self.insert_cols,
            self.delete_cols,
            self.add_sheet,
            self.rename_sheet,
            self.undo,
            self.redo,
            self.set_style,
            self.clear_formatting,
            self.row_height,
        ]
    }
}

/// Names renames choose from, and formulas reference whether or not a sheet has them yet: a
/// reference that resolves only after a concurrent rename is the case worth hitting.
const SHEET_NAMES: &[&str] = &[
    "Sheet1",
    "Sheet2",
    "Sheet3",
    "Renamed Sheet",
    "Data",
    "Q1 2024",
];

const VALUES: &[&str] = &[
    "1",
    "42",
    "-3",
    "2.5",
    "-0.75",
    "1e3",
    "hello",
    "two words",
    "TRUE",
    "FALSE",
    "#N/A",
    "",
];

const BAD_FORMULAS: &[&str] = &["=SUM(", "=A1+", "=)(", "=SUM(A1:"];

const STYLES: &[(&str, &str)] = &[
    ("font.b", "true"),
    ("font.i", "true"),
    ("fill.fg_color", "#FFFF00"),
    ("num_fmt", "0.00%"),
];

/// Few heights, so rows often already hold the one written and spans mix old heights.
const ROW_HEIGHTS: &[f64] = &[10.0, 30.0, 45.0];

/// `(row, col, width, height)` of a style range: now and then a whole column or row.
fn style_area(rng: &mut Rng, cfg: &FuzzConfig, row: i32, col: i32) -> (i32, i32, i32, i32) {
    match rng.random_range(0..10) {
        0 => (1, col, 1, LAST_ROW),
        1 => (row, 1, LAST_COLUMN, 1),
        _ => (
            row,
            col,
            rng.random_range(1..=(cfg.max_cols - col + 1).min(4)),
            rng.random_range(1..=(cfg.max_rows - row + 1).min(4)),
        ),
    }
}

fn set_style(rng: &mut Rng, cfg: &FuzzConfig, sheet: u32, row: i32, col: i32) -> Op {
    let (path, value) = *STYLES.choose(rng).unwrap();
    let (row, col, width, height) = style_area(rng, cfg, row, col);
    Op::SetStyle {
        sheet,
        row,
        col,
        width,
        height,
        path,
        value,
    }
}

pub(crate) fn next_op(rng: &mut Rng, cfg: &FuzzConfig, peer: &UserModel<Stable>) -> Op {
    let sheets = peer.get_model().workbook.worksheets.len();
    // Undoing the first `AddSheet` leaves a peer with no sheet at all, a state every other op
    // needs one for; the only way forward is a new sheet.
    if sheets == 0 {
        return Op::AddSheet;
    }
    let table = WeightedIndex::new(cfg.weights.table()).unwrap();
    // A drawn family may not apply right now (nothing to undo or redo, sheet cap reached): redraw
    // a bounded number of times, then fall back to a plain cell write.
    for _ in 0..16 {
        let sheet = rng.random_range(0..sheets as u64) as u32;
        let row = rng.random_range(1..=cfg.max_rows);
        let col = rng.random_range(1..=cfg.max_cols);
        let count = rng.random_range(1..=3);
        let op = match table.sample(rng) {
            0 => Some(set_input(rng, cfg, peer, sheet, row, col)),
            1 => Some(Op::Clear {
                sheet,
                row,
                col,
                width: rng.random_range(1..=(cfg.max_cols - col + 1).min(3)),
                height: rng.random_range(1..=(cfg.max_rows - row + 1).min(3)),
                all: rng.random_bool(0.5),
            }),
            2 => Some(Op::InsertRows { sheet, row, count }),
            3 => Some(Op::DeleteRows { sheet, row, count }),
            4 => Some(Op::InsertCols { sheet, col, count }),
            5 => Some(Op::DeleteCols { sheet, col, count }),
            6 => (sheets < cfg.max_sheets).then_some(Op::AddSheet),
            7 => Some(Op::RenameSheet {
                sheet,
                name: SHEET_NAMES.choose(rng).unwrap().to_string(),
            }),
            8 => peer.can_undo().then_some(Op::Undo),
            9 => peer.can_redo().then_some(Op::Redo),
            10 => Some(set_style(rng, cfg, sheet, row, col)),
            11 => {
                let (row, col, width, height) = style_area(rng, cfg, row, col);
                Some(Op::ClearFormatting {
                    sheet,
                    row,
                    col,
                    width,
                    height,
                })
            }
            12 => Some(Op::RowHeight {
                sheet,
                row,
                count: rng.random_range(1..=(cfg.max_rows - row + 1).min(4)),
                height: *ROW_HEIGHTS.choose(rng).unwrap(),
            }),
            _ => unreachable!(),
        };
        if let Some(op) = op {
            return op;
        }
    }
    let sheet = rng.random_range(0..sheets as u64) as u32;
    let (row, col) = (
        rng.random_range(1..=cfg.max_rows),
        rng.random_range(1..=cfg.max_cols),
    );
    set_input(rng, cfg, peer, sheet, row, col)
}

fn set_input(
    rng: &mut Rng,
    cfg: &FuzzConfig,
    peer: &UserModel<Stable>,
    sheet: u32,
    row: i32,
    col: i32,
) -> Op {
    let text = if rng.random_bool(0.5) {
        formula(rng, cfg, peer)
    } else if rng.random_bool(0.2) {
        rng.random_range(-100..=100).to_string()
    } else {
        VALUES.choose(rng).unwrap().to_string()
    };
    Op::SetInput {
        sheet,
        row,
        col,
        text,
    }
}

/// A formula in one of a few fixed shapes over refs mostly inside the bounds. Never volatile.
fn formula(rng: &mut Rng, cfg: &FuzzConfig, peer: &UserModel<Stable>) -> String {
    match rng.random_range(0..10) {
        0 => format!("={}", cell_ref(rng, cfg)),
        1 => format!("=SUM({})", range_ref(rng, cfg)),
        2 => format!("=COUNT({})", range_ref(rng, cfg)),
        3 => format!(
            "=IF({}>2,\"big\",{})",
            cell_ref(rng, cfg),
            cell_ref(rng, cfg)
        ),
        4 => format!("={}&\" \"&{}", cell_ref(rng, cfg), cell_ref(rng, cfg)),
        5 => format!("={}!{}", sheet_ref(rng, peer), cell_ref(rng, cfg)),
        6 => format!("=SUM({}!{})", sheet_ref(rng, peer), range_ref(rng, cfg)),
        7 => format!("=AND({}>0,{}<10)", cell_ref(rng, cfg), cell_ref(rng, cfg)),
        8 => format!("={}+{}*2", cell_ref(rng, cfg), cell_ref(rng, cfg)),
        _ => BAD_FORMULAS.choose(rng).unwrap().to_string(), // unfinished, invalid formula
    }
}

fn sheet_ref(rng: &mut Rng, peer: &UserModel<Stable>) -> String {
    let worksheets = &peer.get_model().workbook.worksheets;
    let name = if rng.random_bool(0.7) {
        // 70% of the time: pick existing sheet
        worksheets.choose(rng).unwrap().name.clone()
    } else if rng.random_bool(0.8) {
        // 24% of the time: pick non-existing but referenced name
        SHEET_NAMES.choose(rng).unwrap().to_string()
    } else {
        // 6% of the time: bad name, never created
        "Nowhere".to_string()
    };
    if name.contains(' ') {
        format!("'{name}'") // quote names with spaces
    } else {
        name
    }
}

fn cell_ref(rng: &mut Rng, cfg: &FuzzConfig) -> String {
    let (row, col) = coords(rng, cfg);
    a1(rng, row, col)
}

fn range_ref(rng: &mut Rng, cfg: &FuzzConfig) -> String {
    let (r1, c1) = coords(rng, cfg);
    let (r2, c2) = coords(rng, cfg);
    let start = a1(rng, r1.min(r2), c1.min(c2));
    let end = a1(rng, r1.max(r2), c1.max(c2));
    format!("{start}:{end}")
}

/// `(row, col)` coordinates, with 5% chance to random coordinate jumping beyond sheet dimensions
fn coords(rng: &mut Rng, cfg: &FuzzConfig) -> (i32, i32) {
    if rng.random_bool(0.05) {
        // 5% of the time: coordinate beyond materialized table range
        (
            rng.random_range(1..=cfg.max_rows + 5),
            rng.random_range(1..=cfg.max_cols + 3),
        )
    } else {
        // 95% of the time: coordinate within materialized table range
        (
            rng.random_range(1..=cfg.max_rows),
            rng.random_range(1..=cfg.max_cols),
        )
    }
}

/// A1 string address of a given cell. 25% chance to use $-reference
fn a1(rng: &mut Rng, row: i32, col: i32) -> String {
    let dollar = |rng: &mut Rng| if rng.random_bool(0.25) { "$" } else { "" };
    let col_abs = dollar(rng);
    let row_abs = dollar(rng);
    let col = number_to_column(col).unwrap_or_else(|| panic!("column {col} out of range"));
    format!("{col_abs}{col}{row_abs}{row}")
}
