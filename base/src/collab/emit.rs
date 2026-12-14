//! Local edits: a mutator call turned into patches.
//!
//! Every mutator validates first — ordinal semantics, so a bad row or a bad name errors before a
//! single patch exists — then resolves ordinals to keys, materializing missing rows and columns as
//! `InsertRows`/`InsertColumns` in the same commit as the write, and hands the lot to
//! [`CollabModel::commit_local`]. There is no second path into the document: for [`Stable`] every
//! mutation is a patch.

use std::collections::HashMap;

use crate::actions::interval_survives_move;
use crate::cf_types::{CfRule, CfRuleInput};
use crate::collab::apply::{cell_deleted, owned_categories, SHEET_NAMES};
use crate::collab::bind::{leaves, Host, MintPlan};
use crate::collab::cf::cf_anchor;
use crate::collab::codec::KeyList;
use crate::collab::formula::{StableFormula, StableRef};
use crate::collab::fractional_index::{CreateKeys, FractionalIndex, FractionalKey, KeyBuf};
use crate::collab::hlc::Hlc;
use crate::collab::log::{Commit, Timestamp};
use crate::collab::model::{
    ColSpan, CollabModel, CommentBody, Stable, StableCellAddress, StableLink, StableRange,
};
use crate::collab::naming::{defined_name_id, stable_id};
use crate::collab::patch::{
    group_cell_styles, group_cell_values, group_row_props, CellInput, CellTarget, CfProperty,
    ColState, ColumnSnapshot, ConditionalFormatState, DefinedNameBody, DefinedNameId,
    DefinedNameProperty, NamedStyle, NamedStyleId, NamedStyleProperty, Patch, PropKind, Property,
    RowSnapshot, RowState, SeedCell, SeedValue, SheetContent, SheetId, SheetIndexSeed,
    SheetPropKind, SheetProperty, SheetRestore, StableCfRule, StyleWrite, ValueWrite,
    WorkbookPropKind, WorkbookProperty,
};
use crate::constants::{
    COLUMN_WIDTH_FACTOR, DEFAULT_COLUMN_WIDTH, DEFAULT_ROW_HEIGHT, LAST_COLUMN, LAST_ROW,
    ROW_HEIGHT_FACTOR,
};
use crate::expressions::parser::static_analysis::{run_static_analysis_on_node, StaticResult};
use crate::expressions::parser::stringify::to_english_string;
use crate::expressions::parser::Node;
use crate::expressions::token::get_error_by_name;
use crate::expressions::types::Area;
use crate::expressions::types::{CellReferenceIndex, CellReferenceRC};
use crate::expressions::utils::{is_valid_column_number, is_valid_identifier, is_valid_row};
use crate::formatter::format::parse_formatted_number;
use crate::formatter::lexer::is_likely_date_number_format;
use crate::links::{detect_link_target, CellLinkView, THEME_COLOR_HYPERLINK};
use crate::locale::get_locale;
use crate::model::CellStructure;
use crate::new_empty::is_valid_sheet_name;
use crate::types::{
    ArrayKind, Cell, Color, FormulaValue, Link, RangeRef, SheetState, Style, StyleIncludes, Theme,
    Worksheet,
};
use crate::tz::Tz;
use crate::user_model::update_style;
use crate::utils as common;
use smallvec::{smallvec, SmallVec};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

pub(crate) const DEFAULT_SHEET_ID: SheetId = 1;

/// The writes of a clear cell request, kept by kind so the style writes pack once.
#[derive(Default)]
struct ClearWrites {
    values: Vec<ValueWrite>,
    styles: Vec<StyleWrite>,
    links: Vec<Patch>,
}

impl ClearWrites {
    /// Every value tombstone first: it takes the cell, and the style written after restores it.
    fn into_patches(self, id: SheetId) -> Vec<Patch> {
        let mut patches = group_cell_values(id, self.values);
        patches.extend(group_cell_styles(id, self.styles));
        patches.extend(self.links);
        patches
    }
}

impl CollabModel<'_> {
    /// Applies `patches` as one commit and queues it for the log.
    ///
    /// One mutator call is one commit, minting one [`Hlc`]: every register it writes ends up with
    /// the same [`Timestamp`], which is what keeps the author's guard table equal to its peers'.
    #[allow(clippy::expect_used)]
    pub(crate) fn commit_local(&mut self, patches: Vec<Patch>) {
        let hlc = Hlc::now();
        let ts = Timestamp::new(hlc, self.local.session);
        for patch in &patches {
            self.apply_patch(patch, &ts)
                .expect("locally minted patches apply");
        }
        self.resync_derived(&patches);
        self.local.pending.push(Commit {
            session: self.local.session,
            hlc,
            patches,
        });
    }

    /// Takes the commits produced since the last call, for the framework to transport.
    pub fn flush(&mut self) -> Vec<Commit> {
        std::mem::take(&mut self.local.pending)
    }

    /// The id of the sheet at index `sheet`.
    pub(crate) fn sheet_of(&self, sheet: u32) -> Result<SheetId, String> {
        Ok(self.workbook.worksheet(sheet)?.sheet_id)
    }

    /// A fresh sheet id, hashed from this replica's session and a slot past every id it has seen:
    /// session-dependent, so two peers creating a sheet concurrently do not mint the same id.
    /// Existence guards outlive their sheet, so a deleted id is never handed out twice.
    pub(crate) fn new_sheet_id(&self) -> SheetId {
        let seen = |id: &SheetId| {
            self.workbook.worksheets.iter().any(|ws| &ws.sheet_id == id)
                || self.workbook.meta.sheet_existence.contains_key(id)
        };
        let mut slot = u64::from(
            self.workbook
                .worksheets
                .iter()
                .map(|ws| ws.sheet_id)
                .chain(self.workbook.meta.sheet_existence.keys().copied())
                .max()
                .unwrap_or(0),
        ) + 1;
        loop {
            let mut hasher = DefaultHasher::new();
            (self.local.session, slot).hash(&mut hasher);
            let id = hasher.finish() as SheetId;
            // Never 0: the ordinal model starts its ids at 1 and readers may treat 0 as "no sheet".
            if id != 0 && !seen(&id) {
                return id;
            }
            slot += 1;
        }
    }

    /// A tab-order key past every sheet this replica has seen. The session suffix separates two
    /// replicas appending concurrently, so the order stays total.
    #[allow(clippy::expect_used)]
    pub(crate) fn sheet_position(&self) -> FractionalKey {
        let slot = self.workbook.meta.sheet_existence.len() as u32 + 1;
        let mut buf = KeyBuf::from(&(2 * slot).to_be_bytes()[1..]);
        buf.extend_from_slice(&self.suffix());
        FractionalKey::try_from_bytes(&buf).expect("position and suffix are 7 bytes")
    }

    fn sheet_ordering_key(&self, at: usize) -> Option<&FractionalKey> {
        let sheet_id = &self.workbook.worksheets.get(at)?.sheet_id;
        Some(&self.workbook.meta.sheet_positions.get(sheet_id)?.value)
    }

    /// A tab-order key landing a sheet at index `at`, between the sheets it comes to sit among.
    fn insert_position(&self, at: usize) -> Result<FractionalKey, String> {
        if at >= self.workbook.worksheets.len() {
            return Ok(self.sheet_position());
        }
        let nil = FractionalKey::NULL;
        let hi = self.sheet_ordering_key(at).unwrap_or(&nil);
        // Inserting at the front has no sheet below it, and NULL is that open lower end.
        let lo = at
            .checked_sub(1)
            .and_then(|below| self.sheet_ordering_key(below))
            .unwrap_or(&nil);
        self.position_between(lo, hi)
            .map_err(|_| format!("No room for a sheet at index {at}"))
    }

    /// A tab-order key strictly between `lo` and `hi`; NULL on either side is that open end.
    fn position_between(
        &self,
        lo: &FractionalKey,
        hi: &FractionalKey,
    ) -> Result<FractionalKey, String> {
        let no_room = || "No room between the sheets".to_string();
        let (mut buf, _) = CreateKeys::plan(lo.position(), hi.position(), 1).ok_or_else(no_room)?;
        buf.extend_from_slice(&self.suffix());
        FractionalKey::try_from_bytes(&buf).map_err(|_| no_room())
    }

    /// The key row `row` of worksheet `i` answers to, appending to `patches` whatever has to be
    /// materialized first for it to exist.
    #[allow(clippy::expect_used)]
    fn row_key(&self, i: usize, id: SheetId, row: i32, patches: &mut Vec<Patch>) -> FractionalKey {
        let index = &self.workbook.worksheets[i].index;
        match Stable::row_at(index, row) {
            Some(key) => key,
            None => {
                let keys = index.rows.plan_virtual(row as usize);
                let key = keys.last().cloned().expect("row is past the index");
                let keys = KeyList(keys.into());
                patches.push(Patch::InsertRows { sheet: id, keys });
                key
            }
        }
    }

    /// [`Self::row_key`] for a column.
    #[allow(clippy::expect_used)]
    fn col_key(
        &self,
        i: usize,
        id: SheetId,
        column: i32,
        patches: &mut Vec<Patch>,
    ) -> FractionalKey {
        let index = &self.workbook.worksheets[i].index;
        match Stable::col_at(index, column) {
            Some(key) => key,
            None => {
                let keys = index.cols.plan_virtual(column as usize);
                let key = keys.last().cloned().expect("column is past the index");
                let keys = KeyList(keys.into());
                patches.push(Patch::InsertColumns { sheet: id, keys });
                key
            }
        }
    }

    /// Keys for rows `start..=end`, appending the one `InsertRows` materializing whatever the
    /// index does not hold yet. Planned in one go, so a span reaching past the sheet mints each
    /// missing row exactly once.
    fn row_keys(
        &self,
        i: usize,
        id: SheetId,
        start: i32,
        end: i32,
        patches: &mut Vec<Patch>,
    ) -> Vec<FractionalKey> {
        let index = &self.workbook.worksheets[i].index;
        let len = index.rows.len() as i32;
        let minted = index.rows.plan_virtual(end.max(0) as usize);
        if !minted.is_empty() {
            patches.push(Patch::InsertRows {
                sheet: id,
                keys: minted.iter().collect(),
            });
        }
        (start..=end)
            .map(|row| match Stable::row_at(index, row) {
                Some(key) => key,
                None => minted[(row - len - 1) as usize].clone(),
            })
            .collect()
    }

    /// [`Self::row_keys`] for columns.
    fn col_keys(
        &self,
        i: usize,
        id: SheetId,
        start: i32,
        end: i32,
        patches: &mut Vec<Patch>,
    ) -> Vec<FractionalKey> {
        let index = &self.workbook.worksheets[i].index;
        let len = index.cols.len() as i32;
        let minted = index.cols.plan_virtual(end.max(0) as usize);
        if !minted.is_empty() {
            patches.push(Patch::InsertColumns {
                sheet: id,
                keys: minted.iter().collect(),
            });
        }
        (start..=end)
            .map(|column| match Stable::col_at(index, column) {
                Some(key) => key,
                None => minted[(column - len - 1) as usize].clone(),
            })
            .collect()
    }

    /// Keys for `(row, column)` on worksheet `i`. If row/column IDs have to be created (via virtual
    /// fractional key creation), they will be returned as vec of patches with the result.
    pub(crate) fn resolve_cell(
        &self,
        i: usize,
        id: SheetId,
        row: i32,
        column: i32,
    ) -> (StableCellAddress, Vec<Patch>) {
        let mut patches = Vec::new();
        let row_key = self.row_key(i, id, row, &mut patches);
        let col_key = self.col_key(i, id, column, &mut patches);
        ((row_key, col_key), patches)
    }

    /// The stable twin of an ordinal rectangle, materializing whatever it names. An unbounded axis
    /// stays unbounded: it tracks the sheet rather than a pair of corners.
    pub(crate) fn stable_range(
        &self,
        i: usize,
        id: SheetId,
        range: &RangeRef,
        patches: &mut Vec<Patch>,
    ) -> StableRange {
        let rows = range.rows.map(|(a, b)| {
            (
                self.row_key(i, id, a, patches),
                self.row_key(i, id, b, patches),
            )
        });
        let cols = range.cols.map(|(a, b)| {
            (
                self.col_key(i, id, a, patches),
                self.col_key(i, id, b, patches),
            )
        });
        StableRange { rows, cols }
    }

    /// [`Self::stable_range`] without minting: `None` when a corner is not materialized, and so
    /// names nothing the document could already hold.
    pub(crate) fn resolved_range(&self, i: usize, range: &RangeRef) -> Option<StableRange> {
        let index = &self.workbook.worksheets[i].index;
        let rows = match range.rows {
            Some((a, b)) => Some((Stable::row_at(index, a)?, Stable::row_at(index, b)?)),
            None => None,
        };
        let cols = match range.cols {
            Some((a, b)) => Some((Stable::col_at(index, a)?, Stable::col_at(index, b)?)),
            None => None,
        };
        Some(StableRange { rows, cols })
    }

    /// The row register's current value for `kind`, as the property a write would replace. A row
    /// with no record — or no key at all, being unmaterialized — holds the defaults, which is what
    /// undoing a first write has to put back.
    fn row_property(
        &self,
        i: usize,
        key: Option<&FractionalKey>,
        kind: PropKind,
    ) -> Option<Property> {
        let record = key.and_then(|key| self.workbook.worksheets[i].row_by_key(key));
        match kind {
            PropKind::Height => Some(Property::Height(
                record.map_or(DEFAULT_ROW_HEIGHT / ROW_HEIGHT_FACTOR, |r| r.height),
            )),
            PropKind::Hidden => Some(Property::Hidden(record.is_some_and(|r| r.hidden))),
            // Formatting reads off the row's own style.
            kind => {
                let own = key
                    .map(|key| self.row_own_style(i, key))
                    .unwrap_or_default();
                Property::read(&own, kind)
            }
        }
    }

    /// [`Self::row_property`] for the column span `(key, key)`. Wider spans covering the same
    /// column are not consulted: a point write replaces only the point register.
    fn col_prev(&self, i: usize, key: &FractionalKey, kind: PropKind) -> Option<Property> {
        let index = &self.workbook.worksheets[i].index;
        let record = index.col_spans.get(&(key.clone(), key.clone())).cloned();
        self.col_property(record.as_ref(), kind)
    }

    /// [`Self::col_prev`] as the column reads on screen.
    fn col_effective(&self, i: usize, column: i32, kind: PropKind) -> Option<Property> {
        let sheet = &self.workbook.worksheets[i];
        let record = (sheet.cols.iter())
            .find(|c| (c.min..=c.max).contains(&column))
            .map(|c| ColSpan {
                width: c.width,
                custom_width: c.custom_width,
                hidden: c.hidden,
                style: c.style,
            });
        self.col_property(record.as_ref(), kind)
    }

    /// The `kind` property a column record holds; no record means the defaults.
    fn col_property(&self, record: Option<&ColSpan>, kind: PropKind) -> Option<Property> {
        match kind {
            PropKind::Width => Some(Property::Width(
                record.map_or(DEFAULT_COLUMN_WIDTH / COLUMN_WIDTH_FACTOR, |c| c.width),
            )),
            PropKind::Hidden => Some(Property::Hidden(record.is_some_and(|c| c.hidden))),
            kind => {
                let own = record
                    .and_then(|c| c.style)
                    .and_then(|s| self.workbook.styles.get_style(s).ok())
                    .unwrap_or_default();
                Property::read(&own, kind)
            }
        }
    }

    /// The name written to a sheet's name register, which its display name is derived from.
    fn authored_name(&self, sheet: SheetId) -> Option<&String> {
        self.workbook
            .meta
            .sheet_names
            .get(&sheet)
            .map(|lww| &lww.value)
    }

    /// The sheet property `kind` currently holds, as the property a write would replace.
    fn sheet_prev(&self, i: usize, kind: SheetPropKind) -> Option<SheetProperty> {
        let sheet = &self.workbook.worksheets[i];
        Some(match kind {
            // The authored name, not the displayed one: undo has to restore what was written.
            SheetPropKind::Name => SheetProperty::Name(self.authored_name(sheet.sheet_id)?.clone()),
            SheetPropKind::Color => SheetProperty::Color(sheet.color.clone()),
            SheetPropKind::State => SheetProperty::State(sheet.state.clone()),
            SheetPropKind::ShowGridLines => SheetProperty::ShowGridLines(sheet.show_grid_lines),
            SheetPropKind::FrozenRows => SheetProperty::FrozenRows(sheet.frozen_rows),
            SheetPropKind::FrozenColumns => SheetProperty::FrozenColumns(sheet.frozen_columns),
            SheetPropKind::Position => SheetProperty::Position(
                self.workbook
                    .meta
                    .sheet_positions
                    .get(&sheet.sheet_id)?
                    .value
                    .clone(),
            ),
        })
    }

    /// What the cell at `at` would be written back as: its authored contents, never its evaluated
    /// value.
    pub(crate) fn cell_input(&self, i: usize, at: &StableCellAddress) -> Option<CellInput> {
        let sheet = &self.workbook.worksheets[i];
        let (row, column) = sheet.ordinal(at)?;
        let cell = sheet.sheet_data.cell(row, column)?;
        // A formula entry is its text and its slots.
        fn formula_at(sheet: &Worksheet<Stable>, f: &i32) -> Option<StableFormula> {
            Some(StableFormula {
                text: sheet.shared_formulas.get(*f as usize)?.clone(),
                refs: sheet.index.formulas.get(*f as usize)?.refs.clone(),
            })
        }
        match &*cell {
            Cell::BooleanCell { v, .. } => Some(CellInput::Boolean(*v)),
            Cell::NumberCell { v, .. } => Some(CellInput::Number(*v)),
            Cell::ErrorCell { ei, .. } => Some(CellInput::Error(ei.clone())),
            Cell::SharedString { si, .. } => self
                .workbook
                .shared_strings
                .get(*si as usize)
                .cloned() //TODO: we can do better than String::clone
                .map(CellInput::Text),
            Cell::CellFormula { f, .. } => formula_at(sheet, f).map(CellInput::Formula),
            Cell::ArrayFormula {
                f,
                kind: ArrayKind::Dynamic,
                ..
            } => formula_at(sheet, f).map(CellInput::Array),
            Cell::ArrayFormula {
                f,
                kind: ArrayKind::Cse,
                r: (width, height),
                ..
            } => formula_at(sheet, f).map(|formula| CellInput::Cse {
                formula,
                width: *width,
                height: *height,
            }),
            Cell::EmptyCell { .. } | Cell::SpillCell { .. } => None,
        }
    }

    /// Parses `formula` as the user typed it, anchored at the cell it goes into, retrying with a
    /// closing parenthesis exactly as the ordinal path does. The node is bound as parsed, and
    /// travels as its English R1C1 text.
    fn parse_at(&mut self, i: usize, row: i32, column: i32, formula: &str) -> Node {
        let context = CellReferenceRC {
            sheet: self.workbook.worksheets[i].get_name(),
            row,
            column,
        };
        let mut node = self.parser.parse(formula, &context);
        if let Node::ParseErrorKind { .. } = node {
            let retry = self.parser.parse(&format!("{formula})"), &context);
            if !matches!(retry, Node::ParseErrorKind { .. }) {
                node = retry;
            }
        }
        node
    }

    /// A formula bound as if typed into (`sheet`, `row`, `column`).
    #[cfg(test)]
    #[allow(clippy::expect_used)]
    pub(crate) fn bind_text(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        formula: &str,
    ) -> StableFormula {
        let node = self.parse_at(sheet as usize, row, column, formula);
        self.bind_formula(&node, sheet, row, column, &mut MintPlan::default())
            .expect("test formula binds")
    }

    /// A bound formula as the input it should be written as: a formula that can only produce a
    /// scalar is a plain cell, anything else is a dynamic array anchor. Same call the ordinal path
    /// makes in `set_cell_with_formula`.
    fn formula_input(node: &Node, bound: StableFormula) -> CellInput {
        match run_static_analysis_on_node(node) {
            StaticResult::Scalar => CellInput::Formula(bound),
            _ => CellInput::Array(bound),
        }
    }

    /// The authored contents `value` denotes and the style the ordinal path would leave behind:
    /// the same classification order — quote prefix, formula, number, boolean, error, text.
    fn classify_input(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: &str,
        mut style: Style,
        plan: &mut MintPlan,
    ) -> Result<(Option<CellInput>, Style), String> {
        if value.is_empty() {
            return Ok((None, style));
        }
        if let Some(text) = value.strip_prefix('\'') {
            style.quote_prefix = true;
            return Ok((Some(CellInput::Text(text.to_string())), style));
        }
        style.quote_prefix = false;
        if let Some(formula) = self.formula_without_prefix(value) {
            let formula = formula.to_string();
            let node = self.parse_at(sheet as usize, row, column, &formula);
            let cell = CellReferenceIndex { sheet, row, column };
            if let Some(units) = self.compute_node_units(&node, &cell) {
                style.num_fmt = units.get_num_fmt();
            }
            let bound = self
                .bind_formula(&node, sheet, row, column, plan)
                .map_err(|err| format!("Invalid formula: {err}"))?;
            return Ok((Some(Self::formula_input(&node, bound)), style));
        }
        // The list of currencies is '$', '€' and the local currency
        let mut currencies = vec!["$", "€"];
        let currency = &self.locale.currency.symbol;
        if !currencies.iter().any(|e| e == currency) {
            currencies.push(currency);
        }
        if let Ok((v, number_format)) = parse_formatted_number(value, &currencies, self.locale) {
            if let Some(num_fmt) = number_format {
                // A date written into an already date-formatted cell keeps the cell's format.
                if !(is_likely_date_number_format(&style.num_fmt)
                    && is_likely_date_number_format(&num_fmt))
                {
                    style.num_fmt = num_fmt;
                }
            }
            return Ok((Some(CellInput::Number(v)), style));
        }
        if let Ok(v) = value.to_lowercase().parse::<bool>() {
            return Ok((Some(CellInput::Boolean(v)), style));
        }
        match get_error_by_name(&value.to_uppercase(), self.language) {
            Some(error) => Ok((Some(CellInput::Error(error)), style)),
            None => Ok((Some(CellInput::Text(value.to_string())), style)),
        }
    }

    /// The patches writing `input` into `(row, column)`, style included, and nothing else.
    ///
    /// A clear takes the cell with it, and the cell style is a register of its own, so the style is
    /// written back to keep the formatting a cleared cell keeps under ordinal addressing.
    fn write_patches(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        input: Option<CellInput>,
        style: Style,
    ) -> Result<Vec<Patch>, String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let (at, mut patches) = self.resolve_cell(i, id, row, column);
        match input {
            Some(input) => {
                let prev = self.cell_input(i, &at);
                patches.push(Patch::SetCellValue {
                    sheet: id,
                    at: CellTarget::Cell(at.clone()),
                    value: Some(input),
                    ts: None,
                    prev: vec![prev],
                });
                patches.extend(self.style_patch(i, id, at, &style));
                Ok(patches)
            }
            None => {
                let mut clear = ClearWrites::default();
                self.clear_cell(i, id, at, false, &mut clear);
                patches.extend(clear.into_patches(id));
                Ok(patches)
            }
        }
    }

    pub(crate) fn cell_style_at(&self, i: usize, at: &StableCellAddress) -> Option<Style> {
        let sheet = &self.workbook.worksheets[i];
        let s = sheet.authored_style(sheet.ordinal(at)?)?;
        self.workbook.styles.get_style(s).ok()
    }

    /// The row's own style, the defaults when it holds none.
    fn row_own_style(&self, i: usize, key: &FractionalKey) -> Style {
        self.workbook.worksheets[i]
            .row_by_key(key)
            .filter(|r| r.custom_format)
            .and_then(|r| self.workbook.styles.get_style(r.s).ok())
            .unwrap_or_default()
    }

    /// The style of the column span `(key, key)`, the defaults when it holds none. Wider spans
    /// covering the same column are not consulted: a point write replaces only the point register.
    fn col_own_style(&self, i: usize, key: &FractionalKey) -> Style {
        let index = &self.workbook.worksheets[i].index;
        index
            .col_spans
            .get(&(key.clone(), key.clone()))
            .and_then(|c| c.style)
            .and_then(|s| self.workbook.styles.get_style(s).ok())
            .unwrap_or_default()
    }

    /// The patch moving cell `at`'s own formatting to `style`, listing only the attributes that
    /// differ; `None` when it already holds it. A cell without a style of its own starts from the
    /// default, so formatting it inherits from its row or column is written into the cell, as under
    /// ordinal addressing.
    pub(crate) fn style_patch(
        &self,
        i: usize,
        id: SheetId,
        at: StableCellAddress,
        style: &Style,
    ) -> Option<Patch> {
        let (props, prev) = self.style_diff(i, &at, style)?;
        Some(Patch::SetCellStyle {
            sheet: id,
            at: CellTarget::Cell(at),
            props,
            ts: None,
            prev,
        })
    }

    /// The `(props, prev)` of [`Self::style_patch`], `None` when nothing differs.
    fn style_diff(
        &self,
        i: usize,
        at: &StableCellAddress,
        style: &Style,
    ) -> Option<(Vec<Property>, Vec<Property>)> {
        let own = self.cell_style_at(i, at).unwrap_or_default();
        let (props, prev) = Property::diff(&own, style);
        (!props.is_empty()).then_some((props, prev))
    }

    /// Collects the writes clearing the cell at `at`: the value tombstone, and the style either
    /// written back (the value write takes the cell with it) or cleared alongside it when `all`.
    ///
    /// Both registers are always written, even where there is nothing to clear: the stamps are what
    /// make a concurrent older write to the cell lose whichever order it arrives in.
    fn clear_cell(
        &self,
        i: usize,
        id: SheetId,
        at: StableCellAddress,
        all: bool,
        out: &mut ClearWrites,
    ) {
        let prev = self.cell_input(i, &at);
        let stored = self.cell_style_at(i, &at).unwrap_or_default();
        let parent = self.workbook.worksheets[i].index.parents.get(&at).copied();
        // A clear stamps every attribute, as it stamped the whole register, and a clear of the
        // formatting drops the named style too.
        let (props, prev_props) = if all {
            let mut props = Property::all(&Style::default());
            let mut prev_props = Property::all(&stored);
            if parent.is_some() {
                props.push(Property::StyleRef(None));
                prev_props.push(Property::StyleRef(parent));
            }
            (props, prev_props)
        } else {
            // Except what the cell inherits from its named style: stamped now, it would become
            // the cell's own and stop following the style. The style gives it back on apply.
            let reference = self.workbook.worksheets[i].style_guard(&at, PropKind::StyleRef);
            let reference = Some(reference).filter(|ts| *ts != Timestamp::ZERO);
            let inherited = self
                .inheritance(i, &at, reference.as_ref())
                .map(|(.., inherited)| inherited);
            let props: Vec<Property> = Property::all(&stored)
                .into_iter()
                .filter(|p| {
                    !inherited.is_some_and(|inherited| {
                        p.kind()
                            .category()
                            .is_some_and(|category| category.included(&inherited))
                    })
                })
                .collect();
            (props.clone(), props)
        };
        out.values.push((at.clone(), None, prev));
        if let Some(link) = self.workbook.worksheets[i].index.links.get(&at) {
            out.links.push(Patch::SetCellLink {
                sheet: id,
                at: at.clone(),
                link: None,
                prev: Some(link.clone()),
            });
        }
        out.styles.push((at, props, prev_props));
    }

    /// The patches clearing every cell the `area` actually holds, styles included when `all`.
    ///
    /// Only cells that exist are written, so a clear outranks a concurrent older write only where it
    /// could see one; a write to a coordinate absent here has no clear patch to lose to, anywhere.
    fn range_clear_patches(&self, area: &Area, all: bool) -> Result<Vec<Patch>, String> {
        if !self.can_clear_range(area)? {
            return Err("Cannot clear the range because it contains array formulas".to_string());
        }
        let id = self.sheet_of(area.sheet)?;
        let i = area.sheet as usize;
        let sheet = &self.workbook.worksheets[i];
        let mut clear = ClearWrites::default();
        for row in area.row..area.row + area.height {
            let Some(row_key) = Stable::row_at(&sheet.index, row) else {
                continue;
            };
            for column in area.column..area.column + area.width {
                let Some(col_key) = Stable::col_at(&sheet.index, column) else {
                    continue;
                };
                if sheet.cell(row, column).is_none() {
                    continue;
                }
                self.clear_cell(i, id, (row_key.clone(), col_key), all, &mut clear);
            }
        }
        Ok(clear.into_patches(id))
    }

    /// Validates that `(sheet, row, column)` is addressable, as the ordinal writers do.
    pub(crate) fn check_cell(&self, sheet: u32, row: i32, column: i32) -> Result<usize, String> {
        self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_row(row) || !is_valid_column_number(column) {
            return Err("Incorrect row or column".to_string());
        }
        Ok(i)
    }
}

/// Document mutation: the collaborative twin of the ordinal writers, patch by patch.
impl CollabModel<'_> {
    /// Re-binds every formula that references `name` by text - this can happen when i.e. formula
    /// references sheet name before that sheet was created.
    fn rebind_naming(&mut self, name: &str) {
        // The register holds every cell whose stream named it; nothing there, nothing to rebind.
        let Some(cells) = self.local.unresolved.remove(&name.to_uppercase()) else {
            return;
        };
        // Set order is fine: every write lands on its own register, and the mints are planned.
        let mut plan = MintPlan::default();
        let mut writes = Vec::new();
        for (id, at) in cells {
            let Some(i) = self.sheet_index(id) else {
                continue;
            };
            writes.extend(self.rebind_formula(i, &at, &mut plan));
            writes.extend(self.rebind_link(i, &at, &mut plan));
        }
        if writes.is_empty() {
            return;
        }
        let mut patches = self.mint_patches(&plan);
        patches.extend(writes);
        self.commit_local(patches);
    }

    /// The write re-binding the formula of cell `at`, if it has one that binds differently now.
    fn rebind_formula(
        &self,
        i: usize,
        at: &StableCellAddress,
        plan: &mut MintPlan,
    ) -> Option<Patch> {
        let sheet = &self.workbook.worksheets[i];
        // A cell on a row or column the index no longer holds has no ordinal to bind against.
        let (row, column) = sheet.ordinal(at)?;
        // An array anchor re-binds like any other formula cell; only its input variant differs.
        let cell = sheet.cell(row, column)?;
        let (f, cse) = match &*cell {
            Cell::ArrayFormula {
                f,
                kind: ArrayKind::Cse,
                r,
                ..
            } => (*f, Some(*r)),
            Cell::CellFormula { f, .. } | Cell::ArrayFormula { f, .. } => (*f, None),
            _ => return None,
        };
        let node = &self.parsed_formulas.get(i)?.get(f as usize)?.0;
        let stored = &sheet.index.formulas.get(f as usize)?.refs;
        let refs = self.rebind_slots(node, stored, i as u32, row, column, plan)?;
        let bound = StableFormula {
            text: sheet.shared_formulas.get(f as usize)?.clone(),
            refs,
        };
        let value = match cse {
            Some((width, height)) => CellInput::Cse {
                formula: bound,
                width,
                height,
            },
            None => Self::formula_input(node, bound),
        };
        Some(Patch::SetCellValue {
            sheet: sheet.sheet_id,
            at: CellTarget::Cell(at.clone()),
            value: Some(value),
            ts: None,
            prev: vec![self.cell_input(i, at)],
        })
    }

    /// Binds `nodes` leaf nodes against known `stored` refs.
    fn rebind_slots(
        &self,
        node: &Node,
        stored: &[StableRef],
        sheet: u32,
        row: i32,
        column: i32,
        plan: &mut MintPlan,
    ) -> Option<Vec<StableRef>> {
        let leaves = leaves(node);
        if leaves.len() != stored.len() {
            return None; // we cannot re-bind leaves if they don't match stored
        }
        let refs = (leaves.into_iter().zip(stored))
            .map(|(leaf, slot)| match slot {
                StableRef::Unresolved(_) => self.bind_leaf(leaf, sheet, row, column, plan),
                slot => Ok(slot.clone()),
            })
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        if refs != stored {
            Some(refs)
        } else {
            None // there were some problems during `bind_leaf`
        }
    }

    /// [`Self::rebind_formula`] for the cell's link: an internal location re-bound the same way.
    fn rebind_link(&self, i: usize, at: &StableCellAddress, plan: &mut MintPlan) -> Option<Patch> {
        let sheet = &self.workbook.worksheets[i];
        let StableLink::Internal { location, tooltip } = sheet.index.links.get(at)? else {
            return None;
        };
        let node = self.lower(&location.text, &location.refs, &Host::relative(0, 1, 1));
        let refs = self.rebind_slots(&node, &location.refs, 0, 1, 1, plan)?;
        let bound = StableFormula {
            text: location.text.clone(),
            refs,
        };
        Some(Patch::SetCellLink {
            sheet: sheet.sheet_id,
            at: at.clone(),
            link: Some(StableLink::Internal {
                location: bound,
                tooltip: tooltip.clone(),
            }),
            prev: Some(StableLink::Internal {
                location: location.clone(),
                tooltip: tooltip.clone(),
            }),
        })
    }

    /// Adds a sheet with an automatically generated name.
    pub fn new_sheet(&mut self) -> (String, u32) {
        let base_name = self.get_sheet_name();
        let base_name_uppercase = base_name.to_uppercase();
        let mut index = 1;
        while self
            .workbook
            .get_worksheet_names()
            .iter()
            .map(|s| s.to_uppercase())
            .any(|x| x == format!("{base_name_uppercase}{index}"))
        {
            index += 1;
        }
        let name = format!("{base_name}{index}");
        let id = self.new_sheet_id();
        self.commit_local(vec![Patch::AddSheet {
            id,
            name: name.clone(),
            position: self.sheet_position(),
            content: None,
        }]);
        self.rebind_naming(&name);
        let at = self.get_sheet_index_by_sheet_id(id).unwrap_or_default();
        self.evaluate();
        (name, at)
    }

    pub fn add_sheet(&mut self, name: &str) -> Result<(), String> {
        self.insert_sheet(name, self.workbook.worksheets.len() as u32, None)
    }

    pub fn insert_sheet(
        &mut self,
        name: &str,
        sheet_index: u32,
        sheet_id: Option<u32>,
    ) -> Result<(), String> {
        if !is_valid_sheet_name(name) {
            return Err(format!("Invalid name for a sheet: '{name}'"));
        }
        if self
            .workbook
            .get_worksheet_names()
            .iter()
            .map(|s| s.to_uppercase())
            .any(|x| x == name.to_uppercase())
        {
            return Err("A worksheet already exists with that name".to_string());
        }
        if sheet_index as usize > self.workbook.worksheets.len() {
            return Err("Sheet index out of range".to_string());
        }
        let id = match sheet_id {
            // Existence guards outlive their sheet, so a dead id can never be handed out again.
            Some(id)
                if id == 0
                    || self.workbook.worksheets.iter().any(|ws| ws.sheet_id == id)
                    || self.workbook.meta.sheet_existence.contains_key(&id) =>
            {
                return Err(format!("Sheet id {id} is not available"));
            }
            Some(id) => id,
            None => self.new_sheet_id(),
        };
        let position = self.insert_position(sheet_index as usize)?;
        self.commit_local(vec![Patch::AddSheet {
            id,
            name: name.to_string(),
            position,
            content: None,
        }]);
        self.rebind_naming(name);
        self.evaluate();
        Ok(())
    }

    /// Moves the sheet at `sheet_index` so it sits at `new_index`.
    pub fn move_sheet(&mut self, sheet_index: u32, new_index: u32) -> Result<(), String> {
        let sheet_count = self.workbook.worksheets.len() as u32;
        if sheet_index >= sheet_count {
            return Err("Sheet index too large".to_string());
        }
        if new_index >= sheet_count {
            return Err("Target sheet index too large".to_string());
        }
        if sheet_index == new_index {
            return Ok(());
        }
        let nil = FractionalKey::NULL;
        // The neighbours in the order without the moved sheet.
        let others: Vec<&FractionalKey> = (0..sheet_count as usize)
            .filter(|&i| i != sheet_index as usize)
            .map(|i| self.sheet_ordering_key(i).unwrap_or(&nil))
            .collect();
        let lo = (new_index as usize)
            .checked_sub(1)
            .map_or(&nil, |i| others[i]);
        let hi = others.get(new_index as usize).copied().unwrap_or(&nil);
        let position = self.position_between(lo, hi)?;
        self.commit_sheet_property(sheet_index, SheetProperty::Position(position))
    }

    /// Sets a cell as if a user had typed `value` into it.
    pub fn set_user_input(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: String,
    ) -> Result<(), String> {
        self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_row(row) || !is_valid_column_number(column) {
            return Err("Row or column is outside valid range.".to_string());
        }
        // A covered cell shows the anchor's content: it is not editable, as in the ordinal model.
        if let Some(m) = self.workbook.worksheets[i].merged_cell_containing(row, column) {
            if (m.row, m.column) != (row, column) {
                return Err("Cannot edit a cell that is part of a merged cell".to_string());
            }
        }
        self.prepare_local_write(sheet, row, column)?;
        let style = self.get_style_for_cell(sheet, row, column)?;
        let patches = self.input_patches(sheet, row, column, &value, style)?;
        self.commit_local(patches);
        Ok(())
    }

    /// The patches writing `value` into a cell as typed, style and auto-link included, without
    /// committing them.
    pub(crate) fn input_patches(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: &str,
        style: Style,
    ) -> Result<Vec<Patch>, String> {
        let i = sheet as usize;
        let id = self.sheet_of(sheet)?;
        let mut plan = MintPlan::default();
        let (input, mut style) =
            self.classify_input(sheet, row, column, value, style, &mut plan)?;
        let link = self.auto_link(i, id, row, column, value, &input, &mut style);
        // Whatever the formula names has to exist before the write that names it.
        let mut patches = self.mint_patches(&plan);
        patches.extend(self.write_patches(sheet, row, column, input, style)?);
        patches.extend(link);
        Ok(patches)
    }

    /// The link typed text attaches when it looks like a URL or an email, as
    /// `Model::auto_link_cell` does; a quote prefix prevents it. A new link also puts the link
    /// style on `style`, so it lands in the same write. `None` when nothing links.
    #[allow(clippy::too_many_arguments)]
    fn auto_link(
        &self,
        i: usize,
        id: SheetId,
        row: i32,
        column: i32,
        value: &str,
        input: &Option<CellInput>,
        style: &mut Style,
    ) -> Option<Patch> {
        if !matches!(input, Some(CellInput::Text(_))) || style.quote_prefix {
            return None;
        }
        let target = detect_link_target(value)?;
        let prev = self.stored_link(i, row, column);
        if prev.is_none() {
            style.font.u = true;
            style.font.color = Color::Theme(THEME_COLOR_HYPERLINK, 0.0);
        }
        // The value write mints whatever the cell needs; these are the same keys.
        let (at, _) = self.resolve_cell(i, id, row, column);
        Some(Patch::SetCellLink {
            sheet: id,
            at,
            link: Some(StableLink::External {
                target,
                tooltip: None,
            }),
            prev,
        })
    }

    /// Clears the contents of a cell, keeping its formatting.
    pub fn cell_clear_contents(&mut self, sheet: u32, row: i32, column: i32) -> Result<(), String> {
        self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let style = self.get_style_for_cell(sheet, row, column)?;
        let patches = self.write_patches(sheet, row, column, None, style)?;
        self.commit_local(patches);
        Ok(())
    }

    /// Updates a cell with text, quoting it if it would otherwise read as something else.
    pub fn update_cell_with_text(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: &str,
    ) -> Result<(), String> {
        self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let mut style = self.get_style_for_cell(sheet, row, column)?;
        style.quote_prefix = common::value_needs_quoting(value, self.language);
        let input = Some(CellInput::Text(value.to_string()));
        let patches = self.write_patches(sheet, row, column, input, style)?;
        self.commit_local(patches);
        Ok(())
    }

    /// Updates a cell with a boolean. The style is unchanged bar the quote prefix.
    pub fn update_cell_with_bool(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: bool,
    ) -> Result<(), String> {
        self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let mut style = self.get_style_for_cell(sheet, row, column)?;
        style.quote_prefix = false;
        let patches =
            self.write_patches(sheet, row, column, Some(CellInput::Boolean(value)), style)?;
        self.commit_local(patches);
        Ok(())
    }

    /// Updates a cell with a number. The style is unchanged bar the quote prefix.
    pub fn update_cell_with_number(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        value: f64,
    ) -> Result<(), String> {
        // No cell holds a number that is not finite, as `Worksheet::set_cell_with_number` says.
        if !value.is_finite() {
            return Err(format!("A cell cannot hold the number {value}"));
        }
        self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let mut style = self.get_style_for_cell(sheet, row, column)?;
        style.quote_prefix = false;
        let patches =
            self.write_patches(sheet, row, column, Some(CellInput::Number(value)), style)?;
        self.commit_local(patches);
        Ok(())
    }

    /// Updates a cell with a formula, which must start with `=`.
    pub fn update_cell_with_formula(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        formula: String,
    ) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let mut style = self.get_style_for_cell(sheet, row, column)?;
        style.quote_prefix = false;
        let Some(body) = self.formula_without_prefix(&formula) else {
            return Err(format!("\"{formula}\" is not a valid formula"));
        };
        let body = body.to_string();
        let node = self.parse_at(i, row, column, &body);
        let mut plan = MintPlan::default();
        let bound = self
            .bind_formula(&node, sheet, row, column, &mut plan)
            .map_err(|err| format!("Invalid formula: {err}"))?;
        let mut patches = self.mint_patches(&plan);
        let input = Self::formula_input(&node, bound);
        patches.extend(self.write_patches(sheet, row, column, Some(input), style)?);
        self.commit_local(patches);
        Ok(())
    }

    /// Clears a cell's contents *and* its formatting.
    pub fn cell_clear_all(&mut self, sheet: u32, row: i32, column: i32) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        self.prepare_local_write(sheet, row, column)?;
        let id = self.sheet_of(sheet)?;
        let (at, mut patches) = self.resolve_cell(i, id, row, column);
        let mut clear = ClearWrites::default();
        self.clear_cell(i, id, at, true, &mut clear);
        patches.extend(clear.into_patches(id));
        self.commit_local(patches);
        Ok(())
    }

    /// Sets a CSE (legacy) array formula over the `width` × `height` range anchored at (`row`,
    /// `column`). In collab model CSE is modeled similar to dynamic spills.
    pub fn set_user_array_formula(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        width: i32,
        height: i32,
        value: &str,
    ) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        if width < 1
            || height < 1
            || width > LAST_COLUMN - column + 1
            || height > LAST_ROW - row + 1
        {
            return Err("Invalid array formula range".to_string());
        }
        let (last_row, last_column) = (row + height - 1, column + width - 1);
        if self.workbook.worksheets[i]
            .merged_cells
            .iter()
            .any(|m| m.intersects(row, column, width, height))
        {
            return Err("Cannot set an array formula over merged cells".to_string());
        }
        self.prepare_local_write(sheet, row, column)?;
        let Some(formula) = value.strip_prefix('=') else {
            let mut patches = Vec::new();
            for r in row..=last_row {
                for c in column..=last_column {
                    let style = self.get_style_for_cell(sheet, r, c)?;
                    patches.extend(self.input_patches(sheet, r, c, value, style)?);
                }
            }
            self.commit_local(patches);
            return Ok(());
        };
        // A CSE array whatever static analysis says: `=1+1` over a range fills the range.
        let node = self.parse_at(i, row, column, formula);
        let mut style = self.get_style_for_cell(sheet, row, column)?;
        style.quote_prefix = false;
        let cell = CellReferenceIndex { sheet, row, column };
        if let Some(units) = self.compute_node_units(&node, &cell) {
            style.num_fmt = units.get_num_fmt();
        }
        let mut plan = MintPlan::default();
        let bound = self
            .bind_formula(&node, sheet, row, column, &mut plan)
            .map_err(|err| format!("Invalid formula: {err}"))?;
        let mut patches = self.mint_patches(&plan);
        let input = CellInput::Cse {
            formula: bound,
            width,
            height,
        };
        patches.extend(self.write_patches(sheet, row, column, Some(input), style)?);
        // A covered cell holding nothing authored needs no write, and no key.
        let id = self.sheet_of(sheet)?;
        let mut clear = ClearWrites::default();
        for r in row..=last_row {
            for c in column..=last_column {
                if (r, c) == (row, column) {
                    continue;
                }
                let index = &self.workbook.worksheets[i].index;
                let (Some(row_key), Some(col_key)) =
                    (Stable::row_at(index, r), Stable::col_at(index, c))
                else {
                    continue;
                };
                let at = (row_key, col_key);
                if self.cell_input(i, &at).is_none() {
                    continue;
                }
                self.clear_cell(i, id, at, false, &mut clear);
            }
        }
        for (_, props, _) in &mut clear.styles {
            for prop in props.iter_mut() {
                if let Property::QuotePrefix(quoted) = prop {
                    *quoted = false;
                }
            }
        }
        patches.extend(clear.into_patches(id));
        self.commit_local(patches);
        Ok(())
    }

    /// The twin of `Model::prepare_cell_for_user_input` for a local write into (`sheet`, `row`,
    /// `column`). Checks if CSE and dynamic spills are allowed.
    fn prepare_local_write(&mut self, sheet: u32, row: i32, column: i32) -> Result<(), String> {
        let i = sheet as usize;
        match self.get_cell_structure(sheet, row, column)? {
            CellStructure::SingleCell => {}
            CellStructure::ArrayFormula {
                range: (width, height),
            } => {
                if width > 1 || height > 1 {
                    return Err(
                        "Cannot write in a cell that is part of an array formula".to_string()
                    );
                }
            }
            CellStructure::SpillArray { .. } => {
                return Err("Cannot write in a cell that is part of an array formula".to_string());
            }
            CellStructure::DynamicFormula { range } => {
                remove_spill(&mut self.workbook.worksheets[i], (row, column), range);
            }
            CellStructure::SpillDynamic { anchor, range } => {
                let ws = &mut self.workbook.worksheets[i];
                remove_spill(ws, anchor, range);
                // Re-spills on the next evaluation, as the ordinal anchor does.
                if let Some(Cell::ArrayFormula { r, v, .. }) = ws.cell_mut(anchor.0, anchor.1) {
                    *r = (1, 1);
                    *v = FormulaValue::Unevaluated;
                }
            }
        }
        Ok(())
    }

    /// Removes the content of every cell in the range but leaves the style.
    ///
    /// A coordinate that held nothing stays absent, where upstream materializes an `EmptyCell` for
    /// it: display-identical, but the two models hold different cell counts.
    pub fn range_clear_contents(&mut self, area: &Area) -> Result<(), String> {
        let patches = self.range_clear_patches(area, false)?;
        if !patches.is_empty() {
            self.commit_local(patches);
        }
        Ok(())
    }

    /// Removes both content and style from every cell in the range.
    pub fn range_clear_all(&mut self, area: &Area) -> Result<(), String> {
        let patches = self.range_clear_patches(area, true)?;
        if !patches.is_empty() {
            self.commit_local(patches);
        }
        Ok(())
    }

    /// Removes the style of every materialized cell in the range but keeps the content. A
    /// whole-column or whole-row range also clears the column's or row's own style, as upstream
    /// does.
    ///
    /// A coordinate that holds nothing is left alone, where upstream materializes a
    /// default-styled cell for it.
    pub fn range_clear_formatting(&mut self, area: &Area) -> Result<(), String> {
        let id = self.sheet_of(area.sheet)?;
        let i = area.sheet as usize;
        let mut patches = Vec::new();
        let entire_column = area.row == 1 && area.height == LAST_ROW;
        let entire_row = area.column == 1 && area.width == LAST_COLUMN;
        if entire_column {
            for column in area.column..area.column + area.width {
                let index = &self.workbook.worksheets[i].index;
                let Some(key) = Stable::col_at(index, column) else {
                    continue;
                };
                let styled = self.workbook.worksheets[i]
                    .index
                    .col_spans
                    .get(&(key.clone(), key.clone()))
                    .is_some_and(|c| c.style.is_some());
                let own = self.col_own_style(i, &key);
                if styled {
                    patches.push(Patch::SetColumnSpan {
                        sheet: id,
                        span: (key.clone(), key),
                        props: Property::all(&Style::default()),
                        ts: None,
                        prev: Property::all(&own),
                    });
                }
            }
        } else if entire_row {
            let mut rows = Vec::new();
            for row in area.row..area.row + area.height {
                let index = &self.workbook.worksheets[i].index;
                let Some(key) = Stable::row_at(index, row) else {
                    continue;
                };
                let styled = self.workbook.worksheets[i]
                    .row_by_key(&key)
                    .is_some_and(|r| r.custom_format);
                let own = self.row_own_style(i, &key);
                if styled {
                    rows.push((key, Property::all(&Style::default()), Property::all(&own)));
                }
            }
            patches.extend(group_row_props(id, rows));
        }
        // Only the cells that exist: a whole-column range covers the sheet, not the grid.
        let sheet = &self.workbook.worksheets[i];
        let mut cells: Vec<StableCellAddress> = Vec::new();
        let last_column = area.column + area.width - 1;
        for row in sheet.sheet_data.rows() {
            if !(area.row..area.row + area.height).contains(&row) {
                continue;
            }
            let Some(row_key) = Stable::row_at(&sheet.index, row) else {
                continue;
            };
            let row_cells = sheet
                .sheet_data
                .cells_in_row_between(row, area.column, last_column);
            for (column, _) in row_cells {
                if let Some(column_key) = Stable::col_at(&sheet.index, column) {
                    cells.push((row_key.clone(), column_key));
                }
            }
        }
        // In key order, as the patches always were.
        cells.sort();
        let mut writes = Vec::with_capacity(cells.len());
        for at in cells {
            let Some(prev) = self.cell_style_at(i, &at) else {
                continue; // nothing to clear
            };
            let (mut props, mut prev) = (Property::all(&Style::default()), Property::all(&prev));
            // The named style goes too, as upstream's reset to the default index drops it.
            let parent = self.workbook.worksheets[i].index.parents.get(&at).copied();
            if parent.is_some() {
                props.push(Property::StyleRef(None));
                prev.push(Property::StyleRef(parent));
            }
            writes.push((at, props, prev));
        }
        patches.extend(group_cell_styles(id, writes));
        if !patches.is_empty() {
            self.commit_local(patches);
        }
        Ok(())
    }

    /// The write styling the cell at `at` with `style_path` = `value`, applied on top of the style
    /// the cell reads with today. A cell already storing the resulting style gets no write.
    fn style_cell_write(
        &self,
        i: usize,
        at: StableCellAddress,
        cell: (i32, i32),
        style: (&str, &str),
        writes: &mut Vec<StyleWrite>,
    ) -> Result<(), String> {
        let (row, column) = cell;
        let old = self.get_style_for_cell(i as u32, row, column)?;
        let new = update_style(&old, style.0, style.1)?;
        if let Some((props, prev)) = self.style_diff(i, &at, &new) {
            writes.push((at, props, prev));
        }
        Ok(())
    }

    pub fn update_range_style(
        &mut self,
        area: &Area,
        style_path: &str,
        value: &str,
    ) -> Result<(), String> {
        let id = self.sheet_of(area.sheet)?;
        let i = area.sheet as usize;
        // Keys that have to exist first, kept apart from the writes so a no-op mints nothing.
        let mut mints = Vec::new();
        let mut writes = Vec::new();
        let mut rows = Vec::new();
        let mut cells = Vec::new();
        let entire_column = area.row == 1 && area.height == LAST_ROW;
        let entire_row = area.column == 1 && area.width == LAST_COLUMN;
        if entire_column {
            let sheet = &self.workbook.worksheets[i];
            let styled_rows: Vec<i32> = sheet.rows.iter().map(|r| r.r).collect();
            let data_rows = sheet.sheet_data.rows();
            for column in area.column..area.column + area.width {
                let old = self
                    .get_column_style(area.sheet, column)?
                    .unwrap_or_default();
                let new = update_style(&old, style_path, value)?;
                let col_key = self.col_key(i, id, column, &mut mints);
                let (props, prev) = Property::diff(&old, &new);
                if !props.is_empty() {
                    writes.push(Patch::SetColumnSpan {
                        sheet: id,
                        span: (col_key.clone(), col_key.clone()),
                        props,
                        ts: None,
                        prev,
                    });
                }
                // The cells the column actually holds, plus the ones sitting on a styled row. A
                // spill is no authored cell.
                let sheet = &self.workbook.worksheets[i];
                let mut rows = styled_rows.clone();
                rows.extend(data_rows.iter().copied().filter(|&row| {
                    sheet
                        .sheet_data
                        .cell(row, column)
                        .is_some_and(|cell| !matches!(*cell, Cell::SpillCell { .. }))
                }));
                rows.sort();
                rows.dedup();
                for row in rows {
                    let Some(row_key) = Stable::row_at(&self.workbook.worksheets[i].index, row)
                    else {
                        continue;
                    };
                    let at = (row_key, col_key.clone());
                    self.style_cell_write(i, at, (row, column), (style_path, value), &mut cells)?;
                }
            }
        } else if entire_row {
            let sheet = &self.workbook.worksheets[i];
            let mut styled_columns: Vec<i32> = Vec::new();
            // Within the index: a column past its tail holds no cell to restyle.
            let len = sheet.index.cols.len() as i32;
            for col in &sheet.cols {
                styled_columns.extend(col.min..=col.max.min(len));
            }
            for row in area.row..area.row + area.height {
                let row_key = self.row_key(i, id, row, &mut mints);
                // The cells the row actually holds, plus the ones sitting on a styled column.
                let sheet = &self.workbook.worksheets[i];
                let mut columns = styled_columns.clone();
                for (column, cell) in sheet.sheet_data.cells_in_row(row) {
                    if !matches!(*cell, Cell::SpillCell { .. }) {
                        columns.push(column);
                    }
                }
                columns.sort();
                columns.dedup();
                for column in columns {
                    let Some(col_key) = Stable::col_at(&self.workbook.worksheets[i].index, column)
                    else {
                        continue;
                    };
                    let at = (row_key.clone(), col_key);
                    self.style_cell_write(i, at, (row, column), (style_path, value), &mut cells)?;
                }
                // The row's own style, emitted ahead of the packed cell writes.
                let old = self.row_own_style(i, &row_key);
                let new = update_style(&old, style_path, value)?;
                let (props, prev) = Property::diff(&old, &new);
                if !props.is_empty() {
                    rows.push((row_key, props, prev));
                }
            }
        } else if area.height > 0 && area.width > 0 {
            // Every cell of the rectangle, materialized as upstream materializes it.
            let rows = self.row_keys(i, id, area.row, area.row + area.height - 1, &mut mints);
            let cols = self.col_keys(i, id, area.column, area.column + area.width - 1, &mut mints);
            for (r, row_key) in rows.iter().enumerate() {
                for (c, col_key) in cols.iter().enumerate() {
                    let cell = (area.row + r as i32, area.column + c as i32);
                    let at = (row_key.clone(), col_key.clone());
                    self.style_cell_write(i, at, cell, (style_path, value), &mut cells)?;
                }
            }
        }
        if !writes.is_empty() || !rows.is_empty() || !cells.is_empty() {
            mints.extend(writes);
            mints.extend(group_row_props(id, rows));
            mints.extend(group_cell_styles(id, cells));
            self.commit_local(mints);
        }
        Ok(())
    }

    /// Sets the style of a cell.
    pub fn set_cell_style(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        style: &Style,
    ) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        let id = self.sheet_of(sheet)?;
        let (at, mut patches) = self.resolve_cell(i, id, row, column);
        let Some(write) = self.style_patch(i, id, at, style) else {
            return Ok(()); // nothing changed, and so nothing minted either
        };
        patches.push(write);
        self.commit_local(patches);
        Ok(())
    }

    /// Sets the named style `style_name` on a cell: parents the cell to the style and stamps the
    /// categories the style includes, the rest staying the cell's own.
    pub fn set_cell_style_by_name(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        style_name: &str,
    ) -> Result<(), String> {
        let area = Area {
            sheet,
            row,
            column,
            width: 1,
            height: 1,
        };
        self.set_range_style_by_name(&area, style_name)
    }

    /// [`Self::set_cell_style_by_name`] on every cell of `area`, as one commit.
    pub fn set_range_style_by_name(&mut self, area: &Area, style_name: &str) -> Result<(), String> {
        // Two tables: the registers hold every authored style and the derived table those plus the
        // built-ins no register owns.
        let (reference, style, includes) = match self.style_id_by_name(style_name) {
            Ok(style_id) => {
                let definition = self
                    .definition_of(style_id)
                    .ok_or_else(|| format!("Style '{style_name}' not found"))?;
                (Some(style_id), definition.style, definition.includes)
            }
            Err(_) => (
                None,
                self.workbook.styles.get_style_by_name(style_name)?,
                StyleIncludes::default(),
            ),
        };
        if area.width < 1 || area.height < 1 {
            return Ok(());
        }
        let (last_row, last_column) = (area.row + area.height - 1, area.column + area.width - 1);
        let i = self.check_cell(area.sheet, area.row, area.column)?;
        self.check_cell(area.sheet, last_row, last_column)?;
        let id = self.sheet_of(area.sheet)?;
        let mut patches = Vec::new();
        let rows = self.row_keys(i, id, area.row, last_row, &mut patches);
        let cols = self.col_keys(i, id, area.column, last_column, &mut patches);
        // A quote prefix belongs to no category: the cell's own state, which applying a name keeps.
        let kinds: Vec<PropKind> = (PropKind::STYLE.into_iter())
            .filter(|kind| {
                kind.category()
                    .is_some_and(|category| category.included(&includes))
            })
            .collect();
        let mut props = vec![Property::StyleRef(reference)];
        for &kind in &kinds {
            props.extend(Property::read(&style, kind));
        }
        let mut writes = Vec::with_capacity(rows.len() * cols.len());
        for row_key in &rows {
            for col_key in &cols {
                let at = (row_key.clone(), col_key.clone());
                let current = self.cell_style_at(i, &at).unwrap_or_default();
                let parent = self.workbook.worksheets[i].index.parents.get(&at).copied();
                let mut prev = vec![Property::StyleRef(parent)];
                for &kind in &kinds {
                    prev.extend(Property::read(&current, kind));
                }
                writes.push((at, props.clone(), prev));
            }
        }
        patches.extend(group_cell_styles(id, writes));
        self.commit_local(patches);
        Ok(())
    }

    /// Copies a cell's style onto another cell. The source style is the effective one, so a style
    /// the source only inherits from its row or column still lands on the destination cell itself.
    pub fn copy_cell_style(
        &mut self,
        source: (u32, i32, i32),
        destination: (u32, i32, i32),
    ) -> Result<(), String> {
        let style = self.get_style_for_cell(source.0, source.1, source.2)?;
        self.set_cell_style(destination.0, destination.1, destination.2, &style)
    }

    /// Changes the height of a row.
    pub fn set_row_height(&mut self, sheet: u32, row: i32, height: f64) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_row(row) {
            return Err(format!("Row number '{row}' is not valid."));
        }
        if height < 0.0 {
            return Err(format!("Can not set a negative height: {height}"));
        }
        let property = Property::Height(height / ROW_HEIGHT_FACTOR);

        let at = Stable::row_at(&self.workbook.worksheets[i].index, row);
        let prev = self.row_property(i, at.as_ref(), PropKind::Height);
        if prev.as_ref() == Some(&property) {
            return Ok(()); // identity modification
        }
        let mut patches = Vec::new();
        let key = self.row_key(i, id, row, &mut patches);
        patches.push(Patch::SetRowProperty {
            sheet: id,
            rows: KeyList(smallvec![key]),
            props: vec![property],
            ts: None,
            prev: prev.into_iter().collect(),
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Changes the hidden status of a row.
    pub fn set_row_hidden(&mut self, sheet: u32, row: i32, hidden: bool) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_row(row) {
            return Err(format!("Row number '{row}' is not valid."));
        }
        let property = Property::Hidden(hidden);
        let at = Stable::row_at(&self.workbook.worksheets[i].index, row);
        let prev = self.row_property(i, at.as_ref(), PropKind::Hidden);
        if prev.as_ref() == Some(&property) {
            return Ok(()); // identity change
        }
        let mut patches = Vec::new();
        let key = self.row_key(i, id, row, &mut patches);
        patches.push(Patch::SetRowProperty {
            sheet: id,
            rows: KeyList(smallvec![key]),
            props: vec![property],
            ts: None,
            prev: prev.into_iter().collect(),
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Sets the style of a whole row.
    pub fn set_row_style(&mut self, sheet: u32, row: i32, style: &Style) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_row(row) {
            return Err(format!("Row number '{row}' is not valid."));
        }
        let mut patches = Vec::new();
        let key = self.row_key(i, id, row, &mut patches);
        let old = self.row_own_style(i, &key);
        let (props, prev) = Property::diff(&old, style);
        patches.push(Patch::SetRowProperty {
            sheet: id,
            rows: KeyList(smallvec![key]),
            props,
            ts: None,
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Resets a row's style to the default, if it has one.
    pub fn delete_row_style(&mut self, sheet: u32, row: i32) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        // No row validation, mirroring the ordinal model — which validates the column but not the row.
        let Some(key) = Stable::row_at(&self.workbook.worksheets[i].index, row) else {
            return Ok(());
        };
        let styled = self.workbook.worksheets[i]
            .row_by_key(&key)
            .is_some_and(|r| r.custom_format);
        if !styled {
            return Ok(());
        }
        let own = self.row_own_style(i, &key);
        self.commit_local(vec![Patch::SetRowProperty {
            sheet: id,
            rows: KeyList(smallvec![key]),
            props: Property::all(&Style::default()),
            ts: None,
            prev: Property::all(&own),
        }]);
        Ok(())
    }

    /// Writes a single-column property. v1 writes points, never spans: see the shattering
    /// paragraph in [`patch`](crate::collab::patch).
    fn commit_column_property(
        &mut self,
        sheet: u32,
        column: i32,
        property: Property,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_column_number(column) {
            return Err(format!("Column number '{column}' is not valid."));
        }
        if self.col_effective(i, column, property.kind()).as_ref() == Some(&property) {
            return Ok(());
        }
        let mut patches = Vec::new();
        let key = self.col_key(i, id, column, &mut patches);
        let prev = self.col_prev(i, &key, property.kind());
        patches.push(Patch::SetColumnSpan {
            sheet: id,
            span: (key.clone(), key),
            props: vec![property],
            ts: None,
            prev: prev.into_iter().collect(),
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Changes the width of a column.
    pub fn set_column_width(&mut self, sheet: u32, column: i32, width: f64) -> Result<(), String> {
        if width < 0.0 {
            return Err(format!("Can not set a negative width: {width}"));
        }
        let property = Property::Width(width / COLUMN_WIDTH_FACTOR);
        self.commit_column_property(sheet, column, property)
    }

    /// Changes the hidden status of a column.
    pub fn set_column_hidden(
        &mut self,
        sheet: u32,
        column: i32,
        hidden: bool,
    ) -> Result<(), String> {
        self.commit_column_property(sheet, column, Property::Hidden(hidden))
    }

    /// Sets the style of a whole column.
    pub fn set_column_style(
        &mut self,
        sheet: u32,
        column: i32,
        style: &Style,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_column_number(column) {
            return Err(format!("Column number '{column}' is not valid."));
        }
        let mut patches = Vec::new();
        let key = self.col_key(i, id, column, &mut patches);
        let old = self.col_own_style(i, &key);
        let (props, prev) = Property::diff(&old, style);
        if props.is_empty() {
            return Ok(());
        }
        patches.push(Patch::SetColumnSpan {
            sheet: id,
            span: (key.clone(), key),
            props,
            ts: None,
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Resets a column's style to the default, if it has one.
    pub fn delete_column_style(&mut self, sheet: u32, column: i32) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let Some(key) = Stable::col_at(&self.workbook.worksheets[i].index, column) else {
            return Ok(());
        };
        let styled = self.workbook.worksheets[i]
            .index
            .col_spans
            .get(&(key.clone(), key.clone()))
            .is_some_and(|c| c.style.is_some());
        if !styled {
            return Ok(());
        }
        let own = self.col_own_style(i, &key);
        self.commit_local(vec![Patch::SetColumnSpan {
            sheet: id,
            span: (key.clone(), key),
            props: Property::all(&Style::default()),
            ts: None,
            prev: Property::all(&own),
        }]);
        Ok(())
    }

    /// One commit writing `property` to every row in `start..=end`. Rows already holding it are
    /// skipped; if that leaves nothing to write, nothing is committed.
    fn commit_row_span(
        &mut self,
        sheet: u32,
        start: i32,
        end: i32,
        property: Property,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        for row in [start, end] {
            if !is_valid_row(row) {
                return Err(format!("Row number '{row}' is not valid."));
            }
        }
        let mut patches = Vec::new();
        let keys = self.row_keys(i, id, start, end, &mut patches);
        let mut writes = Vec::new();
        for key in keys {
            let prev = self.row_property(i, Some(&key), property.kind());
            if prev.as_ref() == Some(&property) {
                continue; // identity modification
            }
            writes.push((key, vec![property.clone()], prev.into_iter().collect()));
        }
        if writes.is_empty() {
            return Ok(());
        }
        patches.extend(group_row_props(id, writes));
        self.commit_local(patches);
        Ok(())
    }

    /// [`Self::commit_row_span`] for columns. v1 writes points, never spans.
    fn commit_col_span(
        &mut self,
        sheet: u32,
        start: i32,
        end: i32,
        property: Property,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        for column in [start, end] {
            if !is_valid_column_number(column) {
                return Err(format!("Column number '{column}' is not valid."));
            }
        }
        let mut patches = Vec::new();
        let keys = self.col_keys(i, id, start, end, &mut patches);
        let mut writes = Vec::new();
        for (offset, key) in keys.into_iter().enumerate() {
            if self
                .col_effective(i, start + offset as i32, property.kind())
                .as_ref()
                == Some(&property)
            {
                continue; // identity modification
            }
            let prev = self.col_prev(i, &key, property.kind());
            writes.push(Patch::SetColumnSpan {
                sheet: id,
                span: (key.clone(), key),
                props: vec![property.clone()],
                ts: None,
                prev: prev.into_iter().collect(),
            });
        }
        if writes.is_empty() {
            return Ok(());
        }
        patches.extend(writes);
        self.commit_local(patches);
        Ok(())
    }

    /// Changes the height of every row in `row_start..=row_end`, in one commit.
    pub fn set_rows_height(
        &mut self,
        sheet: u32,
        row_start: i32,
        row_end: i32,
        height: f64,
    ) -> Result<(), String> {
        if height < 0.0 {
            return Err(format!("Can not set a negative height: {height}"));
        }
        self.commit_row_span(
            sheet,
            row_start,
            row_end,
            Property::Height(height / ROW_HEIGHT_FACTOR),
        )
    }

    /// Changes the hidden status of every row in `row_start..=row_end`, in one commit.
    pub fn set_rows_hidden(
        &mut self,
        sheet: u32,
        row_start: i32,
        row_end: i32,
        hidden: bool,
    ) -> Result<(), String> {
        self.commit_row_span(sheet, row_start, row_end, Property::Hidden(hidden))
    }

    /// Changes the width of every column in `column_start..=column_end`, in one commit.
    pub fn set_columns_width(
        &mut self,
        sheet: u32,
        column_start: i32,
        column_end: i32,
        width: f64,
    ) -> Result<(), String> {
        if width < 0.0 {
            return Err(format!("Can not set a negative width: {width}"));
        }
        self.commit_col_span(
            sheet,
            column_start,
            column_end,
            Property::Width(width / COLUMN_WIDTH_FACTOR),
        )
    }

    /// Changes the hidden status of every column in `column_start..=column_end`, in one commit.
    pub fn set_columns_hidden(
        &mut self,
        sheet: u32,
        column_start: i32,
        column_end: i32,
        hidden: bool,
    ) -> Result<(), String> {
        self.commit_col_span(sheet, column_start, column_end, Property::Hidden(hidden))
    }

    /// Writes a sheet-scoped property, validating nothing beyond the sheet existing.
    fn commit_sheet_property(&mut self, sheet: u32, property: SheetProperty) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let prev = match self.sheet_prev(i, property.kind()) {
            Some(prev) if prev == property => return Ok(()), // identity change
            prev => prev,
        };
        self.commit_local(vec![Patch::SetSheetProperty {
            sheet: id,
            property,
            prev,
        }]);
        Ok(())
    }

    /// Sets the color of the sheet tab.
    pub fn set_sheet_color(&mut self, sheet: u32, color: &Color) -> Result<(), String> {
        self.commit_sheet_property(sheet, SheetProperty::Color(color.clone()))
    }

    /// Changes the visibility of a sheet.
    pub fn set_sheet_state(&mut self, sheet: u32, state: SheetState) -> Result<(), String> {
        self.commit_sheet_property(sheet, SheetProperty::State(state))
    }

    /// Makes the grid lines visible (`true`) or hidden (`false`).
    pub fn set_show_grid_lines(&mut self, sheet: u32, show: bool) -> Result<(), String> {
        self.commit_sheet_property(sheet, SheetProperty::ShowGridLines(show))
    }

    /// Freezes the first `frozen_rows` rows of a sheet.
    pub fn set_frozen_rows(&mut self, sheet: u32, frozen_rows: i32) -> Result<(), String> {
        if self.workbook.worksheets.get(sheet as usize).is_none() {
            return Err("Invalid sheet".to_string());
        }
        if frozen_rows < 0 {
            return Err("Frozen rows cannot be negative".to_string());
        }
        if frozen_rows >= LAST_ROW {
            return Err("Too many rows".to_string());
        }
        self.commit_sheet_property(sheet, SheetProperty::FrozenRows(frozen_rows))
    }

    /// Freezes the first `frozen_columns` columns of a sheet.
    pub fn set_frozen_columns(&mut self, sheet: u32, frozen_columns: i32) -> Result<(), String> {
        if self.workbook.worksheets.get(sheet as usize).is_none() {
            return Err("Invalid sheet".to_string());
        }
        if frozen_columns < 0 {
            return Err("Frozen columns cannot be negative".to_string());
        }
        if frozen_columns >= LAST_COLUMN {
            return Err("Too many columns".to_string());
        }
        self.commit_sheet_property(sheet, SheetProperty::FrozenColumns(frozen_columns))
    }

    /// Merges or unmerges the cells an ordinal rectangle covers.
    pub fn set_merged_range(
        &mut self,
        sheet: u32,
        range: &RangeRef,
        merged: bool,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        // The current state, resolved without minting: a corner the index does not hold cannot be
        // part of a stored merge, so the range is simply not merged.
        let prev = match self.resolved_range(i, range) {
            Some(r) => (self.workbook.worksheets[i].index.merges)
                .binary_search(&r)
                .is_ok(),
            _ => false,
        };
        // Merging what is already merged, or unmerging what is not, changes nothing: emit nothing,
        // and — having checked before resolving — mint nothing.
        if merged == prev {
            return Ok(());
        }
        let mut patches = Vec::new();
        let range = self.stable_range(i, id, range, &mut patches);
        patches.push(Patch::SetMergedRange {
            sheet: id,
            range,
            merged,
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Sets or removes the comment on a cell.
    pub fn set_comment(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        comment: Option<(String, String)>,
    ) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        let id = self.sheet_of(sheet)?;
        // What the cell holds now, without minting: an unmaterialized cell holds no comment.
        let w = &self.workbook.worksheets[i];
        let prev = match Stable::row_at(&w.index, row).zip(Stable::col_at(&w.index, column)) {
            Some(cell_ref) => w.index.comments.get(&cell_ref).cloned(),
            _ => None,
        };
        // Writing back the comment the cell already has — or removing one it does not have —
        // changes nothing, so it emits nothing and mints nothing. `author_id` is not compared: a
        // locally authored comment carries none.
        let unchanged = match (&comment, &prev) {
            (None, None) => true,
            (Some((text, author_name)), Some(p)) => {
                &p.text == text && &p.author_name == author_name
            }
            _ => false,
        };
        if unchanged {
            return Ok(());
        }
        let (at, mut patches) = self.resolve_cell(i, id, row, column);
        let comment = comment.map(|(text, author_name)| CommentBody {
            text,
            author_name,
            author_id: None,
        });
        patches.push(Patch::SetComment {
            sheet: id,
            at,
            comment,
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Writes a workbook-global property.
    fn commit_workbook_property(&mut self, property: WorkbookProperty) {
        let prev = match property.kind() {
            WorkbookPropKind::Theme => {
                WorkbookProperty::Theme(Box::new(self.workbook.theme.clone()))
            }
            WorkbookPropKind::Locale => {
                WorkbookProperty::Locale(self.workbook.settings.locale.clone())
            }
            WorkbookPropKind::Timezone => {
                WorkbookProperty::Timezone(self.workbook.settings.tz.clone())
            }
            WorkbookPropKind::Name => WorkbookProperty::Name(self.workbook.name.clone()),
        };
        if prev == property {
            return; // nothing changed
        }
        self.commit_local(vec![Patch::SetWorkbookProperty {
            property,
            prev: Some(prev),
        }]);
    }

    /// Sets the workbook theme.
    pub fn set_theme(&mut self, theme: Theme) {
        self.commit_workbook_property(WorkbookProperty::Theme(Box::new(theme)));
        self.evaluate_conditional_formatting();
    }

    /// Sets the workbook locale.
    pub fn set_locale(&mut self, locale_id: &str) -> Result<(), String> {
        let Ok(locale) = get_locale(locale_id) else {
            return Err(format!("Invalid locale: {locale_id}"));
        };
        self.parser.set_locale(locale);
        self.locale = locale;
        self.commit_workbook_property(WorkbookProperty::Locale(locale_id.to_string()));
        self.evaluate();
        Ok(())
    }

    /// Sets the workbook name.
    pub fn set_name(&mut self, name: &str) {
        self.commit_workbook_property(WorkbookProperty::Name(name.to_string()));
    }

    /// Sets the workbook timezone.
    pub fn set_timezone(&mut self, timezone: &str) -> Result<(), String> {
        let Ok(tz) = Tz::parse(timezone) else {
            return Err(format!("Invalid timezone: {timezone}"));
        };
        self.tz = tz;
        self.commit_workbook_property(WorkbookProperty::Timezone(timezone.to_string()));
        self.evaluate();
        Ok(())
    }
}

impl CollabModel<'_> {
    fn stored_link(&self, i: usize, row: i32, column: i32) -> Option<StableLink> {
        let w = &self.workbook.worksheets[i];
        let at = Stable::row_at(&w.index, row).zip(Stable::col_at(&w.index, column))?;
        w.index.links.get(&at).cloned()
    }

    pub(crate) fn bind_link(
        &mut self,
        link: Link,
        plan: &mut MintPlan,
    ) -> Result<StableLink, String> {
        match link {
            Link::External { target, tooltip } => Ok(StableLink::External { target, tooltip }),
            Link::Internal { location, tooltip } => {
                let context = self.defined_name_context();
                let node = self.parser.parse(&location, &context);
                let bound = self
                    .bind_formula(&node, 0, 1, 1, plan)
                    .map_err(|err| format!("Invalid link location: {err}"))?;
                // while a formula can be anything, a link location is a single reference
                let is_valid = bound.refs.len() == 1
                    && matches!(leaves(&node).as_slice(), [leaf] if std::ptr::eq(*leaf, &node));
                if !is_valid {
                    return Err(format!("Invalid link location: '{location}'"));
                }
                Ok(StableLink::Internal {
                    location: bound,
                    tooltip,
                })
            }
        }
    }

    pub(crate) fn link_view(&self, link: &StableLink) -> Link {
        match link {
            StableLink::External { target, tooltip } => Link::External {
                target: target.clone(),
                tooltip: tooltip.clone(),
            },
            StableLink::Internal { location, tooltip } => {
                let node = self.lower(&location.text, &location.refs, &Host::relative(0, 1, 1));
                let text = to_english_string(&node, &self.defined_name_context());
                Link::Internal {
                    location: text,
                    tooltip: tooltip.clone(),
                }
            }
        }
    }

    pub fn get_cell_link(&self, sheet: u32, row: i32, column: i32) -> Result<Option<Link>, String> {
        self.check_cell(sheet, row, column)?;
        let ws = self.workbook.worksheet(sheet)?;
        Ok(ws.links.get(&(row, column)).cloned())
    }

    pub fn get_links_list(&self, sheet: u32) -> Result<Vec<CellLinkView>, String> {
        let ws = self.workbook.worksheet(sheet)?;
        let mut list = Vec::new();
        let mut stored = std::collections::HashSet::new();
        for (&(row, column), link) in &ws.links {
            stored.insert((row, column));
            list.push(CellLinkView {
                row,
                column,
                dynamic: false,
                link: link.clone(),
            });
        }
        for (&(link_sheet, row, column), link) in &self.links {
            if link_sheet == sheet && !stored.contains(&(row, column)) {
                list.push(CellLinkView {
                    row,
                    column,
                    dynamic: true,
                    link: link.clone(),
                });
            }
        }
        list.sort_by_key(|l| (l.row, l.column));
        Ok(list)
    }

    /// Attaches `link` to cell (`row`, `column`), replacing any link it already has.
    pub fn set_cell_link(
        &mut self,
        sheet: u32,
        row: i32,
        column: i32,
        link: Link,
    ) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        let id = self.sheet_of(sheet)?;
        let mut plan = MintPlan::default();
        let bound = self.bind_link(link, &mut plan)?;
        let prev = self.stored_link(i, row, column);
        if prev.as_ref() == Some(&bound) {
            return Ok(()); // identity action - skip
        }
        // Whatever the location names has to exist before the write that names it.
        let mut patches = self.mint_patches(&plan);
        let (at, mints) = self.resolve_cell(i, id, row, column);
        patches.extend(mints);
        patches.push(Patch::SetCellLink {
            sheet: id,
            at,
            link: Some(bound),
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Removes the link attached to cell (`row`, `column`). It is not an error if there is none.
    pub fn delete_cell_link(&mut self, sheet: u32, row: i32, column: i32) -> Result<(), String> {
        let i = self.check_cell(sheet, row, column)?;
        let id = self.sheet_of(sheet)?;
        let Some(prev) = self.stored_link(i, row, column) else {
            return Ok(());
        };
        // The cell exists — it holds a link — so there is nothing to mint.
        let w = &self.workbook.worksheets[i];
        let at = Stable::row_at(&w.index, row)
            .zip(Stable::col_at(&w.index, column))
            .ok_or("The cell holding the link does not resolve")?;
        self.commit_local(vec![Patch::SetCellLink {
            sheet: id,
            at,
            link: None,
            prev: Some(prev),
        }]);
        Ok(())
    }
}

/// Drops the cells `anchor` spilled over its `(width, height)` area putting back cell values
/// and styles of the cells previously covered by spill.
fn remove_spill(sheet: &mut Worksheet<Stable>, anchor: (i32, i32), (width, height): (i32, i32)) {
    for row in anchor.0..anchor.0 + height {
        for column in anchor.1..anchor.1 + width {
            if matches!(
                sheet.sheet_data.cell(row, column).as_deref(),
                Some(Cell::SpillCell { a, .. }) if *a == anchor
            ) {
                Stable::uncover(sheet, row, column);
            }
        }
    }
}

/// The properties `read` answers for, grouped by the stamp their register holds (`stamp`), oldest
/// first. A kind with no register entry is at its default and needs no restoring, and so is one
/// `read` has no value for.
fn stamped(
    stamp: impl Fn(PropKind) -> Option<Timestamp>,
    read: impl Fn(PropKind) -> Option<Property>,
) -> Vec<(Vec<Property>, Timestamp)> {
    let mut groups: std::collections::BTreeMap<Timestamp, Vec<Property>> = Default::default();
    for k in PropKind::ALL {
        let (Some(ts), Some(property)) = (stamp(k), read(k)) else {
            continue;
        };
        groups.entry(ts).or_default().push(property);
    }
    groups.into_iter().map(|(ts, props)| (props, ts)).collect()
}

/// Structural edits.
///
/// Nothing rewrites a formula any more: a bound reference names rows, columns and sheets by
/// identity, so an insert, a delete or a move changes what it resolves to and never its storage.
impl CollabModel<'_> {
    /// The keys `count` rows or columns inserted at ordinal `at` take, together with whatever had
    /// to be materialized to reach that far. Empty when the axis has no room to name them.
    fn insert_keys(index: &FractionalIndex, at: i32, count: i32) -> KeyList {
        KeyList(index.plan_insert(at as usize - 1, count as usize).into())
    }

    /// The position keys of the `count` elements from ordinal `first`, and their identities. A
    /// delete names the positions, so that its undo puts a moved element back where it was.
    fn positions_and_identities(
        index: &FractionalIndex,
        first: i32,
        count: i32,
    ) -> (KeyList, Vec<FractionalKey>) {
        let (keys, ids) = (first - 1..first - 1 + count)
            .filter_map(|i| index.get(i as usize))
            .map(|e| (e.key.clone(), e.identity().clone()))
            .unzip();
        (KeyList(keys), ids)
    }

    /// Everything the rows `keys` (identities) name is about to lose, so that undo can put it back.
    fn row_snapshots(&self, i: usize, keys: &[FractionalKey]) -> Vec<RowSnapshot> {
        let sheet = &self.workbook.worksheets[i];
        let registers = &sheet.index.registers;
        keys.iter()
            .map(|key| {
                let row = sheet.row_by_key(key);
                let state = match row {
                    Some(row) => RowState {
                        height: row.height,
                        hidden: row.hidden,
                        style: if row.custom_format {
                            self.workbook.styles.get_style(row.s).ok().map(Box::new)
                        } else {
                            None
                        },
                        custom_height: row.custom_height,
                        custom_format: row.custom_format,
                    },
                    None => RowState::default(),
                };
                let idx = sheet.index.rows.position_of(key).map(|p| p as i32 + 1);
                let columns = idx.map(|i| sheet.sheet_data.columns_in_row(i));
                let (cell_values, cell_styles) = self.cell_snapshots(
                    i,
                    columns.iter().flatten().filter_map(|&column| {
                        let s = sheet.authored_style((idx?, column))?;
                        let col = sheet.index.cols.key(column as usize - 1)?;
                        Some(((key.clone(), col.clone()), col.clone(), s))
                    }),
                );
                let props = stamped(
                    |k| registers.rows.get(&(key.clone(), k)).copied(),
                    |k| self.row_property(i, Some(key), k),
                );
                RowSnapshot {
                    key: key.clone(),
                    state,
                    props,
                    cell_values,
                    cell_styles,
                }
            })
            .collect()
    }

    /// [`Self::row_snapshots`] for columns; the cells are keyed by row instead.
    fn column_snapshots(&self, i: usize, keys: &[FractionalKey]) -> Vec<ColumnSnapshot> {
        let sheet = &self.workbook.worksheets[i];
        let registers = &sheet.index.registers;
        keys.iter()
            .map(|key| {
                let col = sheet.index.col_spans.get(&(key.clone(), key.clone()));
                let state = match col {
                    Some(col) => ColState {
                        width: col.width,
                        hidden: col.hidden,
                        style: match col.style {
                            Some(s) => self.workbook.styles.get_style(s).ok().map(Box::new),
                            None => None,
                        },
                        custom_width: col.custom_width,
                    },
                    None => ColState::default(),
                };
                // Walks every row, as the ordinal column delete does.
                let idx = sheet.index.cols.position_of(key).map(|p| p as i32 + 1);
                let cells = idx.map(|i| {
                    let data = &sheet.sheet_data;
                    data.rows().into_iter().filter_map(move |row| {
                        let s = sheet.authored_style((row, i))?;
                        let row_key = sheet.index.rows.key(row as usize - 1)?;
                        Some(((row_key.clone(), key.clone()), row_key.clone(), s))
                    })
                });
                let (cell_values, cell_styles) =
                    self.cell_snapshots(i, cells.into_iter().flatten());
                let span = (key.clone(), key.clone());
                let props = stamped(
                    |k| registers.col_spans.get(&(span.clone(), k)).copied(),
                    |k| self.col_property(col, k),
                );
                ColumnSnapshot {
                    key: key.clone(),
                    state,
                    props,
                    cell_values,
                    cell_styles,
                }
            })
            .collect()
    }

    /// The authored contents and the styles of the cells `cells` names, keyed and sorted by the
    /// axis the caller is snapshotting along.
    #[allow(clippy::type_complexity)]
    fn cell_snapshots(
        &self,
        i: usize,
        cells: impl Iterator<Item = (StableCellAddress, FractionalKey, i32)>,
    ) -> (
        Vec<(FractionalKey, CellInput, Timestamp)>,
        Vec<(FractionalKey, Vec<Property>, Timestamp)>,
    ) {
        let sheet = &self.workbook.worksheets[i];
        let registers = &sheet.index.registers.cells;
        let mut values = Vec::new();
        let mut styles = Vec::new();
        let mut cells: Vec<_> = cells.collect();
        cells.sort_by(|(_, a_axis, _), (_, b_axis, _)| a_axis.cmp(b_axis));
        for (at, key, style) in cells {
            // A hidden cell has no guards: everything it holds reads as unguarded.
            let row = sheet.guard_row(&at);
            if let Some(input) = self.cell_input(i, &at) {
                let ts = row.map_or(Timestamp::ZERO, |row| registers.value(&at.1, row));
                values.push((key.clone(), input, ts));
            }
            if style != 0 {
                if let Ok(style) = self.workbook.styles.get_style(style) {
                    // One entry per stamp: attributes written together travel together.
                    let parent = sheet.index.parents.get(&at).copied();
                    let own: Vec<(PropKind, Timestamp)> = row
                        .map(|row| registers.styles_of(&at.1, row).collect())
                        .unwrap_or_default();
                    for (props, ts) in stamped(
                        |k| own.iter().find(|(own, _)| *own == k).map(|(_, ts)| *ts),
                        |k| match k {
                            // Put back at its own stamp, so the restored cell owns what it did.
                            PropKind::StyleRef => Some(Property::StyleRef(parent)),
                            _ => Property::read(&style, k),
                        },
                    ) {
                        styles.push((key.clone(), props, ts));
                    }
                }
            }
        }
        (values, styles)
    }

    /// The whole of worksheet `i` as a payload: what an `AddSheet` seeds a copy from, and what the
    /// undo of a delete puts back. Keys are carried as they are — the copy addresses the same rows.
    #[allow(clippy::expect_used)]
    pub(crate) fn sheet_content(&self, i: usize) -> SheetContent {
        let sheet = &self.workbook.worksheets[i];
        let mut cells = Vec::new();
        // The replica's string and style indexes, remapped to the payload's own tables.
        let (mut strings, mut strings_map) = (Vec::new(), HashMap::<i32, u32>::new());
        let (mut styles, mut styles_map) = (Vec::new(), HashMap::<i32, u32>::new());
        for (row, column, cell) in sheet.sheet_data.cells() {
            let value = match &*cell {
                Cell::NumberCell { v, .. } => Some(SeedValue::Number(*v)),
                Cell::BooleanCell { v, .. } => Some(SeedValue::Boolean(*v)),
                Cell::ErrorCell { ei, .. } => Some(SeedValue::Error(ei.clone())),
                Cell::SharedString { si, .. } => match strings_map.get(si) {
                    Some(&x) => Some(SeedValue::Text(x)),
                    None => self.workbook.shared_strings.get(*si as usize).map(|text| {
                        let x = strings.len() as u32;
                        strings.push(text.clone());
                        strings_map.insert(*si, x);
                        SeedValue::Text(x)
                    }),
                },
                Cell::CellFormula { .. } | Cell::ArrayFormula { .. } => match (
                    sheet.index.rows.key(row as usize - 1),
                    sheet.index.cols.key(column as usize - 1),
                ) {
                    (Some(r), Some(c)) => self
                        .cell_input(i, &(r.clone(), c.clone()))
                        .map(|input| SeedValue::Formula(Box::new(input))),
                    _ => None,
                },
                Cell::EmptyCell { .. } | Cell::SpillCell { .. } => None,
            };
            // Only a cell holding a style of its own: 0 is the table's default entry.
            let style = match sheet.authored_style((row, column)).unwrap_or(0) {
                0 => None,
                s => match styles_map.get(&s) {
                    Some(&x) => Some(x),
                    None => self.workbook.styles.get_style(s).ok().map(|style| {
                        let x = styles.len() as u32;
                        styles.push(style);
                        styles_map.insert(s, x);
                        x
                    }),
                },
            };
            if value.is_some() || style.is_some() {
                cells.push(SeedCell {
                    row: row as u32,
                    column: column as u32,
                    value,
                    style,
                });
            }
        }
        // References a row or column delete took along are dead: see `derive_cell`.
        let mut cell_parents: Vec<_> = sheet
            .index
            .parents
            .iter()
            .filter_map(|(at, id)| {
                let reference = sheet.style_guard(at, PropKind::StyleRef);
                if reference == Timestamp::ZERO {
                    return None;
                }
                (!cell_deleted(&sheet.index, at, reference.hlc)).then(|| {
                    let owned = owned_categories(sheet, at, Some(&reference));
                    (at.clone(), *id, owned)
                })
            })
            .collect();
        cell_parents.sort_by(|(a, ..), (b, ..)| a.cmp(b));
        // The visible records under the key of their ordinal, and the hidden ones, so that a copy
        // brings them back with their rows as this sheet would.
        let visible = (sheet.rows.iter())
            .filter_map(|row| Some((sheet.index.rows.key(row.r as usize - 1)?, row)));
        let mut rows: Vec<(FractionalKey, RowState)> = visible
            .chain(&sheet.index.hidden_rows)
            .map(|(key, row)| {
                let state = RowState {
                    height: row.height,
                    hidden: row.hidden,
                    style: match row.custom_format {
                        true => self.workbook.styles.get_style(row.s).ok().map(Box::new),
                        false => None,
                    },
                    custom_height: row.custom_height,
                    custom_format: row.custom_format,
                };
                (key.clone(), state)
            })
            .collect();
        rows.sort_by(|(a, _), (b, _)| a.cmp(b));
        SheetContent {
            state: sheet.state.clone(),
            color: sheet.color.clone(),
            show_grid_lines: sheet.show_grid_lines,
            frozen_rows: sheet.frozen_rows,
            frozen_columns: sheet.frozen_columns,
            index: SheetIndexSeed::Encoded {
                rows: sheet
                    .index
                    .rows
                    .encode()
                    .expect("fractional index cannot be encoded"),
                columns: sheet
                    .index
                    .cols
                    .encode()
                    .expect("fractional index cannot be encoded"),
            },
            rows,
            // Hash maps, and the payload travels: sorted so it does not depend on them.
            columns: {
                let mut columns: Vec<_> = (sheet.index.col_spans.iter())
                    .map(|(span, col)| {
                        let state = ColState {
                            width: col.width,
                            hidden: col.hidden,
                            style: col
                                .style
                                .and_then(|s| self.workbook.styles.get_style(s).ok())
                                .map(Box::new),
                            custom_width: col.custom_width,
                        };
                        (span.clone(), state)
                    })
                    .collect();
                columns.sort_by(|(a, _), (b, _)| a.cmp(b));
                columns
            },
            cells,
            styles,
            strings,
            cell_parents,
            merge_cells: sheet.index.merges.clone(),
            comments: {
                let mut comments: Vec<_> = (sheet.index.comments.iter())
                    .map(|(at, comment)| (at.clone(), comment.clone()))
                    .collect();
                comments.sort_by(|(a, _), (b, _)| a.cmp(b));
                comments
            },
            links: {
                let mut links: Vec<_> = (sheet.index.links.iter())
                    .map(|(at, link)| (at.clone(), link.clone()))
                    .collect();
                links.sort_by(|(a, _), (b, _)| a.cmp(b));
                links
            },
            // `cf_order` is kept aligned with the rules themselves, entry by entry.
            conditional_formatting: sheet
                .index
                .registers
                .cf_order
                .iter()
                .enumerate()
                .map(|(at, key)| {
                    let state = ConditionalFormatState {
                        rule: self.wire_rule(i, at),
                        ranges: sheet.index.cf_ranges.get(key).cloned().unwrap_or_default(),
                        position: sheet
                            .index
                            .registers
                            .cf_positions
                            .get(key)
                            .map(|p| p.value.clone()),
                    };
                    (key.clone(), state)
                })
                .collect(),
        }
    }

    /// Inserts `row_count` rows above `row`, displacing the formulas that referenced across it.
    pub fn insert_rows(&mut self, sheet: u32, row: i32, row_count: i32) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if row_count <= 0 {
            return Err("Cannot add a negative number of cells :)".to_string());
        }
        if !(1..=LAST_ROW).contains(&row) {
            return Err(format!("Row number '{row}' is not valid."));
        }
        let keys = Self::insert_keys(&self.workbook.worksheets[i].index.rows, row, row_count);
        if keys.is_empty() {
            return Err("Cannot insert rows there".to_string());
        }
        let patches = vec![Patch::InsertRows { sheet: id, keys }];
        self.commit_local(patches);
        Ok(())
    }

    /// Deletes `row_count` rows starting at `row`, displacing the formulas that referenced them.
    pub fn delete_rows(&mut self, sheet: u32, row: i32, row_count: i32) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if row_count <= 0 {
            return Err("Please use insert rows instead".to_string());
        }
        if !(1..=LAST_ROW).contains(&row) {
            return Err(format!("Row number '{row}' is not valid."));
        }
        let (keys, ids) =
            Self::positions_and_identities(&self.workbook.worksheets[i].index.rows, row, row_count);
        if keys.is_empty() {
            return Ok(());
        }
        let prev = self.row_snapshots(i, &ids);
        let patches = vec![Patch::DeleteRows {
            sheet: id,
            keys,
            prev,
        }];
        self.commit_local(patches);
        Ok(())
    }

    /// Inserts `column_count` columns before `column`.
    pub fn insert_columns(
        &mut self,
        sheet: u32,
        column: i32,
        column_count: i32,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if column_count <= 0 {
            return Err("Cannot add a negative number of cells :)".to_string());
        }
        if !(1..=LAST_COLUMN).contains(&column) {
            return Err(format!("Column number '{column}' is not valid."));
        }
        let keys = Self::insert_keys(
            &self.workbook.worksheets[i].index.cols,
            column,
            column_count,
        );
        if keys.is_empty() {
            return Err("Cannot insert columns there".to_string());
        }
        let patches = vec![Patch::InsertColumns { sheet: id, keys }];
        self.commit_local(patches);
        Ok(())
    }

    /// Deletes `column_count` columns starting at `column`.
    pub fn delete_columns(
        &mut self,
        sheet: u32,
        column: i32,
        column_count: i32,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if column_count <= 0 {
            return Err("Please use insert columns instead".to_string());
        }
        if !(1..=LAST_COLUMN).contains(&column) {
            return Err(format!("Column number '{column}' is not valid."));
        }
        let (keys, ids) = Self::positions_and_identities(
            &self.workbook.worksheets[i].index.cols,
            column,
            column_count,
        );
        if keys.is_empty() {
            return Ok(());
        }
        let prev = self.column_snapshots(i, &ids);
        let patches = vec![Patch::DeleteColumns {
            sheet: id,
            keys,
            prev,
        }];
        self.commit_local(patches);
        Ok(())
    }

    /// `plan_move`'s inputs for a block of `count` elements at ordinal `first` moving by `delta`:
    /// the source positions, and the destination in the pre-drain coordinates it reads.
    fn move_span(first: i32, count: i32, delta: i32) -> (std::ops::Range<usize>, usize) {
        let source = (first - 1) as usize..(first - 1 + count) as usize;
        // Past the block, the drained entries are what the planner subtracts back off.
        let dest = if delta > 0 {
            first + count - 1 + delta
        } else {
            first + delta - 1
        };
        (source, dest as usize)
    }

    /// Moves the rows `[row, row + row_count)` by `delta`, rewriting the formulas that referenced
    /// across them. Content, properties and ranges are keyed by identity, so they follow the rows
    /// without a patch of their own.
    ///
    /// Arrays are a later phase: upstream's array-split guard is deferred with them.
    pub fn move_rows_action(
        &mut self,
        sheet: u32,
        row: i32,
        row_count: i32,
        delta: i32,
    ) -> Result<(), String> {
        if row_count <= 0 || delta == 0 {
            return Ok(());
        }
        let target_first = row + delta;
        let target_last = row + row_count - 1 + delta;
        if !(1..=LAST_ROW).contains(&target_first) || !(1..=LAST_ROW).contains(&target_last) {
            return Err("Target row out of boundaries".to_string());
        }
        if !(1..=LAST_ROW).contains(&row) || !(1..=LAST_ROW).contains(&(row + row_count - 1)) {
            return Err("Initial row out of boundaries".to_string());
        }
        let group_end = row + row_count - 1;
        if self
            .workbook
            .worksheet(sheet)?
            .merged_cells
            .iter()
            .any(|m| !interval_survives_move(m.row, m.last_row(), row, group_end, delta))
        {
            return Err("Cannot move rows because that would split a merged cell".to_string());
        }
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let index = &self.workbook.worksheets[i].index.rows;
        let (source, dest) = Self::move_span(row, row_count, delta);
        // `plan_move` rebuilds this same tail internally, deterministically, to plan over it.
        let keys = index.plan_virtual(target_last.max(row + row_count - 1) as usize);
        let (from, to): (SmallVec<_>, SmallVec<_>) =
            index.plan_move(source, dest).into_iter().unzip();
        if from.is_empty() {
            return Err("Cannot move rows there".to_string());
        }
        // A row named past the tail holds nothing yet, so its inverse files it back onto its identity.
        let prev = from
            .iter()
            .map(|id| index.held_key(id).unwrap_or_else(|| id.clone()))
            .collect();
        let mut patches = Vec::new();
        if !keys.is_empty() {
            let keys = KeyList(keys.into());
            patches.push(Patch::InsertRows { sheet: id, keys });
        }
        patches.push(Patch::MoveRows {
            sheet: id,
            from: KeyList(from),
            to: KeyList(to),
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// [`Self::move_rows_action`] for columns.
    pub fn move_columns_action(
        &mut self,
        sheet: u32,
        column: i32,
        column_count: i32,
        delta: i32,
    ) -> Result<(), String> {
        if column_count <= 0 || delta == 0 {
            return Ok(());
        }
        let target_first = column + delta;
        let target_last = column + column_count - 1 + delta;
        if !(1..=LAST_COLUMN).contains(&target_first) || !(1..=LAST_COLUMN).contains(&target_last) {
            return Err("Target column out of boundaries".to_string());
        }
        if !(1..=LAST_COLUMN).contains(&column)
            || !(1..=LAST_COLUMN).contains(&(column + column_count - 1))
        {
            return Err("Initial column out of boundaries".to_string());
        }
        let group_end = column + column_count - 1;
        if self
            .workbook
            .worksheet(sheet)?
            .merged_cells
            .iter()
            .any(|m| !interval_survives_move(m.column, m.last_column(), column, group_end, delta))
        {
            return Err("Cannot move columns because that would split a merged cell".to_string());
        }
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let index = &self.workbook.worksheets[i].index.cols;
        let (source, dest) = Self::move_span(column, column_count, delta);
        // `plan_move` rebuilds this same tail internally, deterministically, to plan over it.
        let keys = index.plan_virtual(target_last.max(column + column_count - 1) as usize);
        let (from, to): (SmallVec<_>, SmallVec<_>) =
            index.plan_move(source, dest).into_iter().unzip();
        if from.is_empty() {
            return Err("Cannot move columns there".to_string());
        }
        // A column named past the tail holds nothing yet, so its inverse files it back onto its identity.
        let prev = from
            .iter()
            .map(|id| index.held_key(id).unwrap_or_else(|| id.clone()))
            .collect();
        let mut patches = Vec::new();
        if !keys.is_empty() {
            let keys = KeyList(keys.into());
            patches.push(Patch::InsertColumns { sheet: id, keys });
        }
        patches.push(Patch::MoveColumns {
            sheet: id,
            from: KeyList(from),
            to: KeyList(to),
            prev,
        });
        self.commit_local(patches);
        Ok(())
    }

    /// Deletes a sheet by index. Fails if it is the last one.
    pub fn delete_sheet(&mut self, sheet: u32) -> Result<(), String> {
        if self.workbook.worksheets.len() == 1 {
            return Err("Cannot delete only sheet".to_string());
        }
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        // The authored name and the filed key, so the undo revives the sheet as it was filed.
        let prev = match (
            self.authored_name(id).cloned(),
            self.workbook.meta.sheet_positions.get(&id),
        ) {
            (Some(name), Some(position)) => Some(Box::new(SheetRestore {
                name,
                position: position.value.clone(),
                content: Some(Box::new(self.sheet_content(i))),
            })),
            _ => None,
        };
        self.commit_local(vec![Patch::DeleteSheet { sheet: id, prev }]);
        self.evaluate();
        Ok(())
    }

    /// Deletes a sheet by name. Fails if it does not exist or it is the last one.
    pub fn delete_sheet_by_name(&mut self, name: &str) -> Result<(), String> {
        match self.get_sheet_index_by_name(name) {
            Some(sheet_index) => self.delete_sheet(sheet_index),
            None => Err("Sheet not found".to_string()),
        }
    }

    pub fn duplicate_sheet(&mut self, source: u32) -> Result<(String, u32), String> {
        let source_id = self.sheet_of(source)?;
        let i = source as usize;
        // The repair pass names sheets; asking it here gives the copy the name it would keep
        // anyway. A peer authoring the same name concurrently falls through to that pass.
        let mut taken =
            SHEET_NAMES.taken(self.workbook.worksheets.iter().map(|ws| ws.name.as_str()));
        let new_name = SHEET_NAMES.free_name(self.workbook.worksheets[i].name.clone(), &mut taken);
        let id = self.new_sheet_id();
        let position = self.insert_position(i + 1)?;

        // The copy's keys are the source's, so an own-sheet reference keeps working as it is; only
        // one naming the source *by id* has to be pointed at the copy instead.
        let mut content = self.sheet_content(i);
        for cell in &mut content.cells {
            if let Some(SeedValue::Formula(input)) = &mut cell.value {
                if let CellInput::Formula(formula)
                | CellInput::Array(formula)
                | CellInput::Cse { formula, .. } = &mut **input
                {
                    formula.retarget_sheet(source_id, id);
                }
            }
        }
        for (_, state) in &mut content.conditional_formatting {
            for body in &mut state.rule.formulas {
                body.formula.retarget_sheet(source_id, id);
            }
        }
        let mut patches = vec![Patch::AddSheet {
            id,
            name: new_name.clone(),
            position,
            content: Some(Box::new(content)),
        }];

        // Names local to the source are always copied; a global one only when it names the source.
        // Locals come first so that, with the de-dup below, they win over a global of the same name.
        let mut names: Vec<(bool, String, DefinedNameBody)> = self
            .defined_name_display()
            .into_iter()
            .filter(|(_, scope, _)| *scope == Some(source_id) || scope.is_none())
            .filter_map(|(entry, scope, name)| {
                Some((scope.is_none(), name, self.formula_of(entry)?))
            })
            .collect();
        names.sort_by_key(|(is_global, _, _)| *is_global);
        let mut copied: Vec<String> = Vec::new();
        for (is_global, name, mut body) in names {
            if copied.iter().any(|n| n.eq_ignore_ascii_case(&name)) {
                continue;
            }
            // The retarget must run for every copied name, not only when the result is inspected.
            let changed = body.formula.retarget_sheet(source_id, id);
            if is_global && !changed {
                continue;
            }
            copied.push(name.clone());
            let new_id = self.new_defined_name_id(Some(id), &name);
            patches.push(Patch::SetDefinedName {
                id: new_id,
                property: DefinedNameProperty::Definition(Some(body)),
                prev: Some(DefinedNameProperty::Definition(None)),
            });
            patches.push(Patch::SetDefinedName {
                id: new_id,
                property: DefinedNameProperty::Name((Some(id), name)),
                prev: None,
            });
        }
        self.commit_local(patches);
        self.rebind_naming(&new_name);
        let at = self.get_sheet_index_by_sheet_id(id).unwrap_or_default();
        self.evaluate();
        Ok((new_name, at))
    }

    /// Renames a sheet. Formulas naming it follow by themselves.
    pub fn rename_sheet_by_index(&mut self, sheet: u32, new_name: &str) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        if !is_valid_sheet_name(new_name) {
            return Err(format!("Invalid name for a sheet: '{new_name}'."));
        }
        if self
            .get_sheet_index_by_name(new_name)
            .is_some_and(|found| found != sheet)
        {
            return Err(format!("Sheet already exists: '{new_name}'."));
        }
        if let Some(name) = self.authored_name(id) {
            if name == new_name {
                return Ok(()); // name hasn't changed
            }
        }
        // we need to try rebind on old name first in case if there were still unresolved
        // references in formulas and links. Otherwise, we'll loose them after rename
        let old_name = self.workbook.worksheets[i].get_name();
        self.rebind_naming(&old_name);
        let prev = self.sheet_prev(i, SheetPropKind::Name);
        self.commit_local(vec![Patch::SetSheetProperty {
            sheet: id,
            property: SheetProperty::Name(new_name.to_string()),
            prev,
        }]);
        self.rebind_naming(new_name);
        self.evaluate();
        Ok(())
    }

    /// Renames a sheet found by its current name.
    pub fn rename_sheet(&mut self, old_name: &str, new_name: &str) -> Result<(), String> {
        match self.get_sheet_index_by_name(old_name) {
            Some(sheet) => self.rename_sheet_by_index(sheet, new_name),
            None => Err(format!("Could not find sheet {old_name}")),
        }
    }
}

/// Defined names and conditional formatting.
impl CollabModel<'_> {
    /// The sheet id `scope` names, and an error if it names nothing.
    fn scope_id(&self, scope: Option<u32>) -> Result<Option<SheetId>, String> {
        match scope {
            Some(index) => Ok(Some(
                self.workbook
                    .worksheet(index)
                    .map_err(|_| "Scope: Invalid sheet index")?
                    .sheet_id,
            )),
            None => Ok(None),
        }
    }

    /// The id a name authored as `(scope, name)` takes: the hash of both, salted past any name
    /// already live here — so creating one under a name a rename freed does not land on the
    /// renamed name.
    #[allow(clippy::expect_used)]
    fn new_defined_name_id(&self, scope: Option<SheetId>, name: &str) -> DefinedNameId {
        let live = |id: &DefinedNameId| {
            self.workbook
                .meta
                .defined_names
                .get(id)
                .is_some_and(|state| state.formula.value.is_some())
        };
        (0..)
            .map(|salt| defined_name_id(scope, name, salt))
            .find(|id| !live(id))
            .expect("a free salt")
    }

    /// The name showing `name` in `scope`, matched case-insensitively as every upstream lookup is.
    pub(crate) fn defined_name_id_of(
        &self,
        scope: Option<SheetId>,
        name: &str,
    ) -> Option<DefinedNameId> {
        let upper = name.to_uppercase();
        self.defined_name_display()
            .into_iter()
            .find(|(_, s, display)| *s == scope && display.to_uppercase() == upper)
            .map(|(id, ..)| id)
    }

    /// The body `id` currently holds, `None` once it has been deleted.
    pub(crate) fn formula_of(&self, id: DefinedNameId) -> Option<DefinedNameBody> {
        let state = self.workbook.meta.defined_names.get(&id)?;
        state.formula.value.clone()
    }

    /// Parses a defined-name body as the user typed it and binds it against the name context —
    /// which is also what a `Current` sheet reference inside it resolves to.
    fn bind_defined_name(
        &mut self,
        formula: &str,
        plan: &mut MintPlan,
    ) -> Result<DefinedNameBody, String> {
        let context = self.defined_name_context();
        let (node, equals) = self.user_formula_to_english_node(formula, &context)?;
        // The context is the first worksheet's A1, so that is the host — and what a reference
        // carrying no sheet prefix binds to.
        let formula = self
            .bind_formula(&node, 0, 1, 1, plan)
            .map_err(|err| format!("Invalid formula: {err}"))?;
        Ok(DefinedNameBody { formula, equals })
    }

    /// Adds a defined name, global when `scope` is `None`.
    pub fn new_defined_name(
        &mut self,
        name: &str,
        scope: Option<u32>,
        formula: &str,
    ) -> Result<(), String> {
        if !is_valid_identifier(name) {
            return Err("Name: Invalid defined name".to_string());
        }
        let sheet_id = self.scope_id(scope)?;
        if self.defined_name_id_of(sheet_id, name).is_some() {
            return Err("Name: Defined name already exists".to_string());
        }
        let mut plan = MintPlan::default();
        let formula = self.bind_defined_name(formula, &mut plan)?;
        let id = self.new_defined_name_id(sheet_id, name);
        let mut patches = self.mint_patches(&plan);
        patches.extend([
            Patch::SetDefinedName {
                id,
                // Nothing was defined under this id, which is what undoing the create puts back.
                property: DefinedNameProperty::Definition(Some(formula)),
                prev: Some(DefinedNameProperty::Definition(None)),
            },
            Patch::SetDefinedName {
                id,
                property: DefinedNameProperty::Name((sheet_id, name.to_string())),
                prev: None,
            },
        ]);
        self.commit_local(patches);
        self.rebind_naming(name);
        Ok(())
    }

    /// Deletes a defined name. The entry and its address survive, so an undo revives it.
    pub fn delete_defined_name(&mut self, name: &str, scope: Option<u32>) -> Result<(), String> {
        let sheet_id = self.scope_id(scope)?;
        let Some(id) = self.defined_name_id_of(sheet_id, name) else {
            return Err("Defined name not found".to_string());
        };
        let prev = self.formula_of(id);
        self.commit_local(vec![Patch::SetDefinedName {
            id,
            property: DefinedNameProperty::Definition(None),
            prev: Some(DefinedNameProperty::Definition(prev)),
        }]);
        Ok(())
    }

    pub fn update_defined_name(
        &mut self,
        name: &str,
        scope: Option<u32>,
        new_name: &str,
        new_scope: Option<u32>,
        new_formula: &str,
    ) -> Result<(), String> {
        if !is_valid_identifier(new_name) {
            return Err("Name: Invalid defined name".to_string());
        }
        let sheet_id = self.scope_id(scope)?;
        let new_sheet_id = self.scope_id(new_scope)?;
        let renaming = name.to_uppercase() != new_name.to_uppercase() || scope != new_scope;
        if renaming && self.defined_name_id_of(new_sheet_id, new_name).is_some() {
            return Err("Name: Defined name already exists".to_string());
        }
        let Some(id) = self.defined_name_id_of(sheet_id, name) else {
            return Err("Defined name not found".to_string());
        };
        let old_formula = self.formula_of(id);
        if renaming {
            self.rebind_naming(name); // we may need to rebind names
        }
        let mut plan = MintPlan::default();
        let formula = self.bind_defined_name(new_formula, &mut plan)?;
        let mut patches = self.mint_patches(&plan);
        if renaming {
            let prev = self
                .workbook
                .meta
                .defined_names
                .get(&id)
                .map(|state| DefinedNameProperty::Name(state.name.value.clone()));
            patches.push(Patch::SetDefinedName {
                id,
                property: DefinedNameProperty::Name((new_sheet_id, new_name.to_string())),
                prev,
            });
            // Nothing else to write: a bound formula names the entry by id, not by text.
        }
        if old_formula.as_ref() != Some(&formula) {
            patches.push(Patch::SetDefinedName {
                id,
                property: DefinedNameProperty::Definition(Some(formula)),
                prev: Some(DefinedNameProperty::Definition(old_formula)),
            });
        }
        // An update that changed neither register is not an edit, so it authors no commit.
        if !patches.is_empty() {
            self.commit_local(patches);
        }
        if renaming {
            self.rebind_naming(new_name);
        }
        Ok(())
    }

    /// Convert a conditional formatting rule `at` position into form to be sent to other peers.
    fn wire_rule(&self, sheet_idx: usize, at: usize) -> StableCfRule {
        let sheet = &self.workbook.worksheets[sheet_idx];
        let mut shape = sheet.conditional_formatting[at].cf_rule.clone();
        // Both are rederived on apply: the id by interning, the strings from the bound slots.
        let dxf = shape.take_dxf(&self.workbook.styles.dxfs);
        shape.take_formulas();
        let formulas = sheet
            .index
            .registers
            .cf_order
            .get(at)
            .and_then(|key| sheet.index.registers.cf_formulas.get(key))
            .cloned()
            .unwrap_or_default();
        StableCfRule {
            shape,
            formulas,
            dxf,
        }
    }

    /// Binds every formula slot of `shape` against the rule's anchor, blanking the slots as it
    /// goes — the wire form carries the bound streams instead. An invalid formula fails the whole
    /// call, before a single patch exists.
    pub(crate) fn cf_bind_slots(
        &mut self,
        i: usize,
        ranges: &[RangeRef],
        shape: &mut CfRule,
        plan: &mut MintPlan,
    ) -> Result<Vec<DefinedNameBody>, String> {
        let (row, column) = cf_anchor(ranges).unwrap_or((1, 1));
        let context = CellReferenceRC {
            sheet: self.workbook.worksheets[i].get_name(),
            row,
            column,
        };
        let texts = shape.take_formulas();
        let mut formulas = Vec::with_capacity(texts.len());
        for text in texts {
            let (node, equals) = self.user_formula_to_english_node(&text, &context)?;
            let formula = self
                .bind_formula(&node, i as u32, row, column, plan)
                .map_err(|err| format!("Invalid formula: {err}"))?;
            formulas.push(DefinedNameBody { formula, equals });
        }
        Ok(formulas)
    }

    /// An authored rule as it travels: every formula slot bound, the format taken by value.
    fn cf_wire_from_input(
        &mut self,
        i: usize,
        ranges: &[RangeRef],
        input: CfRuleInput,
        plan: &mut MintPlan,
    ) -> Result<StableCfRule, String> {
        let (mut shape, dxf) = input.split();
        let formulas = self.cf_bind_slots(i, ranges, &mut shape, plan)?;
        Ok(StableCfRule {
            shape,
            formulas,
            dxf,
        })
    }

    /// Adds a conditional formatting rule to `sheet`, returning the priority it was given.
    pub fn add_conditional_formatting(
        &mut self,
        sheet: u32,
        range: &str,
        rule: CfRuleInput,
    ) -> Result<u32, String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let ordinal = RangeRef::parse_sqref(range);
        if ordinal.is_empty() {
            return Err(format!("Invalid conditional formatting range: '{range}'"));
        }
        let mut plan = MintPlan::default();
        let wire = self.cf_wire_from_input(i, &ordinal, rule, &mut plan)?;
        let mut patches = self.mint_patches(&plan);
        let ranges = ordinal
            .iter()
            .map(|r| self.stable_range(i, id, r, &mut patches))
            .collect();
        let key = self.cf_key(i);
        patches.push(Patch::AddConditionalFormat {
            sheet: id,
            key: key.clone(),
            rule: Box::new(wire),
            ranges,
        });
        self.commit_local(patches);
        let sheet = &self.workbook.worksheets[i];
        Ok(sheet
            .index
            .registers
            .cf_order
            .iter()
            .position(|k| k == &key)
            .map_or(0, |at| sheet.conditional_formatting[at].priority))
    }

    /// Create [FractionalKey] that can be used as a stable conditional formatting rule identity
    /// or priority order.
    #[allow(clippy::expect_used)]
    fn cf_key(&self, i: usize) -> FractionalKey {
        let registers = &self.workbook.worksheets[i].index.registers;
        let nil = FractionalKey::NULL;
        // get the last known fractional key and append new one after it
        let lo = registers
            .cf
            .keys()
            .map(|(key, _)| key)
            .chain(registers.cf_positions.values().map(|p| &p.value))
            .max()
            .unwrap_or(&nil);
        self.position_between(lo, &nil)
            .expect("there is always room past the last rule")
    }

    /// Removes the conditional formatting rule at `index`.
    pub fn delete_conditional_formatting(
        &mut self,
        sheet: u32,
        index: usize,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let ws = &self.workbook.worksheets[i];
        let Some(key) = ws.index.registers.cf_order.get(index).cloned() else {
            return Err(format!(
                "Conditional formatting index {index} out of bounds"
            ));
        };
        let prev = Some(Box::new(ConditionalFormatState {
            rule: self.wire_rule(i, index),
            ranges: ws.index.cf_ranges.get(&key).cloned().unwrap_or_default(),
            position: ws
                .index
                .registers
                .cf_positions
                .get(&key)
                .map(|p| p.value.clone()),
        }));
        self.commit_local(vec![Patch::DeleteConditionalFormat {
            sheet: id,
            key,
            prev,
        }]);
        Ok(())
    }

    /// Replaces the range and the rule of the conditional formatting entry at `index`.
    pub fn update_conditional_formatting(
        &mut self,
        sheet: u32,
        index: usize,
        new_range: &str,
        new_rule: CfRuleInput,
    ) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let ordinal = RangeRef::parse_sqref(new_range);
        if ordinal.is_empty() {
            return Err(format!(
                "Invalid conditional formatting range: '{new_range}'"
            ));
        }
        let Some(key) = self.workbook.worksheets[i]
            .index
            .registers
            .cf_order
            .get(index)
            .cloned()
        else {
            return Err(format!(
                "Conditional formatting index {index} out of bounds"
            ));
        };
        let old_rule = self.wire_rule(i, index);
        let mut plan = MintPlan::default();
        let wire = self.cf_wire_from_input(i, &ordinal, new_rule, &mut plan)?;
        let mut patches = self.mint_patches(&plan);
        let ranges = ordinal
            .iter()
            .map(|r| self.stable_range(i, id, r, &mut patches))
            .collect();
        let old_ranges = (self.workbook.worksheets[i].index.cf_ranges)
            .get(&key)
            .cloned()
            .unwrap_or_default();
        patches.push(Patch::SetConditionalFormat {
            sheet: id,
            key: key.clone(),
            property: CfProperty::Rule(Box::new(wire)),
            prev: Some(CfProperty::Rule(Box::new(old_rule))),
        });
        patches.push(Patch::SetConditionalFormat {
            sheet: id,
            key,
            property: CfProperty::Ranges(ranges),
            prev: Some(CfProperty::Ranges(old_ranges)),
        });
        self.commit_local(patches);
        Ok(())
    }

    pub fn raise_conditional_formatting_priority(
        &mut self,
        sheet: u32,
        index: usize,
    ) -> Result<(), String> {
        self.move_cf_priority(sheet, index, true)
    }

    pub fn lower_conditional_formatting_priority(
        &mut self,
        sheet: u32,
        index: usize,
    ) -> Result<(), String> {
        self.move_cf_priority(sheet, index, false)
    }

    /// One position write, minted into the gap beside the neighbour the rule steps over.
    fn move_cf_priority(&mut self, sheet: u32, index: usize, up: bool) -> Result<(), String> {
        let id = self.sheet_of(sheet)?;
        let i = sheet as usize;
        let registers = &self.workbook.worksheets[i].index.registers;
        let Some(key) = registers.cf_order.get(index).cloned() else {
            return Err(format!(
                "Conditional formatting index {index} out of bounds"
            ));
        };
        // (where the rule sits, which rule it is) — the very ordering `rank_cf` ranks by.
        let mut ranked: Vec<(FractionalKey, FractionalKey)> = registers
            .cf_order
            .iter()
            .map(|k| {
                let position = registers
                    .cf_positions
                    .get(k)
                    .map_or_else(|| k.clone(), |p| p.value.clone());
                (position, k.clone())
            })
            .collect();
        ranked.sort();
        let at = ranked
            .iter()
            .position(|(_, k)| k == &key)
            .ok_or("The rule is not in the conditional formatting order")?;
        let current = ranked[at].0.clone();

        let nil = FractionalKey::NULL;
        let (lo, hi) = match up {
            true => match ranked.get(at + 1) {
                None => return Ok(()), // already the highest-priority rule
                Some((neighbour, _)) => {
                    let hi = ranked[at + 2..]
                        .iter()
                        .map(|(p, _)| p)
                        .find(|p| p.position() > neighbour.position())
                        .unwrap_or(&nil);
                    (neighbour.clone(), hi.clone())
                }
            },
            false => match at.checked_sub(1) {
                None => return Ok(()), // already the lowest-priority rule
                Some(below) => {
                    let neighbour = &ranked[below].0;
                    let lo = ranked[..below]
                        .iter()
                        .rev()
                        .map(|(p, _)| p)
                        .find(|p| p.position() < neighbour.position())
                        .unwrap_or(&nil);
                    (lo.clone(), neighbour.clone())
                }
            },
        };
        let position = self
            .position_between(&lo, &hi)
            .map_err(|_| "No room to move the conditional formatting rule".to_string())?;
        self.commit_local(vec![Patch::SetConditionalFormat {
            sheet: id,
            key,
            property: CfProperty::Priority(position),
            prev: Some(CfProperty::Priority(current)),
        }]);
        Ok(())
    }
}

/// Reads the ordinal model answers from plain worksheet fields, which stable addressing answers
/// the same way.
impl CollabModel<'_> {
    pub fn get_named_style(&self, name: &str) -> Result<Style, String> {
        self.workbook.styles.get_style_by_name(name)
    }

    pub fn get_named_style_list(&self) -> Vec<String> {
        self.workbook.styles.get_named_style_list()
    }
}

/// Named styles: one register per style, keyed by a hash of the name it was created under, with the
/// style table derived from them.
impl CollabModel<'_> {
    /// The id a style authored as `name` takes: the hash of the name, salted past any style already
    /// live here — so creating one under a name a rename freed does not land on the renamed style.
    #[allow(clippy::expect_used)]
    fn new_style_id(&self, name: &str) -> NamedStyleId {
        let live = |id: &NamedStyleId| {
            self.workbook
                .meta
                .named_styles
                .get(id)
                .is_some_and(|state| state.definition.value.is_some())
        };
        (0u32..)
            .map(|salt| stable_id([name.as_bytes(), salt.to_le_bytes().as_ref()]))
            .find(|id| !live(id))
            .expect("a free salt")
    }

    /// The style showing `name`, erroring as the ordinal model's lookup does.
    pub(crate) fn style_id_by_name(&self, name: &str) -> Result<NamedStyleId, String> {
        self.named_style_display()
            .into_iter()
            .find(|(_, display)| display == name)
            .map(|(id, _)| id)
            .ok_or_else(|| format!("Style '{name}' not found"))
    }

    /// Creates a named style carrying the categories `includes` selects.
    pub fn create_named_style(
        &mut self,
        name: &str,
        style: &Style,
        includes: StyleIncludes,
    ) -> Result<(), String> {
        if self.workbook.styles.get_xf_id_by_name(name).is_ok() {
            return Err("A style with that name already exists".to_string());
        }
        let id = self.new_style_id(name);
        self.commit_local(vec![
            Patch::SetNamedStyle {
                id,
                property: NamedStyleProperty::Definition(Some(Box::new(NamedStyle {
                    style: style.clone(),
                    builtin_id: 0,
                    includes,
                }))),
                // Nothing was defined under this id, which is what undoing the create puts back.
                prev: Some(NamedStyleProperty::Definition(None)),
            },
            Patch::SetNamedStyle {
                id,
                property: NamedStyleProperty::Name(name.to_string()),
                prev: None,
            },
        ]);
        Ok(())
    }

    /// Deletes a named style. Cells that used it keep their formatting, and their reference: an
    /// undo of delete reattaches them.
    pub fn delete_named_style(&mut self, name: &str) -> Result<(), String> {
        if self.workbook.styles.is_builtin_style(name) {
            return Err(format!("Cannot delete built-in style '{name}'"));
        }
        let id = self.style_id_by_name(name)?;
        let prev = self.definition_of(id);
        self.commit_local(vec![Patch::SetNamedStyle {
            id,
            property: NamedStyleProperty::Definition(None),
            prev: Some(NamedStyleProperty::Definition(prev)),
        }]);
        Ok(())
    }

    /// Which formatting categories the named style includes, as its derived record carries them.
    pub fn get_named_style_includes(&self, name: &str) -> Result<StyleIncludes, String> {
        self.workbook.styles.get_style_includes(name)
    }

    /// Updates a named style's formatting, its categories and, when `new_name` differs, its name.
    pub fn update_named_style(
        &mut self,
        name: &str,
        new_name: &str,
        style: &Style,
        includes: StyleIncludes,
    ) -> Result<(), String> {
        if self.workbook.styles.is_builtin_style(name) {
            return Err(format!("Cannot modify built-in style '{name}'"));
        }
        let id = self.style_id_by_name(name)?;
        if name != new_name && self.workbook.styles.get_xf_id_by_name(new_name).is_ok() {
            return Err(format!("A style named '{new_name}' already exists"));
        }
        let prev = self.definition_of(id);
        let mut patches = vec![Patch::SetNamedStyle {
            id,
            property: NamedStyleProperty::Definition(Some(Box::new(NamedStyle {
                style: style.clone(),
                builtin_id: prev.as_ref().map(|d| d.builtin_id).unwrap_or(0),
                includes,
            }))),
            prev: Some(NamedStyleProperty::Definition(prev)),
        }];
        if name != new_name {
            patches.push(Patch::SetNamedStyle {
                id,
                property: NamedStyleProperty::Name(new_name.to_string()),
                prev: Some(NamedStyleProperty::Name(name.to_string())),
            });
        }
        self.commit_local(patches);
        Ok(())
    }

    fn definition_of(&self, id: NamedStyleId) -> Option<Box<NamedStyle>> {
        let state = self.workbook.meta.named_styles.get(&id)?;
        state.definition.value.clone()
    }
}

pub(crate) const UNSUPPORTED: &str = "unsupported in collab mode";

#[cfg(test)]
mod test {
    #![allow(clippy::unwrap_used, clippy::panic)]

    use super::*;
    use crate::collab::fractional_index::virtual_key;
    use crate::collab::log::{SessionId, Snapshot};
    use crate::collab::patch::invert_patches;
    use crate::types::MergedCell;
    use crate::worksheet::WorksheetDimension;
    use crate::{Model, UserModel};
    use smallvec::SmallVec;

    /// Replays what a framework would transport: each flushed [`Commit`] delivered as it stands.
    /// `session` is who the test believes authored them, checked against each commit.
    fn deliver(model: &mut CollabModel<'_>, session: SessionId, commits: &[Commit]) {
        for commit in commits {
            assert_eq!(commit.session, session, "commit from an unexpected author");
        }
        model.apply_batch(commits).unwrap();
    }

    /// The full loop: emit locally, ship, converge. Both replicas must end up with the same
    /// document — registers included — and evaluate to the same values.
    #[test]
    fn emission_loop() {
        let mut a = CollabModel::new(1);
        let (name, sheet) = a.new_sheet();
        assert_eq!((name.as_str(), sheet), ("Sheet1", 0));

        a.set_user_input(0, 1, 1, "10".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "20".to_string()).unwrap();
        a.set_user_input(0, 3, 1, "text".to_string()).unwrap();
        a.set_user_input(0, 4, 1, "TRUE".to_string()).unwrap();
        a.set_user_input(0, 1, 2, "=A1+A2".to_string()).unwrap();
        a.set_user_input(0, 2, 2, "=B1*2".to_string()).unwrap();
        a.set_user_input(0, 3, 2, "=CONCAT(A3, \"!\")".to_string())
            .unwrap();
        // Far past anything materialized: the write carries the rows it needs with it.
        a.set_user_input(0, 500, 3, "=B1".to_string()).unwrap();
        a.update_cell_with_number(0, 5, 1, 7.5).unwrap();
        a.update_cell_with_text(0, 6, 1, "=not a formula").unwrap();
        a.update_cell_with_bool(0, 7, 1, false).unwrap();
        a.update_cell_with_formula(0, 8, 1, "=A1*3".to_string())
            .unwrap();
        a.set_user_input(0, 9, 1, "1".to_string()).unwrap();
        a.cell_clear_contents(0, 9, 1).unwrap();
        a.evaluate();

        // Ordinal reads: the drop-in accessors see what a user typed.
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("30".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 2, 2), Ok("60".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 3, 2), Ok("text!".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 500, 3), Ok("30".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 4, 1), Ok("TRUE".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 5, 1), Ok("7.5".to_string()));
        // Quoted: it reads back as text, not as a formula.
        assert_eq!(
            a.get_formatted_cell_value(0, 6, 1),
            Ok("=not a formula".to_string())
        );
        assert_eq!(a.get_formatted_cell_value(0, 7, 1), Ok("FALSE".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 8, 1), Ok("30".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 9, 1), Ok("".to_string()));
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), 500);
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), 3);

        // Every mutator call is exactly one commit.
        let commits = a.flush();
        assert_eq!(commits.len(), 15);
        assert!(a.flush().is_empty());

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &commits);
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
        assert_eq!(b.workbook.meta, a.workbook.meta);
        for (row, column) in [(1, 2), (2, 2), (3, 2), (500, 3), (4, 1), (8, 1)] {
            assert_eq!(
                b.get_formatted_cell_value(0, row, column),
                a.get_formatted_cell_value(0, row, column),
                "value at ({row}, {column})"
            );
        }

        // Redelivering the same commits changes nothing.
        deliver(&mut b, 1, &commits);
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// Assert that every shared formula is parsed.
    fn assert_parsed_covers_shared(model: &CollabModel<'_>) {
        assert_eq!(model.parsed_formulas.len(), model.workbook.worksheets.len());
        for (i, sheet) in model.workbook.worksheets.iter().enumerate() {
            assert_eq!(
                model.parsed_formulas[i].len(),
                sheet.shared_formulas.len(),
                "parse table of sheet {i}"
            );
        }
    }

    /// A content-only commit lowers only the entry it appends.
    #[test]
    fn content_only_keeps_old_formulas() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "10".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "=A1*2".to_string()).unwrap();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("20".to_string()));

        // Content-only: a cell write into an existing row, then one into a fresh one.
        a.set_user_input(0, 1, 1, "5".to_string()).unwrap();
        a.set_user_input(0, 30, 1, "=A1+1".to_string()).unwrap();
        a.evaluate();

        assert_eq!(a.get_formatted_cell_value(0, 30, 1), Ok("6".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("10".to_string()));
        assert_parsed_covers_shared(&a);
    }

    /// The gate on `resync_derived`, counted: content-only commits must never take the full path,
    /// structural ones always must — locally and on the remote side.
    #[test]
    fn full_resync_gate_is_counted() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "10".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "=A1*2".to_string()).unwrap();
        a.evaluate();

        // A second replica, caught up on the setup, to watch the same gate on `Consumer::apply`.
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        // Content-only: nothing here may reach the full path.
        let before = a.local.full_resyncs;
        let style = Style {
            quote_prefix: true,
            ..Default::default()
        };
        a.set_user_input(0, 1, 1, "5".to_string()).unwrap();
        // A fresh far row mints tail keys — not affecting prior formulas
        a.set_user_input(0, 60, 1, "=A1+1".to_string()).unwrap();
        a.set_cell_style(0, 1, 1, &style).unwrap();
        a.set_merged_range(0, &RangeRef::parse_a1("A1:A2").unwrap(), true)
            .unwrap();
        a.set_comment(0, 1, 1, Some(("note".to_string(), "me".to_string())))
            .unwrap();
        assert_eq!(a.local.full_resyncs, before);

        // And the document is still honest: the fresh formula evaluates, every formula is parsed.
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 60, 1), Ok("6".to_string()));
        assert_parsed_covers_shared(&a);

        // The same commits, delivered: the remote side must not take the full path either.
        let content = a.flush();
        assert!(!content.is_empty());
        let before = b.local.full_resyncs;
        deliver(&mut b, 1, &content);
        assert_eq!(b.local.full_resyncs, before);
        b.evaluate();
        assert_eq!(b.get_formatted_cell_value(0, 60, 1), Ok("6".to_string()));
        assert_parsed_covers_shared(&b);

        // Structural: each of these makes one commit, and each must trigger re-evaluation
        macro_rules! bumps {
            ($what:literal, $call:expr) => {{
                let before = a.local.full_resyncs;
                $call;
                assert_eq!(a.local.full_resyncs, before + 1, $what);
            }};
        }
        bumps!("insert_rows", a.insert_rows(0, 1, 1).unwrap());
        bumps!("delete_rows", a.delete_rows(0, 1, 1).unwrap());
        bumps!("rename_sheet", a.rename_sheet_by_index(0, "Data").unwrap());
        bumps!("new_sheet", a.new_sheet());
        bumps!(
            "new_defined_name",
            a.new_defined_name("total", None, "Data!$A$1").unwrap()
        );
        assert_parsed_covers_shared(&a);

        // Delivered, they take the full path on the remote side too: one per commit.
        let structural = a.flush();
        assert_eq!(structural.len(), 5);
        let before = b.local.full_resyncs;
        deliver(&mut b, 1, &structural);
        assert_eq!(b.local.full_resyncs, before + 5);
    }

    /// The structural kinds all move something a lowered node embeds, so each must still resync.
    #[test]
    fn structural_commits_resync() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "7".to_string()).unwrap();
        a.set_user_input(0, 1, 2, "=A2".to_string()).unwrap();
        a.new_defined_name("total", None, "Sheet1!$A$2").unwrap();
        a.set_user_input(1, 1, 1, "=Sheet1!A2".to_string()).unwrap();
        a.set_user_input(1, 2, 1, "=total".to_string()).unwrap();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("7".to_string()));
        assert_eq!(a.get_formatted_cell_value(1, 2, 1), Ok("7".to_string()));

        // A mid-sheet insert shifts what row 2 is: the reference follows the row, not the ordinal.
        a.insert_rows(0, 2, 1).unwrap();
        a.evaluate();
        assert_eq!(a.get_cell_formula(0, 1, 2), Ok(Some("=A3".to_string())));
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("7".to_string()));

        // A rename re-renders the cross-sheet reference.
        a.rename_sheet_by_index(0, "Data").unwrap();
        a.evaluate();
        assert_eq!(
            a.get_cell_formula(1, 1, 1),
            Ok(Some("=Data!A3".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(1, 1, 1), Ok("7".to_string()));

        // Redefining a name changes what the cells reading it evaluate to.
        a.update_defined_name("total", None, "total", None, "Data!$A$1")
            .unwrap();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(1, 2, 1), Ok("1".to_string()));
        assert_parsed_covers_shared(&a);
    }

    #[test]
    fn remote_content_only_commit() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "10".to_string()).unwrap();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        // remote (a) brings formula that needs to be evaluated even if it's content-only
        a.set_user_input(0, 40, 1, "=A1*3".to_string()).unwrap();
        deliver(&mut b, 1, &a.flush());
        b.evaluate();

        assert_eq!(b.get_formatted_cell_value(0, 40, 1), Ok("30".to_string()));
        assert_parsed_covers_shared(&b);
    }

    /// Sheet ids are minted per session, not per state: two replicas holding the same document and
    /// creating a sheet at the same time must keep both sheets, not race for one id.
    #[test]
    fn concurrent_sheet_ids() {
        let mut a = CollabModel::new(1);
        let mut b = CollabModel::new(2);
        a.new_sheet();
        b.new_sheet();
        assert_ne!(
            a.workbook.worksheets[0].sheet_id,
            b.workbook.worksheets[0].sheet_id
        );
        // A second sheet on the same replica moves the slot on, so ids stay distinct locally too.
        a.new_sheet();
        assert_ne!(
            a.workbook.worksheets[0].sheet_id,
            a.workbook.worksheets[1].sheet_id
        );

        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        assert_eq!(a.workbook.worksheets.len(), 3);
        assert_eq!(a.workbook, b.workbook);
        assert_eq!(a.workbook.meta, b.workbook.meta);
    }

    /// We use macro, since script is running against both `TestModel` and `CollabModel`, which atm.
    /// don't share common API.
    macro_rules! script {
        ($m:expr) => {{
            let m = &mut $m;
            for row in 1..=5 {
                m.set_user_input(0, row, 1, format!("{row}")).unwrap();
            }
            m.set_user_input(0, 1, 2, "=A1*2".to_string()).unwrap();
            // Spans the rows the insert splits.
            m.set_user_input(0, 5, 2, "=SUM(A1:A5)".to_string())
                .unwrap();
            m.set_user_input(0, 1, 3, "=A3+1".to_string()).unwrap();
            m.set_user_input(0, 1, 4, "100".to_string()).unwrap();
            // Points at the column the delete removes: it has to end up as #REF!.
            m.set_user_input(0, 1, 5, "=D1+1".to_string()).unwrap();
            // Absolute, and above every edit, so it means the same thing afterwards.
            m.new_defined_name("top", None, "Sheet1!$A$1").unwrap();
            m.set_user_input(0, 2, 5, "=top*10".to_string()).unwrap();

            m.insert_rows(0, 3, 2).unwrap();
            m.delete_columns(0, 4, 1).unwrap();
            // Both blocks cross formulas already in the sheet, so the rewrites are exercised.
            // Neither crosses A1, which `top` names: upstream leaves defined names alone on a
            // structural edit and emission does not, so the script keeps off that divergence.
            m.move_rows_action(0, 2, 2, 4).unwrap();
            m.move_columns_action(0, 2, 1, 1).unwrap();
            m.move_rows_action(0, 6, 2, 3).unwrap();
            m.evaluate();
        }};
    }

    #[test]
    fn structural_rewrite() {
        let mut oracle = crate::test::util::new_empty_model();
        script!(oracle);

        let mut a = CollabModel::new(1);
        a.new_sheet();
        script!(a);

        // The oracle populates every cell it touched; the collaborative model must agree on all
        // of them, and hold nothing the oracle does not.
        let cells = oracle.get_all_cells();
        assert!(cells.len() > 8);
        for cell in &cells {
            let (sheet, row, column) = (cell.index, cell.row, cell.column);
            assert_eq!(
                a.get_formatted_cell_value(sheet, row, column),
                oracle.get_formatted_cell_value(sheet, row, column),
                "value at ({sheet}, {row}, {column})"
            );
            assert_eq!(
                a.get_cell_formula(sheet, row, column),
                oracle.get_cell_formula(sheet, row, column),
                "formula at ({sheet}, {row}, {column})"
            );
        }
        assert_eq!(a.get_all_cells().len(), cells.len());
        // The rewrite really did happen. The reference across the insert grew to A1:A7; the row
        // move then sent row 7 to 5 and pulled the range's top end down with it, and the column
        // move carried the formula itself from B to C.
        assert_eq!(
            a.get_cell_formula(0, 5, 3),
            Ok(Some("=SUM(A1:A5)".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(0, 5, 3), Ok("13".to_string()));
        // The one into the deleted column broke, and column D was left where it was.
        assert_eq!(
            a.get_cell_formula(0, 1, 4),
            Ok(Some("=#REF!+1".to_string()))
        );
        // The last move reaches past every materialized row, so rows 6 and 7 land on 9 and 10 —
        // ordinals that only exist because the commit carried them.
        assert_eq!(a.get_formatted_cell_value(0, 9, 4), Ok("10".to_string()));
        // The moved rows carried their contents: row 2 held 2, and now row 9 does.
        assert_eq!(a.get_formatted_cell_value(0, 9, 1), Ok("2".to_string()));
        // A reference into the block follows the row it names, not the ordinal it had.
        assert_eq!(a.get_cell_formula(0, 1, 2), Ok(Some("=A3+1".to_string())));

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// A move racing an edit inside the block it moves. B addresses the cell by the ordinal it
    /// still sees, and identity addressing has to land that edit on the row's new ordinal.
    #[test]
    fn concurrent_move_and_edit() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for row in 1..=4 {
            a.set_user_input(0, row, 1, format!("{row}")).unwrap();
        }
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Rows 1 and 2 go to 3 and 4, landing on the last ordinal; B, still on the old view, edits
        // the second of them.
        a.move_rows_action(0, 1, 2, 2).unwrap();
        b.set_user_input(0, 2, 1, "edited".to_string()).unwrap();

        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        a.evaluate();
        b.evaluate();

        // The edit traveled with the row rather than staying on the ordinal it named.
        for m in [&a, &b] {
            assert_eq!(
                m.get_formatted_cell_value(0, 4, 1),
                Ok("edited".to_string())
            );
            assert_eq!(m.get_formatted_cell_value(0, 3, 1), Ok("1".to_string()));
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("3".to_string()));
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("4".to_string()));
        }
        assert_eq!(b.workbook, a.workbook);

        // The move above left minted keys on the tail. A second move reaching *past* that tail has
        // to materialize rows that still sort last, and a write far below has to land where it says.
        a.move_rows_action(0, 1, 1, 4).unwrap();
        a.set_user_input(0, 8, 1, "far".to_string()).unwrap();
        deliver(&mut b, 1, &a.flush());
        a.evaluate();
        b.evaluate();

        for m in [&a, &b] {
            // Row 1 went to 5, the rest shifted up one.
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("4".to_string()));
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("1".to_string()));
            assert_eq!(
                m.get_formatted_cell_value(0, 3, 1),
                Ok("edited".to_string())
            );
            assert_eq!(m.get_formatted_cell_value(0, 4, 1), Ok("".to_string()));
            assert_eq!(m.get_formatted_cell_value(0, 5, 1), Ok("3".to_string()));
            // Named row 8, reads back at row 8 — not at whatever ordinal a stale mint would give.
            assert_eq!(m.get_formatted_cell_value(0, 8, 1), Ok("far".to_string()));
            assert_eq!(m.workbook.worksheets[0].index.rows.len(), 8);
        }
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn concurrent_tail_move() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for row in 1..=3 {
            a.set_user_input(0, row, 1, format!("{row}")).unwrap(); // A1:A3=1..3
        }
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Row 6 is past the last materialized row on both replicas.
        // - A: moves it up one
        // - B: on the stale view, writes into a row that move materializes
        //      and moves row 1 down past it.
        a.move_rows_action(0, 6, 1, -1).unwrap(); // 6 -> 5
        b.set_user_input(0, 5, 1, "b".to_string()).unwrap(); // A5=b
        b.move_rows_action(0, 1, 1, 1).unwrap(); // 1 -> 2

        let (from_a, from_b) = (a.flush(), b.flush());
        // The same commits on two fresh replicas, delivered in opposite orders.
        let mut ab = CollabModel::new(3);
        let mut ba = CollabModel::new(4);
        deliver(&mut ab, 1, &setup);
        deliver(&mut ab, 1, &from_a);
        deliver(&mut ab, 2, &from_b);
        deliver(&mut ba, 1, &setup);
        deliver(&mut ba, 2, &from_b);
        deliver(&mut ba, 1, &from_a);
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        for m in [&mut a, &mut b, &mut ab, &mut ba] {
            m.evaluate();
        }

        // Row 6 landed between the two rows the commit minted, so it reads at 5; B's write went to
        // the row it named, which the move pushed down one; row 1 followed B's move to row 2.
        for m in [&a, &b, &ab, &ba] {
            // B moved row 1 -> 2: so A1 and A2 are swapped in places
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("2".to_string())); // A1=2
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("1".to_string())); // A2=1

            assert_eq!(m.get_formatted_cell_value(0, 3, 1), Ok("3".to_string())); // A3=3

            // B written A5=b, but A moved row 6 -> 5, so A5 is also swapped with A6
            assert_eq!(m.get_formatted_cell_value(0, 6, 1), Ok("b".to_string())); // A6=b
            assert_eq!(m.workbook.worksheets[0].index.rows.len(), 6);
        }
        assert_eq!(b.workbook, a.workbook);
        assert_eq!(ab.workbook, a.workbook);
        assert_eq!(ba.workbook, a.workbook);

        // Redelivery of the move commit to a replica that already has it is a no-op.
        let settled = projection(&b);
        deliver(&mut b, 1, &from_a);
        b.evaluate();
        assert_eq!(projection(&b), settled);
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn undo_tail_move() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for row in 1..=3 {
            a.set_user_input(0, row, 1, format!("{row}")).unwrap(); //A1:A3=1..3
        }
        a.flush();
        let before = projection(&a);
        // The rows are empty, so what tells a move is which row sits where.
        let rows = |a: &CollabModel<'_>| -> Vec<FractionalKey> {
            a.workbook.worksheets[0]
                .index
                .rows
                .view()
                .cloned()
                .collect()
        };
        let row = crate::collab::fractional_index::virtual_key;
        assert_eq!(rows(&a), [row(1), row(2), row(3)]);

        a.move_rows_action(0, 6, 1, -1).unwrap(); // row 6 -> 5
        let moved = a.flush();
        let after = [row(1), row(2), row(3), row(4), row(6), row(5)];
        assert_eq!(rows(&a), after);

        let invert = |commits: &[Commit]| -> Vec<Patch> {
            commits
                .iter()
                .rev()
                .flat_map(|commit| invert_patches(&commit.patches))
                .collect()
        };
        a.commit_local(invert(&moved));
        let undone = a.flush();
        assert_eq!(projection(&a), before);
        // The move is taken back. The rows it materialized are virtual: those stay, empty.
        assert_eq!(rows(&a), [row(1), row(2), row(3), row(4), row(5), row(6)]);

        // Redo is the inverse of the inverse.
        a.commit_local(invert(&undone));
        a.flush();
        assert_eq!(projection(&a), before);
        assert_eq!(rows(&a), after);
    }

    /// What a replica shows, which is what an undo has to restore: contents and formatting by
    /// ordinal position, plus the sheet and workbook fields. Deliberately not the CRDT
    /// bookkeeping — guards, tombstones and the append-only intern tables only move forward.
    fn projection(model: &CollabModel<'_>) -> String {
        let mut out = format!("{:?}\n", model.workbook.defined_names);
        for (sheet, ws) in model.workbook.worksheets.iter().enumerate() {
            let sheet = sheet as u32;
            out += &format!(
                "{} {:?} {:?} {} {:?} {:?}\n",
                ws.name, ws.color, ws.state, ws.show_grid_lines, ws.merged_cells, ws.comments
            );
            // What a row and a column nobody ever reached report.
            let plain_column = (model.get_column_width(sheet, LAST_COLUMN), Ok(false));
            let plain_row = (model.get_row_height(sheet, LAST_ROW), Ok(false));
            let plain_cell = (Ok(String::new()), Ok(None));
            for column in 1..=ws.index.cols.len() as i32 {
                let shown = (
                    model.get_column_width(sheet, column),
                    model.is_column_hidden(sheet, column),
                );
                if shown != plain_column {
                    out += &format!("c{column} {:?} {:?}\n", shown.0, shown.1);
                }
            }
            for row in 1..=ws.index.rows.len() as i32 {
                let shown = (
                    model.get_row_height(sheet, row),
                    model.is_row_hidden(sheet, row),
                );
                if shown != plain_row {
                    out += &format!("r{row} {:?} {:?}\n", shown.0, shown.1);
                }
                for column in 1..=ws.index.cols.len() as i32 {
                    let shown = (
                        model.get_localized_cell_content(sheet, row, column),
                        model.get_cell_style_or_none(sheet, row, column),
                    );
                    if shown != plain_cell {
                        out += &format!("{row},{column} {:?} {:?}\n", shown.0, shown.1);
                    }
                }
            }
        }
        out
    }

    /// Undo is a new commit carrying the inverses, and it has to land the projection back where it
    /// started.
    #[test]
    fn undo_inverse() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "=A1*2".to_string()).unwrap();
        a.set_row_height(0, 1, 30.0).unwrap();
        a.set_column_width(0, 1, 80.0).unwrap();
        a.new_defined_name("kept", None, "Sheet1!$A$1").unwrap();
        a.flush();
        let before = projection(&a);
        let (height, width) = (
            a.get_row_height(0, 1).unwrap(),
            a.get_column_width(0, 1).unwrap(),
        );

        let mut style = Style::default();
        style.font.b = true;
        a.set_user_input(0, 1, 1, "99".to_string()).unwrap();
        a.set_cell_style(0, 1, 1, &style).unwrap();
        a.update_cell_with_formula(0, 2, 1, "=A1*3".to_string())
            .unwrap();
        a.set_row_height(0, 1, 55.0).unwrap();
        a.set_column_width(0, 1, 120.0).unwrap();
        a.set_row_hidden(0, 2, true).unwrap();
        a.new_defined_name("temp", None, "Sheet1!$A$2").unwrap();
        a.update_defined_name("kept", None, "kept", None, "Sheet1!$A$2")
            .unwrap();
        let merged = RangeRef::parse_a1("A1:B2").unwrap();
        a.set_merged_range(0, &merged, true).unwrap();
        a.set_comment(0, 1, 1, Some(("note".to_string(), "me".to_string())))
            .unwrap();
        a.set_sheet_color(0, &Color::Rgb("#ff0000".to_string()))
            .unwrap();
        assert_ne!(projection(&a), before);

        // One commit, the inverses of every edit, newest first.
        let undo: Vec<Patch> = a
            .flush()
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);

        assert_eq!(projection(&a), before);
        assert_eq!(a.workbook.defined_names.len(), 1);
        assert_eq!(a.get_row_height(0, 1), Ok(height));
        assert_eq!(a.get_column_width(0, 1), Ok(width));
        assert!(!a.is_row_hidden(0, 2).unwrap());
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("2".to_string()));
    }

    #[test]
    fn delete_beats_older_write() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 1, "anchor".to_string()).unwrap();
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Stamped below the deletes, but reaching A only after them.
        b.set_user_input(0, 2, 2, "old".to_string()).unwrap();
        // Row 3 holds nothing outside the doomed column, so B's map for it empties.
        b.set_user_input(0, 3, 1, "old-col".to_string()).unwrap();
        a.delete_rows(0, 2, 1).unwrap();
        a.delete_columns(0, 1, 1).unwrap();

        let late = b.flush();
        let deletes = a.flush();
        deliver(&mut b, 1, &deletes);
        deliver(&mut a, 2, &late);

        // Shared strings are interned per replica, so only the sheet itself has to match.
        let (a_ws, b_ws) = (&a.workbook.worksheets[0], &b.workbook.worksheets[0]);
        assert!(a_ws.sheet_data.is_empty()); // the deletes outrank the writes on both sides
        assert_eq!(b_ws.sheet_data, a_ws.sheet_data);
        assert_eq!(b_ws.index, a_ws.index);
    }

    #[test]
    fn undo_delete_concurrent() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 1, "keep".to_string()).unwrap();
        a.set_user_input(0, 2, 2, "edit-me".to_string()).unwrap();
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        a.delete_rows(0, 2, 1).unwrap();
        // Later in program order, so the shared clock stamps it above the delete and the restores.
        b.set_user_input(0, 2, 2, "999".to_string()).unwrap();

        // Undo: one commit carrying the inverses of the delete, newest first.
        let deletes = a.flush();
        let undo: Vec<Patch> = deletes
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);

        let undone = a.flush();
        deliver(&mut b, 1, &deletes);
        // B's newer edit keeps row 2 live, holding only that edit until the undo.
        assert_eq!(b.get_formatted_cell_value(0, 2, 2), Ok("999".to_string()));
        assert_eq!(b.get_formatted_cell_value(0, 2, 1), Ok("".to_string()));
        deliver(&mut b, 1, &undone);
        deliver(&mut a, 2, &b.flush());
        a.evaluate();
        b.evaluate();

        // Both cells came back: the undo is stamped after B's edit, so it wins the contested one.
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("keep".to_string()));
            assert_eq!(
                m.get_formatted_cell_value(0, 2, 2),
                Ok("edit-me".to_string())
            );
        }
        assert_eq!(
            b.workbook.worksheets[0].index.registers,
            a.workbook.worksheets[0].index.registers
        );
        assert_eq!(b.workbook, a.workbook);
    }

    /// Writes newer than a row delete bring the row back wherever they land, before or after the
    /// delete's undo, and outrank the undo's older restore.
    #[test]
    fn write_after_undo_of_concurrent_row_delete_survives() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "top".to_string()).unwrap(); // A: A1=top
        a.set_user_input(0, 2, 1, "keep".to_string()).unwrap(); // A: A2=keep
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        let mut c = CollabModel::new(3);
        deliver(&mut b, 1, &setup);
        deliver(&mut c, 1, &setup);

        a.delete_rows(0, 2, 1).unwrap(); // delete row 2 -> delete A2
        let deleted = a.flush();
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let undone = a.flush(); // undo delete row 2 -> restore A2=keep

        // Program order stamps both above the undo: B2 was empty at the delete, A2 is restored by it.
        b.set_user_input(0, 2, 2, "late".to_string()).unwrap(); // B: B2=late
        b.set_user_input(0, 2, 1, "overwrite".to_string()).unwrap(); // B: A2=overwrite
        let late = b.flush();

        // deleted: A's delete row 2 at t1
        // undone: A's undo delete row 2 + restore A2=keep at t2
        // late: B's [B2=late, A2=overwrite] at t3
        deliver(&mut a, 2, &late);
        deliver(&mut b, 1, &deleted);
        deliver(&mut b, 1, &undone);
        deliver(&mut c, 1, &deleted);

        // for C deliver B's patch in-between 2 patches from A
        deliver(&mut c, 2, &late);

        // The undo has not arrived yet, but B's writes are newer than the delete: row 2 is back,
        // holding only them.
        assert_eq!(c.get_formatted_cell_value(0, 2, 2), Ok("late".to_string()));
        assert_eq!(
            c.get_formatted_cell_value(0, 2, 1),
            Ok("overwrite".to_string())
        );
        let expected = WorksheetDimension::new(1, 2, 1, 2);
        assert_eq!(c.workbook.worksheets[0].dimension(), expected);

        // deliver A's undo delete row 2 to C
        deliver(&mut c, 1, &undone);

        let expected = WorksheetDimension::new(1, 2, 1, 2);
        for m in [&mut a, &mut b, &mut c] {
            m.evaluate();
            // final state on all peers:
            // A1=top at t1 (made by A)
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("top".to_string()));
            // A2=overwrite at t3 (made by B)
            assert_eq!(
                m.get_formatted_cell_value(0, 2, 1),
                Ok("overwrite".to_string())
            );
            // B2=late at t3 (made by B)
            assert_eq!(m.get_formatted_cell_value(0, 2, 2), Ok("late".to_string()));
            assert_eq!(m.workbook.worksheets[0].dimension(), expected);
        }
        assert_eq!(b.workbook, a.workbook);
        assert_eq!(c.workbook, a.workbook);
    }

    #[test]
    fn write_older_than_row_delete_stays_dead_after_undo() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 1, "keep".to_string()).unwrap(); // A: A2=keep (t1)
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        b.set_user_input(0, 2, 2, "early".to_string()).unwrap(); // B: B2=early (t2)
        let early = b.flush();

        a.delete_rows(0, 2, 1).unwrap(); // delete row 2 -> delete A2 (t3)
        let deleted = a.flush();
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let undone = a.flush(); // undo delete row 2 -> restore A2=keep (t4)

        // A sees the write only after the undo revived the row; B sees it before the delete.
        deliver(&mut a, 2, &early); // B's B2=early (t2)
        deliver(&mut b, 1, &deleted); // A's delete row 2 (t3)
        deliver(&mut b, 1, &undone); // A's undo delete row 2 (t4)

        for m in [&mut a, &mut b] {
            m.evaluate();
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("keep".to_string()));
            assert_eq!(m.get_formatted_cell_value(0, 2, 2), Ok("".to_string()));
        }
        // shared_strings fills in arrival order: tracked separately.
        assert_eq!(b.workbook.worksheets, a.workbook.worksheets);
    }

    /// Three replicas of one sheet, set up from `cells` written by A.
    fn replicas(cells: &[(i32, i32, &str)]) -> [CollabModel<'static>; 3] {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for &(row, column, text) in cells {
            a.set_user_input(0, row, column, text.to_string()).unwrap();
        }
        let setup = a.flush();
        let (mut b, mut c) = (CollabModel::new(2), CollabModel::new(3));
        deliver(&mut b, 1, &setup);
        deliver(&mut c, 1, &setup);
        [a, b, c]
    }

    /// A's `deleted` and B's newer `edit`, delivered in both orders, and to C delete first.
    fn deliver_delete_and_edit(
        [a, b, c]: &mut [CollabModel<'static>; 3],
        deleted: &[Commit],
        edit: &[Commit],
    ) {
        deliver(a, 2, edit);
        deliver(b, 1, deleted);
        deliver(c, 1, deleted);
        deliver(c, 2, edit);
    }

    /// Every replica shows `expected` (row, column, text) and holds the same sheets.
    fn assert_converged(models: &mut [CollabModel<'static>], expected: &[(i32, i32, &str)]) {
        for m in models.iter_mut() {
            m.evaluate();
            for &(row, column, text) in expected {
                assert_eq!(
                    m.get_formatted_cell_value(0, row, column),
                    Ok(text.to_string()),
                    "({row}, {column})"
                );
            }
            crate::collab::spill::test::assert_image(m);
        }
        let (a, rest) = models.split_first().unwrap();
        for b in rest {
            assert_eq!(
                b.workbook.worksheets[0].dimension(),
                a.workbook.worksheets[0].dimension()
            );
            // shared_strings fills in arrival order: tracked separately.
            assert_eq!(b.workbook.worksheets, a.workbook.worksheets);
        }
    }

    /// An edit newer than a row delete brings the row back, holding only that edit.
    #[test]
    fn edit_newer_than_row_delete_revives_row() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below")]);
        let [a, b, _] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.set_user_input(0, 2, 2, "new".to_string()).unwrap(); // stamped after the delete
        let edit = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &edit);
        assert_converged(
            &mut models,
            &[(1, 1, "top"), (2, 1, ""), (2, 2, "new"), (3, 1, "below")],
        );
        let expected = WorksheetDimension::new(1, 3, 1, 2);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
        // The edit's touch keeps the row shown, and the snapshot's index carries it.
        let restored = CollabModel::decode(&models[0].encode(), 4).unwrap();
        assert_eq!(restored.workbook.worksheets, models[0].workbook.worksheets);
    }

    #[test]
    fn snapshot_keeps_the_touch_of_an_edit_in_a_deleted_row() {
        let [mut a, mut b, mut c] = replicas(&[(1, 1, "x"), (1, 2, "y"), (2, 1, "z"), (3, 3, "q")]);
        b.delete_columns(0, 2, 1).unwrap(); // stamped first, unseen by A
        let deleted_column = b.flush();
        a.set_user_input(0, 2, 2, "w".to_string()).unwrap(); // B2, newer than the column delete
        let edit = a.flush();
        a.delete_rows(0, 2, 1).unwrap(); // newer still: B2's guard goes with its row
        let deleted_row = a.flush();
        for m in [&mut b, &mut c] {
            deliver(m, 1, &edit);
            deliver(m, 1, &deleted_row);
        }

        let mut restored = CollabModel::decode(&c.encode(), 4).unwrap();
        assert_eq!(restored.workbook, c.workbook);
        for m in [&mut a, &mut c, &mut restored] {
            deliver(m, 2, &deleted_column);
        }
        // Column B stays, as the edit touched it after the delete; B1 is older than the delete.
        assert_eq!(restored.workbook.worksheets[0].index.cols.len(), 3);
        assert_converged(
            &mut [a, b, c, restored],
            &[(1, 1, "x"), (1, 2, ""), (2, 3, "q")],
        );
    }

    #[test]
    fn row_delete_between_two_edits_converges_in_every_order() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below")]);
        let base = models[0].encode();
        let [a, b, c] = &mut models;
        c.set_user_input(0, 2, 3, "7".to_string()).unwrap(); // stamped before the delete
        let older = (3, c.flush());
        a.delete_rows(0, 2, 1).unwrap();
        let deleted = (1, a.flush());
        b.set_user_input(0, 2, 2, "8".to_string()).unwrap(); // stamped after the delete
        let newer = (2, b.flush());

        let commits = [&older, &deleted, &newer];
        let mut replicas = Vec::new();
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut m = CollabModel::decode(&base, 4).unwrap();
            for i in order {
                let (session, commits) = commits[i];
                deliver(&mut m, *session, commits);
            }
            replicas.push(m);
        }
        assert_converged(
            &mut replicas,
            &[
                (1, 1, "top"),
                (2, 1, ""),
                (2, 2, "8"),
                (2, 3, ""),
                (3, 1, "below"),
            ],
        );
        let expected = WorksheetDimension::new(1, 3, 1, 2);
        assert_eq!(replicas[0].workbook.worksheets[0].dimension(), expected);
    }

    /// An edit newer than a column delete brings the column back, holding only that edit.
    #[test]
    fn edit_newer_than_column_delete_revives_column() {
        let mut models = replicas(&[(1, 1, "left"), (1, 2, "keep"), (1, 3, "right")]);
        let [a, b, _] = &mut models;
        a.delete_columns(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.set_user_input(0, 2, 2, "new".to_string()).unwrap(); // stamped after the delete
        let edit = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &edit);
        assert_converged(
            &mut models,
            &[(1, 1, "left"), (1, 2, ""), (2, 2, "new"), (1, 3, "right")],
        );
        let expected = WorksheetDimension::new(1, 2, 1, 3);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
        let restored = CollabModel::decode(&models[0].encode(), 4).unwrap();
        assert_eq!(restored.workbook.worksheets, models[0].workbook.worksheets);
    }

    /// A column delete that takes the only newer cell of a revived row leaves the row back; where
    /// the column delete came first, that cell was dead but still revived it.
    #[test]
    fn column_delete_taking_last_newer_cell_keeps_revived_row() {
        // C1 materializes column B everywhere, so the column delete names a key every replica knows.
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below"), (1, 3, "c1")]);
        let [a, b, c] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        let row_deleted = a.flush();
        b.set_user_input(0, 2, 2, "new".to_string()).unwrap(); // after the row delete
        let edit = b.flush();
        a.delete_columns(0, 2, 1).unwrap(); // after the edit
        let col_deleted = a.flush();

        deliver(a, 2, &edit);
        deliver(b, 1, &row_deleted);
        deliver(b, 1, &col_deleted);
        deliver(c, 1, &row_deleted);
        deliver(c, 2, &edit);
        assert_eq!(c.get_formatted_cell_value(0, 2, 2), Ok("new".to_string()));
        deliver(c, 1, &col_deleted);

        assert_converged(
            &mut models,
            &[
                (1, 1, "top"),
                (1, 2, "c1"),
                (2, 1, ""),
                (2, 2, ""),
                (3, 1, "below"),
            ],
        );
        let expected = WorksheetDimension::new(1, 3, 1, 2);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
    }

    /// An edit newer than both deletes of its row and its column brings both back.
    #[test]
    fn edit_newer_than_row_and_column_delete_revives_both() {
        let mut models = replicas(&[
            (1, 1, "a1"),
            (1, 2, "b1"),
            (2, 1, "a2"),
            (2, 2, "b2"),
            (3, 3, "c3"),
        ]);
        let [a, b, _] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        a.delete_columns(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.set_user_input(0, 2, 2, "new".to_string()).unwrap(); // stamped after both deletes
        let edit = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &edit);
        assert_converged(
            &mut models,
            &[
                (1, 1, "a1"),
                (1, 2, ""),
                (2, 1, ""),
                (2, 2, "new"),
                (3, 3, "c3"),
            ],
        );
        let expected = WorksheetDimension::new(1, 3, 1, 3);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
    }

    /// A clear newer than a row delete brings the row back, empty.
    #[test]
    fn clear_newer_than_row_delete_revives_row_empty() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below")]);
        let [a, b, _] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.cell_clear_contents(0, 2, 1).unwrap(); // stamped after the delete
        let clear = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &clear);
        assert_converged(&mut models, &[(1, 1, "top"), (2, 1, ""), (3, 1, "below")]);
        let expected = WorksheetDimension::new(1, 3, 1, 1);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
        assert_eq!(models[0].workbook.worksheets[0].index.rows.len(), 3);
    }

    /// Clearing the only newer cell of a revived row leaves the row back.
    #[test]
    fn clearing_the_last_newer_cell_keeps_revived_row() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below")]);
        let [a, b, c] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.set_user_input(0, 2, 2, "new".to_string()).unwrap(); // stamped after the delete
        let edit = b.flush();
        b.cell_clear_contents(0, 2, 2).unwrap();
        let clear = b.flush();

        deliver(a, 2, &edit);
        deliver(a, 2, &clear);
        deliver(b, 1, &deleted);
        deliver(c, 1, &deleted);
        deliver(c, 2, &edit);
        assert_eq!(c.get_formatted_cell_value(0, 2, 2), Ok("new".to_string()));
        assert_eq!(c.get_formatted_cell_value(0, 3, 1), Ok("below".to_string()));
        deliver(c, 2, &clear);

        assert_converged(
            &mut models,
            &[(1, 1, "top"), (2, 1, ""), (2, 2, ""), (3, 1, "below")],
        );
        let expected = WorksheetDimension::new(1, 3, 1, 1);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
    }

    #[test]
    fn dimension_of_an_empty_sheet() {
        let mut m = CollabModel::new(1);
        m.new_sheet();
        let expected = WorksheetDimension::new(1, 1, 1, 1);
        assert_eq!(m.workbook.worksheets[0].dimension(), expected);
    }

    /// The extent is in display order, not in the key order of the rows holding cells.
    #[test]
    fn dimension_follows_moved_rows() {
        let mut m = CollabModel::new(1);
        m.new_sheet();
        for (row, column) in [(1, 1), (2, 2), (3, 3)] {
            m.set_user_input(0, row, column, "x".to_string()).unwrap();
        }
        m.insert_rows(0, 4, 3).unwrap();
        m.move_rows_action(0, 1, 1, 5).unwrap(); // the first row to row 6
        let expected = WorksheetDimension::new(1, 6, 1, 3);
        assert_eq!(m.workbook.worksheets[0].dimension(), expected);
        m.move_rows_action(0, 6, 1, -4).unwrap(); // back between the other two
        let expected = WorksheetDimension::new(1, 3, 1, 3);
        assert_eq!(m.workbook.worksheets[0].dimension(), expected);
        assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("x".to_string()));
    }

    /// A deleted outermost row leaves the extent; an edit newer than the delete brings it back.
    #[test]
    fn dimension_counts_a_revived_outermost_row() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "mid"), (3, 1, "last")]);
        let [a, b, _] = &mut models;
        a.delete_rows(0, 3, 1).unwrap();
        let deleted = a.flush();
        let expected = WorksheetDimension::new(1, 2, 1, 1);
        assert_eq!(a.workbook.worksheets[0].dimension(), expected);
        b.set_user_input(0, 3, 2, "new".to_string()).unwrap(); // stamped after the delete
        let edit = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &edit);
        assert_converged(&mut models, &[(3, 1, ""), (3, 2, "new")]);
        let expected = WorksheetDimension::new(1, 3, 1, 2);
        assert_eq!(models[0].workbook.worksheets[0].dimension(), expected);
    }

    #[test]
    fn dimension_shrinks_when_a_column_delete_takes_the_outermost_cells() {
        let mut m = CollabModel::new(1);
        m.new_sheet();
        for (row, column) in [(2, 2), (3, 3), (4, 4)] {
            m.set_user_input(0, row, column, "x".to_string()).unwrap();
        }
        assert_eq!(
            m.workbook.worksheets[0].dimension(),
            WorksheetDimension::new(2, 4, 2, 4)
        );
        m.delete_columns(0, 4, 1).unwrap();
        assert_eq!(
            m.workbook.worksheets[0].dimension(),
            WorksheetDimension::new(2, 3, 2, 3)
        );
        m.delete_columns(0, 2, 1).unwrap(); // C3 becomes B3
        assert_eq!(
            m.workbook.worksheets[0].dimension(),
            WorksheetDimension::new(3, 3, 2, 2)
        );
    }

    #[test]
    fn dimension_includes_a_cse_area() {
        let mut m = CollabModel::new(1);
        m.new_sheet();
        m.set_user_input(0, 1, 1, "x".to_string()).unwrap();
        m.set_user_array_formula(0, 2, 2, 3, 4, "=1").unwrap(); // B2:D5
        let expected = WorksheetDimension::new(1, 5, 1, 4);
        assert_eq!(m.workbook.worksheets[0].dimension(), expected);
        m.evaluate();
        assert_eq!(m.workbook.worksheets[0].dimension(), expected);
    }

    /// The inverse of `commits`, newest first: what an undo commits.
    fn inverse(commits: &[Commit]) -> Vec<Patch> {
        (commits.iter().rev())
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect()
    }

    /// Undoing the delete of a moved row puts it back where it was deleted, with its cells; redo
    /// deletes it again.
    #[test]
    fn undo_of_moved_row_delete_restores_it_in_place() {
        let mut models = replicas(&[(1, 1, "r1"), (2, 1, "r2"), (3, 1, "r3"), (4, 1, "r4")]);
        let [a, b, c] = &mut models;
        a.move_rows_action(0, 2, 1, 2).unwrap(); // r2 to row 4
        a.delete_rows(0, 4, 1).unwrap();
        let deleted = a.flush();
        a.commit_local(inverse(&deleted[1..]));
        let undone = a.flush();
        for m in [b, c] {
            deliver(m, 1, &deleted);
            deliver(m, 1, &undone);
        }
        let restored = [(1, 1, "r1"), (2, 1, "r3"), (3, 1, "r4"), (4, 1, "r2")];
        assert_converged(&mut models, &restored);

        let [a, b, c] = &mut models;
        a.commit_local(inverse(&undone));
        let redone = a.flush();
        deliver(b, 1, &redone);
        deliver(c, 1, &redone);
        let deleted = [(1, 1, "r1"), (2, 1, "r3"), (3, 1, "r4"), (4, 1, "")];
        assert_converged(&mut models, &deleted);
        assert_eq!(models[0].workbook.worksheets[0].index.rows.len(), 3);
    }

    /// [`undo_of_moved_row_delete_restores_it_in_place`] for a column.
    #[test]
    fn undo_of_moved_column_delete_restores_it_in_place() {
        let mut models = replicas(&[(1, 1, "c1"), (1, 2, "c2"), (1, 3, "c3"), (1, 4, "c4")]);
        let [a, b, c] = &mut models;
        a.move_columns_action(0, 2, 1, 2).unwrap(); // c2 to column 4
        a.delete_columns(0, 4, 1).unwrap();
        let deleted = a.flush();
        a.commit_local(inverse(&deleted[1..]));
        let undone = a.flush();
        for m in [b, c] {
            deliver(m, 1, &deleted);
            deliver(m, 1, &undone);
        }
        let restored = [(1, 1, "c1"), (1, 2, "c3"), (1, 3, "c4"), (1, 4, "c2")];
        assert_converged(&mut models, &restored);

        let [a, b, c] = &mut models;
        a.commit_local(inverse(&undone));
        let redone = a.flush();
        deliver(b, 1, &redone);
        deliver(c, 1, &redone);
        let deleted = [(1, 1, "c1"), (1, 2, "c3"), (1, 3, "c4"), (1, 4, "")];
        assert_converged(&mut models, &deleted);
        assert_eq!(models[0].workbook.worksheets[0].index.cols.len(), 3);
    }

    /// The undo of a moved row's delete racing B's newer move of that row: B's move holds the
    /// position, the undo restores the cells, in every delivery order.
    #[test]
    fn undo_of_moved_row_delete_races_a_concurrent_move() {
        let mut models = replicas(&[(1, 1, "r1"), (2, 1, "r2"), (3, 1, "r3"), (4, 1, "r4")]);
        let [a, b, c] = &mut models;
        a.move_rows_action(0, 2, 1, 2).unwrap(); // r2 to row 4
        a.delete_rows(0, 4, 1).unwrap();
        let deleted = a.flush();
        a.commit_local(inverse(&deleted[1..]));
        let undone = a.flush();
        b.move_rows_action(0, 2, 1, -1).unwrap(); // r2 to row 1, stamped after the undo
        let moved = b.flush();

        deliver(a, 2, &moved);
        deliver(b, 1, &deleted);
        deliver(b, 1, &undone);
        deliver(c, 1, &deleted);
        deliver(c, 2, &moved);
        deliver(c, 1, &undone);
        assert_converged(
            &mut models,
            &[(1, 1, "r2"), (2, 1, "r1"), (3, 1, "r3"), (4, 1, "r4")],
        );
    }

    /// [`undo_of_moved_row_delete_races_a_concurrent_move`] for a column.
    #[test]
    fn undo_of_moved_column_delete_races_a_concurrent_move() {
        let mut models = replicas(&[(1, 1, "c1"), (1, 2, "c2"), (1, 3, "c3"), (1, 4, "c4")]);
        let [a, b, c] = &mut models;
        a.move_columns_action(0, 2, 1, 2).unwrap(); // c2 to column 4
        a.delete_columns(0, 4, 1).unwrap();
        let deleted = a.flush();
        a.commit_local(inverse(&deleted[1..]));
        let undone = a.flush();
        b.move_columns_action(0, 2, 1, -1).unwrap(); // c2 to column 1, stamped after the undo
        let moved = b.flush();

        deliver(a, 2, &moved);
        deliver(b, 1, &deleted);
        deliver(b, 1, &undone);
        deliver(c, 1, &deleted);
        deliver(c, 2, &moved);
        deliver(c, 1, &undone);
        assert_converged(
            &mut models,
            &[(1, 1, "c2"), (1, 2, "c1"), (1, 3, "c3"), (1, 4, "c4")],
        );
    }

    /// B's move stamped between A's delete and its undo: the undo is newest, so the row is back
    /// where it was deleted, with its cells, whether B's move arrives before or after the undo.
    #[test]
    fn undo_of_moved_row_delete_outranks_an_older_concurrent_move() {
        let mut models = replicas(&[(1, 1, "r1"), (2, 1, "r2"), (3, 1, "r3"), (4, 1, "r4")]);
        let [a, b, c] = &mut models;
        a.move_rows_action(0, 2, 1, 2).unwrap(); // r2 to row 4
        a.delete_rows(0, 4, 1).unwrap();
        let deleted = a.flush();
        b.move_rows_action(0, 2, 1, -1).unwrap(); // r2 to row 1, after the delete
        let moved = b.flush();
        a.commit_local(inverse(&deleted[1..])); // after B's move
        let undone = a.flush();

        deliver(a, 2, &moved);
        deliver(b, 1, &deleted);
        deliver(b, 1, &undone);
        deliver(c, 1, &deleted);
        deliver(c, 2, &moved);
        deliver(c, 1, &undone);
        assert_converged(
            &mut models,
            &[(1, 1, "r1"), (2, 1, "r3"), (3, 1, "r4"), (4, 1, "r2")],
        );
    }

    /// [`undo_of_moved_row_delete_outranks_an_older_concurrent_move`] for a column.
    #[test]
    fn undo_of_moved_column_delete_outranks_an_older_concurrent_move() {
        let mut models = replicas(&[(1, 1, "c1"), (1, 2, "c2"), (1, 3, "c3"), (1, 4, "c4")]);
        let [a, b, c] = &mut models;
        a.move_columns_action(0, 2, 1, 2).unwrap(); // c2 to column 4
        a.delete_columns(0, 4, 1).unwrap();
        let deleted = a.flush();
        b.move_columns_action(0, 2, 1, -1).unwrap(); // c2 to column 1, after the delete
        let moved = b.flush();
        a.commit_local(inverse(&deleted[1..])); // after B's move
        let undone = a.flush();

        deliver(a, 2, &moved);
        deliver(b, 1, &deleted);
        deliver(b, 1, &undone);
        deliver(c, 1, &deleted);
        deliver(c, 2, &moved);
        deliver(c, 1, &undone);
        assert_converged(
            &mut models,
            &[(1, 1, "c1"), (1, 2, "c3"), (1, 3, "c4"), (1, 4, "c2")],
        );
    }

    /// A row property newer than a row delete is stored, but does not bring the row back.
    #[test]
    fn row_property_newer_than_row_delete_keeps_row_deleted() {
        let mut models = replicas(&[(1, 1, "top"), (2, 1, "keep"), (3, 1, "below")]);
        let [a, b, _] = &mut models;
        a.delete_rows(0, 2, 1).unwrap();
        let deleted = a.flush();
        b.set_row_height(0, 2, 40.0).unwrap(); // stamped after the delete
        let height = b.flush();

        deliver_delete_and_edit(&mut models, &deleted, &height);
        assert_converged(&mut models, &[(1, 1, "top"), (2, 1, "below"), (3, 1, "")]);
        for m in &models {
            assert_eq!(m.workbook.worksheets[0].index.rows.len(), 2);
            assert_eq!(m.get_row_height(0, 2), m.get_row_height(0, 1));
        }
    }

    #[test]
    fn row_height_newer_than_row_delete_comes_back_with_its_undo() {
        // 1. A deletes a default-height row
        // 2. B concurrently sets its height with a newer stamp
        // 3. A undoes delete
        // Output (up to discussion): B's row property update carries over undo delete
        use crate::collab::spill::test::{converged, peer, Peer};
        let (mut a, mut b) = (peer(1), peer(2));
        a.new_sheet().unwrap();
        a.set_user_input(0, 1, 1, "top").unwrap(); // A: A1="top"
        a.set_user_input(0, 3, 1, "below").unwrap(); // A: A3="below", row 2 exists, empty, default height
        let init = a.flush_send_queue();
        b.apply_external_diffs(&init).unwrap();

        a.delete_rows(0, 2, 1).unwrap(); // A: delete row 2
        b.set_rows_height(0, 2, 2, 40.0).unwrap(); // B (concurrently): set row 2 property
        let deleted = a.flush_send_queue();
        let height = b.flush_send_queue();

        // B's write alone does not bring the row back: it waits, hidden, for the undo.
        let hidden = |m: &Peer| {
            let sheet = &m.get_model().workbook.worksheets[0];
            assert_eq!(sheet.index.rows.len(), 2);
            assert_eq!(m.get_formatted_cell_value(0, 2, 1).unwrap(), "below");
            assert_eq!(m.get_row_height(0, 2), m.get_row_height(0, 1));
            assert_eq!(sheet.index.hidden_rows.len(), 1);
        };
        a.apply_external_diffs(&height).unwrap();
        hidden(&a);
        a.undo().unwrap(); // A: undo delete row 2
        let undone = a.flush_send_queue();
        b.apply_external_diffs(&deleted).unwrap();
        hidden(&b);
        b.apply_external_diffs(&undone).unwrap();

        let revived = |m: &Peer| {
            // after undo make sure that we have 3 rows
            let seen: Vec<String> = (1..=3)
                .map(|row| m.get_formatted_cell_value(0, row, 1).unwrap())
                .collect();
            assert_eq!(seen, ["top", "", "below"]);
            // row 2 (A: undo delete, B: set height) should have height restored after undo
            assert_eq!(m.get_row_height(0, 2), Ok(40.0));
            assert!(m.get_model().workbook.worksheets[0]
                .index
                .hidden_rows
                .is_empty());
        };
        revived(&a);
        revived(&b);
        converged(&mut a, &mut b);
        // Every order the undo can arrive in, after delete it undoes.
        let orders = [
            [&deleted, &height, &undone],
            [&deleted, &undone, &height],
            [&height, &deleted, &undone],
        ];
        for (n, order) in orders.into_iter().enumerate() {
            let mut c = peer(3 + n as u32);
            c.apply_external_diffs(&init).unwrap();
            for diffs in order {
                c.apply_external_diffs(diffs).unwrap();
            }
            revived(&c);
            converged(&mut a, &mut c);
            converged(&mut b, &mut c);
        }
    }

    #[test]
    fn undo_keeps_what_a_peer_wrote_concurrently() {
        let mut a = UserModel::<Stable>::from_model(CollabModel::new(1));
        let mut b = UserModel::<Stable>::from_model(CollabModel::new(2));
        a.new_sheet().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        for row in 1..=3 {
            a.set_user_input(0, row, 2, &format!("{}", row * 5))
                .unwrap(); // A: B1:B3=5,10,15
        }
        a.set_user_input(0, 1, 1, "a1").unwrap(); // A: A1=a1
        b.set_user_input(0, 2, 1, "7").unwrap(); // B: A2=7, materializing rows 1-2 and column A
        let (from_a, from_b) = (a.flush_send_queue(), b.flush_send_queue());
        b.apply_external_diffs(&from_a).unwrap();
        a.apply_external_diffs(&from_b).unwrap();

        fn shown(model: &UserModel<'static, Stable>, column: i32) -> Vec<String> {
            (1..=3)
                .map(|row| model.get_formatted_cell_value(0, row, column).unwrap())
                .collect()
        }
        for model in [&a, &b] {
            assert_eq!(shown(model, 1), ["a1", "7", ""]); // A1,A2,A3=a1,7,
        }

        // all rows/cols created are virtual, make sure that undo/redo doesn't destroy them

        b.undo().unwrap(); // undo A2=7
        a.apply_external_diffs(&b.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            assert_eq!(shown(model, 1), ["a1", "", ""]); // A1,A2,A3=a1,,
            assert_eq!(shown(model, 2), ["5", "10", "15"]); // B1,B2,B3=5,10,15
            let index = &model.get_model().workbook.worksheets[0].index;
            assert_eq!((index.rows.len(), index.cols.len()), (3, 2));
        }

        b.redo().unwrap(); // redo A2=7
        a.apply_external_diffs(&b.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            assert_eq!(shown(model, 1), ["a1", "7", ""]); // A1,A2,A3=a1,7,
            assert_eq!(shown(model, 2), ["5", "10", "15"]); // B1,B2,B3=5,10,15
        }
        assert_eq!(b.get_model().workbook, a.get_model().workbook);
    }

    #[test]
    fn undo_of_a_user_insert_takes_the_rows_back() {
        let mut a = UserModel::<Stable>::from_model(CollabModel::new(1));
        let mut b = UserModel::<Stable>::from_model(CollabModel::new(2));
        a.new_sheet().unwrap();
        for row in 1..=3 {
            a.set_user_input(0, row, 1, &format!("{row}")).unwrap(); // A1,A2,A3=1,2,3
        }
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        fn shown(model: &UserModel<'static, Stable>) -> Vec<String> {
            (1..=5)
                .map(|row| model.get_formatted_cell_value(0, row, 1).unwrap())
                .collect()
        }
        a.insert_rows(0, 2, 2).unwrap(); // between rows 1 and 2
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            assert_eq!(shown(model), ["1", "", "", "2", "3"]); // 2 empty rows inserted by A
            assert_eq!(model.get_model().workbook.worksheets[0].index.rows.len(), 5);
        }

        a.undo().unwrap(); // undo insert 2 rows
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            // we undo A insert 2 rows - this should destroy them (they are non-virtual)
            assert_eq!(shown(model), ["1", "2", "3", "", ""]);
            assert_eq!(model.get_model().workbook.worksheets[0].index.rows.len(), 3);
        }
        assert_eq!(b.get_model().workbook, a.get_model().workbook);
    }

    /// Rows inserted past the last one are the author's like any other, so undo takes them back.
    /// The rows it had to materialize on the way are virtual, and stay.
    #[test]
    fn undo_of_an_insert_past_the_tail_takes_the_rows_back() {
        use crate::collab::fractional_index::virtual_ordinal;

        let mut a = UserModel::<Stable>::from_model(CollabModel::new(1));
        let mut b = UserModel::<Stable>::from_model(CollabModel::new(2));
        a.new_sheet().unwrap();
        a.set_user_input(0, 1, 1, "1").unwrap(); // A1=1
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        fn rows(model: &UserModel<'static, Stable>) -> Vec<Option<u32>> {
            let index = &model.get_model().workbook.worksheets[0].index.rows;
            index.view().map(virtual_ordinal).collect()
        }
        a.insert_rows(0, 5, 2).unwrap(); // rows 5 and 6, past the only row
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            // Rows 2 to 4 are materialized, 5 and 6 inserted.
            assert_eq!(
                rows(model),
                [Some(1), Some(2), Some(3), Some(4), None, None]
            );
        }

        a.undo().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            assert_eq!(rows(model), [Some(1), Some(2), Some(3), Some(4)]);
            assert_eq!(model.get_formatted_cell_value(0, 1, 1).unwrap(), "1");
        }

        a.redo().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for model in [&a, &b] {
            assert_eq!(
                rows(model),
                [Some(1), Some(2), Some(3), Some(4), None, None]
            );
        }
        assert_eq!(b.get_model().workbook, a.get_model().workbook);
    }

    /// An insert means the same past the last row as inside the sheet: what a peer wrote at that
    /// row meanwhile moves down with it.
    #[test]
    fn insert_past_the_tail_displaces_a_concurrent_write() {
        fn execute(rows_before: i32) {
            let mut a = UserModel::<Stable>::from_model(CollabModel::new(1));
            let mut b = UserModel::<Stable>::from_model(CollabModel::new(2));
            a.new_sheet().unwrap();
            for row in 1..=rows_before {
                a.set_user_input(0, row, 1, &format!("{row}")).unwrap();
            }
            b.apply_external_diffs(&a.flush_send_queue()).unwrap();

            a.insert_rows(0, 5, 2).unwrap(); // A: two rows above row 5
            b.set_user_input(0, 5, 1, "b5").unwrap(); // B: A5=b5
            let (from_a, from_b) = (a.flush_send_queue(), b.flush_send_queue());
            b.apply_external_diffs(&from_a).unwrap();
            a.apply_external_diffs(&from_b).unwrap();

            for model in [&a, &b] {
                let shown: Vec<String> = (5..=7)
                    .map(|row| model.get_formatted_cell_value(0, row, 1).unwrap())
                    .collect();
                assert_eq!(shown, ["", "", "b5"], "rows before: {rows_before}");
            }
            assert_eq!(
                b.get_model().workbook,
                a.get_model().workbook,
                "rows before: {rows_before}"
            );
        }

        execute(6); // inside the sheet
        execute(4); // right after the last row
        execute(1); // well past it
    }

    #[test]
    fn tail_insert_before_a_dead_corner_grows_the_range() {
        // Rows: A7 sums C6:C11; B deletes rows 10-12 while A inserts three rows above row 11.
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 7, 1, "=SUM(C$6:$C11)".to_string())
            .unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.delete_rows(0, 10, 3).unwrap();
        a.insert_rows(0, 11, 3).unwrap();
        exchange(&mut a, &mut b);
        for model in [&a, &b] {
            let formula = Some("=SUM(C$6:$C12)".to_string());
            assert_eq!(model.get_cell_formula(0, 7, 1), Ok(formula));
        }

        // Columns: E2 sums E6:F6; A deletes columns F-H while B inserts a column before F.
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 5, "=SUM(E$6:$F6)".to_string())
            .unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        a.delete_columns(0, 6, 3).unwrap();
        b.insert_columns(0, 6, 1).unwrap();
        exchange(&mut a, &mut b);
        for model in [&a, &b] {
            let formula = Some("=SUM(E$6:$F6)".to_string());
            assert_eq!(model.get_cell_formula(0, 2, 5), Ok(formula));
        }
    }

    #[test]
    fn undo_move_concurrent() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap(); // A1=1
        a.set_user_input(0, 2, 1, "2".to_string()).unwrap(); // A2=2
        a.set_user_input(0, 3, 1, "3".to_string()).unwrap(); // A3=3
        a.set_user_input(0, 1, 2, "=A2*10".to_string()).unwrap(); // B1
        let cell_count = a.get_all_cells().len();
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Peer A: move row A2 past the tail (to A6)
        a.move_rows_action(0, 2, 1, 4).unwrap();
        a.evaluate();
        assert_eq!(a.get_cell_formula(0, 1, 2), Ok(Some("=A6*10".to_string())));
        assert_eq!(a.get_formatted_cell_value(0, 6, 1), Ok("2".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("20".to_string()));

        // Peer B never saw the move: the edit names the row's identity and must follow it both ways
        b.set_user_input(0, 2, 1, "20".to_string()).unwrap(); // A2=20

        // Peer A: undo recent move
        let moved = a.flush();
        let undo: Vec<Patch> = moved
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let undone = a.flush();

        deliver(&mut b, 1, &moved);
        deliver(&mut b, 1, &undone);
        deliver(&mut a, 2, &b.flush());
        a.evaluate();
        b.evaluate();

        for m in [&a, &b] {
            // A2=20 -> Peer B change is still in effect
            assert_eq!(m.get_formatted_cell_value(0, 2, 1), Ok("20".to_string()));
            // B1=A2*10 -> Peer A undo move (A2->A6) is in effect
            assert_eq!(m.get_cell_formula(0, 1, 2), Ok(Some("=A2*10".to_string())));
            assert_eq!(m.get_formatted_cell_value(0, 1, 2), Ok("200".to_string()));
            // A6 (move destination) has no value
            assert_eq!(m.get_formatted_cell_value(0, 6, 1), Ok("".to_string()));
        }
        assert_eq!(a.get_all_cells().len(), cell_count);
        assert_eq!(b.workbook, a.workbook);

        // Redo: the inverse of the inverse.
        let redo: Vec<Patch> = undone
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(redo);
        deliver(&mut b, 1, &a.flush());
        a.evaluate();
        b.evaluate();

        for m in [&a, &b] {
            // Peer A redo moves A2 back to A6, but that doesn't conflict with Peer's B change A2=20
            assert_eq!(m.get_formatted_cell_value(0, 6, 1), Ok("20".to_string()));
            assert_eq!(m.get_cell_formula(0, 1, 2), Ok(Some("=A6*10".to_string())));
            assert_eq!(m.get_formatted_cell_value(0, 1, 2), Ok("200".to_string()));
        }
        assert_eq!(b.workbook, a.workbook);
    }

    fn area(row: i32, column: i32, width: i32, height: i32) -> Area {
        Area {
            sheet: 0,
            row,
            column,
            width,
            height,
        }
    }

    fn bold() -> Style {
        let mut style = Style::default();
        style.font.b = true;
        style
    }

    fn italic() -> Style {
        let mut style = Style::default();
        style.font.i = true;
        style
    }

    fn struck() -> Style {
        let mut style = Style::default();
        style.font.strike = true;
        style
    }

    /// How many patches of one kind a commit carries.
    fn count(commit: &Commit, kind: fn(&Patch) -> bool) -> usize {
        commit.patches.iter().filter(|p| kind(p)).count()
    }

    fn style_targets(commit: &Commit) -> impl Iterator<Item = &CellTarget> {
        (commit.patches.iter()).filter_map(|p| match p {
            Patch::SetCellStyle { at, .. } => Some(at),
            _ => None,
        })
    }

    #[test]
    fn range_style_emits_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        let percent = Style {
            num_fmt: "0%".to_string(),
            ..Default::default()
        };
        a.set_cell_style(0, 1, 1, &percent).unwrap();
        let setup = a.flush();
        let before = projection(&a);

        a.update_range_style(&area(1, 1, 5, 100), "num_fmt", "0.00")
            .unwrap();
        let commits = a.flush();
        // A1's `prev` differs, so it is a group of its own; column A then holds rows 2..=100 only.
        let targets = style_targets(&commits[0]);
        let shapes: Vec<(bool, usize)> = targets
            .map(|t| (matches!(t, CellTarget::Block(..)), t.len()))
            .collect();
        assert_eq!(shapes, [(false, 1), (true, 400), (true, 99)]);
        for (row, column) in [(1, 1), (2, 1), (100, 5)] {
            let style = a.get_style_for_cell(0, row, column).unwrap();
            assert_eq!(style.num_fmt, "0.00");
        }
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);

        // Undo restores every cell; redo reapplies.
        let bold = projection(&a);
        let undo = invert_patches(&commits[0].patches);
        a.commit_local(undo.clone());
        assert_eq!(projection(&a), before);
        a.commit_local(invert_patches(&undo));
        assert_eq!(projection(&a), bold);

        a.update_range_style(&area(7, 7, 1, 1), "font.i", "true")
            .unwrap();
        let commits = a.flush();
        assert!(matches!(
            style_targets(commits.last().unwrap()).collect::<Vec<_>>()[..],
            [CellTarget::Cell(_)]
        ));
    }

    #[test]
    fn range_style_block_skips_concurrent_insert() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 10, 1, "x".to_string()).unwrap();
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        a.update_range_style(&area(1, 1, 1, 10), "font.b", "true")
            .unwrap();
        b.insert_rows(0, 6, 1).unwrap();
        exchange(&mut a, &mut b);
        for row in 1..=11 {
            let bold = a.get_style_for_cell(0, row, 1).unwrap().font.b;
            assert_eq!(bold, row != 6, "row {row}");
        }
    }

    /// `(is_block, cells)` of every target, sorted.
    fn shapes<'a>(targets: impl Iterator<Item = &'a CellTarget>) -> Vec<(bool, usize)> {
        let mut shapes: Vec<(bool, usize)> = targets
            .map(|t| (matches!(t, CellTarget::Block(..)), t.len()))
            .collect();
        shapes.sort();
        shapes
    }

    fn style_shapes(commit: &Commit) -> Vec<(bool, usize)> {
        shapes(style_targets(commit))
    }

    fn value_targets(patches: &[Patch]) -> impl Iterator<Item = &CellTarget> {
        (patches.iter()).filter_map(|p| match p {
            Patch::SetCellValue { at, .. } => Some(at),
            _ => None,
        })
    }

    fn value_shapes(commit: &Commit) -> Vec<(bool, usize)> {
        shapes(value_targets(&commit.patches))
    }

    /// Where every cell the value patches name sits on sheet 0, sorted.
    fn value_cells(a: &CollabModel<'_>, commit: &Commit) -> Vec<(i32, i32)> {
        let sheet = &a.workbook.worksheets[0];
        let mut cells: Vec<(i32, i32)> = value_targets(&commit.patches)
            .flat_map(|t| t.cells())
            .map(|at| sheet.ordinal(&at).unwrap())
            .collect();
        cells.sort();
        cells
    }

    /// Undoes `commit` on `a`, checks it lands on `before`, and redoes it.
    fn undo_redo(a: &mut CollabModel<'_>, commit: &Commit, before: &str) {
        let after = projection(a);
        let undo = invert_patches(&commit.patches);
        a.commit_local(undo.clone());
        assert_eq!(projection(a), before);
        a.commit_local(invert_patches(&undo));
        assert_eq!(projection(a), after);
    }

    /// Sheet 0 with `area` bold and A1 italic instead, so A1's `prev` is a group of its own.
    fn styled_sheet(area: &Area) -> CollabModel<'static> {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.update_range_style(area, "font.b", "true").unwrap();
        a.set_cell_style(0, 1, 1, &italic()).unwrap();
        a
    }

    #[test]
    fn clear_formatting_emits_blocks() {
        let mut a = styled_sheet(&area(1, 1, 5, 100));
        let setup = a.flush();
        let before = projection(&a);
        a.range_clear_formatting(&area(1, 1, 5, 100)).unwrap();
        let commits = a.flush();
        assert_eq!(
            style_shapes(&commits[0]),
            [(false, 1), (true, 99), (true, 400)]
        );
        for (row, column) in [(1, 1), (2, 1), (100, 5)] {
            assert_eq!(a.get_style_for_cell(0, row, column), Ok(Style::default()));
        }
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);
        undo_redo(&mut a, &commits[0], &before);

        a.set_cell_style(0, 7, 7, &bold()).unwrap();
        a.flush();
        a.range_clear_formatting(&area(7, 7, 1, 1)).unwrap();
        let commits = a.flush();
        assert_eq!(style_shapes(&commits[0]), [(false, 1)]);
    }

    #[test]
    fn clear_formatting_names_only_existing_cells() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for (row, column) in [(1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (2, 3)] {
            a.set_cell_style(0, row, column, &bold()).unwrap();
        }
        a.flush();
        let before = projection(&a);
        a.range_clear_formatting(&area(1, 1, 3, 3)).unwrap();
        let commits = a.flush();
        // C1 and C3 hold nothing, so column C is a block of its own and they stay absent.
        assert_eq!(style_shapes(&commits[0]), [(false, 1), (true, 6)]);
        assert!(a.workbook.worksheets[0].cell(1, 3).is_none());
        assert!(a.workbook.worksheets[0].cell(3, 3).is_none());
        undo_redo(&mut a, &commits[0], &before);
    }

    #[test]
    fn range_clear_emits_blocks() {
        let mut a = styled_sheet(&area(1, 1, 5, 20));
        for row in 1..=20 {
            a.set_user_input(0, row, 1, row.to_string()).unwrap();
            a.set_user_input(0, row, 2, format!("=A{row}*2")).unwrap();
            for column in 3..=5 {
                a.set_user_input(0, row, column, "x".to_string()).unwrap();
            }
        }
        let link = Link::External {
            target: "https://ironcalc.com".to_string(),
            tooltip: None,
        };
        a.set_cell_link(0, 3, 3, link.clone()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        let before = projection(&a);

        for all in [false, true] {
            if all {
                a.range_clear_all(&area(1, 1, 5, 20)).unwrap();
            } else {
                a.range_clear_contents(&area(1, 1, 5, 20)).unwrap();
            }
            let commits = a.flush();
            let patches = &commits[0].patches;
            assert_eq!(
                style_shapes(&commits[0]),
                [(false, 1), (true, 19), (true, 80)]
            );
            assert_eq!(value_shapes(&commits[0]), [(true, 100)]);
            // Every tombstone ahead of the styles, as a tombstone takes its cell's style along.
            let first_style = patches
                .iter()
                .position(|p| matches!(p, Patch::SetCellStyle { .. }));
            assert_eq!(first_style, Some(1));
            // Restores group by what the cells held: the "x" cells share one.
            let undo = invert_patches(patches);
            let restores = shapes(value_targets(&undo));
            assert_eq!(restores.iter().map(|(_, cells)| cells).sum::<usize>(), 100);
            assert!(restores.contains(&(true, 60)), "{restores:?}");
            assert!(matches!(patches.last(), Some(Patch::SetCellLink { .. })));
            assert_eq!(a.get_formatted_cell_value(0, 5, 3), Ok(String::new()));
            assert_eq!(a.get_cell_link(0, 3, 3), Ok(None));
            assert_eq!(a.get_style_for_cell(0, 5, 3).unwrap().font.b, !all);
            assert_eq!(a.get_style_for_cell(0, 1, 1).unwrap().font.i, !all);
            deliver(&mut b, 1, &commits);
            assert_eq!(b.workbook, a.workbook);
            undo_redo(&mut a, &commits[0], &before);
            a.commit_local(invert_patches(&commits[0].patches));
            assert_eq!(projection(&a), before);
            assert_eq!(a.get_cell_link(0, 3, 3), Ok(Some(link.clone())));
            deliver(&mut b, 1, &a.flush());
            assert_eq!(b.workbook, a.workbook);
        }

        a.cell_clear_all(0, 2, 2).unwrap();
        let commits = a.flush();
        assert_eq!(style_shapes(&commits[0]), [(false, 1)]);
        assert_eq!(value_shapes(&commits[0]), [(false, 1)]);
    }

    #[test]
    fn range_clear_names_only_existing_cells() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for (row, column) in [(1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (2, 3)] {
            a.set_user_input(0, row, column, "x".to_string()).unwrap();
        }
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        let before = projection(&a);
        a.range_clear_all(&area(1, 1, 3, 4)).unwrap();
        let commits = a.flush();
        // C1 and C3 hold nothing: column C is a block of its own, and they are not named.
        assert_eq!(value_shapes(&commits[0]), [(false, 1), (true, 6)]);
        let held = [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)];
        assert_eq!(value_cells(&a, &commits[0]), held);
        assert_eq!(style_shapes(&commits[0]), [(false, 1), (true, 6)]);
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), 3);
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);
        undo_redo(&mut a, &commits[0], &before);
        deliver(&mut b, 1, &a.flush());
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn array_formula_clears_covered_cells_as_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for (row, column) in [(2, 1), (3, 1), (4, 1), (1, 2), (2, 2), (3, 2), (4, 2)] {
            a.set_user_input(0, row, column, "'1".to_string()).unwrap();
        }
        a.flush();
        assert!(a.get_style_for_cell(0, 3, 1).unwrap().quote_prefix);
        let before = projection(&a);
        a.set_user_array_formula(0, 1, 1, 2, 4, "=1").unwrap();
        let commits = a.flush();
        let mut blocks: Vec<usize> = style_targets(&commits[0])
            .filter(|t| matches!(t, CellTarget::Block(..)))
            .map(|t| t.len())
            .collect();
        blocks.sort();
        assert_eq!(blocks, [3, 4]);
        // The anchor's formula, then the covered cells' tombstones.
        assert_eq!(
            value_shapes(&commits[0]),
            [(false, 1), (true, 3), (true, 4)]
        );
        for (row, column) in [(3, 1), (1, 2)] {
            assert!(!a.get_style_for_cell(0, row, column).unwrap().quote_prefix);
        }
        undo_redo(&mut a, &commits[0], &before);
    }

    #[test]
    fn named_style_range_emits_blocks() {
        let mut a = styled_sheet(&area(1, 1, 5, 20));
        a.create_named_style("strong", &struck(), StyleIncludes::default())
            .unwrap();
        a.flush();
        let before = projection(&a);
        a.set_range_style_by_name(&area(1, 1, 5, 20), "strong")
            .unwrap();
        let commits = a.flush();
        assert_eq!(commits.len(), 1);
        assert_eq!(
            style_shapes(&commits[0]),
            [(false, 1), (true, 19), (true, 80)]
        );
        for (row, column) in [(1, 1), (20, 5)] {
            assert_eq!(a.get_style_for_cell(0, row, column), Ok(struck()));
        }
        undo_redo(&mut a, &commits[0], &before);
        // Cells parented to it follow an update.
        let mut bolder = struck();
        bolder.font.b = true;
        a.update_named_style("strong", "strong", &bolder, StyleIncludes::default())
            .unwrap();
        assert_eq!(a.get_style_for_cell(0, 20, 5), Ok(bolder));

        a.flush();
        a.set_cell_style_by_name(0, 30, 1, "strong").unwrap();
        assert_eq!(style_shapes(&a.flush()[0]), [(false, 1)]);
    }

    #[test]
    fn undo_delete_restores_styles_as_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.update_range_style(&area(2, 1, 4, 5), "font.b", "true")
            .unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        let before = projection(&a);

        for delete_rows in [true, false] {
            if delete_rows {
                a.delete_rows(0, 2, 5).unwrap();
            } else {
                a.delete_columns(0, 2, 1).unwrap();
            }
            let delete = a.flush();
            let undo = invert_patches(&delete[0].patches);
            let targets: Vec<&CellTarget> = (undo.iter())
                .filter_map(|p| match p {
                    Patch::SetCellStyle { at, .. } => Some(at),
                    _ => None,
                })
                .collect();
            let cells: usize = targets.iter().map(|t| t.len()).sum();
            assert_eq!(cells, if delete_rows { 20 } else { 5 });
            assert!(targets.iter().all(|t| matches!(t, CellTarget::Block(..))));
            assert!(targets.len() < 3, "{} patches", targets.len());
            a.commit_local(undo);
            assert_eq!(projection(&a), before);
            deliver(&mut b, 1, &delete);
            deliver(&mut b, 1, &a.flush());
            assert_eq!(b.workbook, a.workbook);
        }
    }

    fn row_shapes(patches: &[Patch]) -> Vec<usize> {
        let mut shapes: Vec<usize> = (patches.iter())
            .filter_map(|p| match p {
                Patch::SetRowProperty { rows, .. } => Some(rows.0.len()),
                _ => None,
            })
            .collect();
        shapes.sort();
        shapes
    }

    #[test]
    fn row_heights_emit_row_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_rows_height(0, 3, 4, 40.0).unwrap();
        let setup = a.flush();
        let before = projection(&a);

        a.set_rows_height(0, 1, 1000, 30.0).unwrap();
        let commits = a.flush();
        // Rows 3 and 4 held another height, so their `prev` makes a group of their own.
        assert_eq!(row_shapes(&commits[0].patches), [2, 998]);
        for row in [1, 3, 1000] {
            assert_eq!(a.get_row_height(0, row), Ok(30.0));
        }
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);
        undo_redo(&mut a, &commits[0], &before);

        a.flush();
        a.set_rows_height(0, 7, 7, 50.0).unwrap();
        assert_eq!(row_shapes(&a.flush()[0].patches), [1]);
    }

    #[test]
    fn whole_row_styles_emit_row_blocks() {
        let rows = area(1, 1, LAST_COLUMN, 10);
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_row_style(0, 2, &italic()).unwrap();
        a.set_user_input(0, 3, 1, "x".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        let before = projection(&a);

        a.update_range_style(&rows, "font.b", "true").unwrap();
        let commits = a.flush();
        // Row 2 is italic, but the write only lists bold: one group, two own styles.
        let patches = &commits[0].patches;
        assert_eq!(row_shapes(patches), [10]);
        let is_row = |p: &Patch| matches!(p, Patch::SetRowProperty { .. });
        let is_cell = |p: &Patch| matches!(p, Patch::SetCellStyle { .. });
        assert!(patches.iter().rposition(is_row) < patches.iter().position(is_cell));
        assert!(a.get_style_for_cell(0, 2, 3).unwrap().font.i);
        assert!(a.get_style_for_cell(0, 5, 3).unwrap().font.b);
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);
        undo_redo(&mut a, &commits[0], &before);
        deliver(&mut b, 1, &a.flush());

        let before = projection(&a);
        a.range_clear_formatting(&rows).unwrap();
        let commits = a.flush();
        // Row 2 held bold italic, the rest bold.
        assert_eq!(row_shapes(&commits[0].patches), [1, 9]);
        assert_eq!(a.get_style_for_cell(0, 2, 3), Ok(Style::default()));
        deliver(&mut b, 1, &commits);
        assert_eq!(b.workbook, a.workbook);
        undo_redo(&mut a, &commits[0], &before);
    }

    #[test]
    fn undo_delete_restores_row_props_as_blocks() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_rows_height(0, 1, 20, 30.0).unwrap();
        a.set_rows_height(0, 5, 6, 40.0).unwrap();
        a.set_user_input(0, 21, 1, "x".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        let before = projection(&a);

        a.delete_rows(0, 1, 20).unwrap();
        let delete = a.flush();
        let undo = invert_patches(&delete[0].patches);
        assert!(matches!(undo[0], Patch::InsertRows { .. }));
        assert_eq!(row_shapes(&undo[1..3]), [2, 18]);
        assert_eq!(row_shapes(&undo), [2, 18]);
        a.commit_local(undo);
        assert_eq!(projection(&a), before);
        deliver(&mut b, 1, &delete);
        deliver(&mut b, 1, &a.flush());
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn row_block_skips_concurrently_deleted_row() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 5, 1, "x".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        // The delete is the newer write: the height it races with is lost on row 3 only.
        a.set_rows_height(0, 1, 5, 30.0).unwrap();
        b.delete_rows(0, 3, 1).unwrap();
        let (heights, delete) = (a.flush(), b.flush());
        assert_eq!(row_shapes(&heights[0].patches), [5]);
        deliver(&mut a, 2, &delete);
        deliver(&mut b, 1, &heights);
        for m in [&a, &b] {
            let sheet = &m.workbook.worksheets[0];
            assert_eq!(sheet.index.rows.len(), 4);
            assert!(sheet.index.hidden_rows.is_empty());
            for row in 1..=4 {
                assert_eq!(m.get_row_height(0, row), Ok(30.0), "row {row}");
            }
            assert_eq!(m.get_formatted_cell_value(0, 4, 1), Ok("x".to_string()));
        }
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn row_delete_drops_default_styled_cell() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 3, 1, "x".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        a.delete_rows(0, 3, 1).unwrap();
        b.update_range_style(&area(3, 1, 1, 1), "num_fmt", "0.00%")
            .unwrap();
        b.update_range_style(&area(3, 1, 1, 1), "num_fmt", "general")
            .unwrap();
        a.set_column_style(0, 1, &italic()).unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut a, 2, &from_b);
        deliver(&mut b, 1, &from_a);
        let (wa, wb) = (&a.workbook.worksheets[0], &b.workbook.worksheets[0]);
        assert_eq!(wb.sheet_data, wa.sheet_data);
        assert!(b.get_style_for_cell(0, 3, 1).unwrap().font.i);
    }

    #[test]
    fn style_block_matches_cell_patches_over_deleted_row() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 5, 2, "x".to_string()).unwrap();
        a.delete_rows(0, 3, 1).unwrap();
        let setup = a.flush();
        let sheet = a.workbook.worksheets[0].sheet_id;
        let rows: SmallVec<[FractionalKey; 1]> = (1..=5).map(virtual_key).collect();
        let cols: SmallVec<[FractionalKey; 1]> = (1..=2).map(virtual_key).collect();
        let props = vec![Property::FontBold(true)];
        let patch = |at| Patch::SetCellStyle {
            sheet,
            at,
            props: props.clone(),
            ts: None,
            prev: Vec::new(),
        };
        let block = vec![patch(CellTarget::Block(
            KeyList(rows.clone()),
            KeyList(cols.clone()),
        ))];
        let cells: Vec<Patch> = (rows.iter())
            .flat_map(|r| cols.iter().map(|c| (r.clone(), c.clone())))
            .map(|at| patch(CellTarget::Cell(at)))
            .collect();
        let hlc = Hlc::now();
        let mut replicas = Vec::new();
        for patches in [block, cells] {
            let mut model = CollabModel::new(2);
            deliver(&mut model, 1, &setup);
            model.apply_batch(&[Commit::new(3, hlc, patches)]).unwrap();
            replicas.push(model);
        }
        assert_eq!(replicas[0].workbook, replicas[1].workbook);
        // The newer write brought row 3 back, and with it B5 to row 5.
        assert!(replicas[0].get_style_for_cell(0, 3, 1).unwrap().font.b);
        let value = replicas[0].get_formatted_cell_value(0, 5, 2);
        assert_eq!(value, Ok("x".to_string()));
    }

    #[test]
    fn style_deletion_and_copy() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        let plain = a.get_style_for_cell(0, 1, 5).unwrap();

        a.set_row_style(0, 2, &bold()).unwrap();
        a.set_column_style(0, 3, &italic()).unwrap();
        a.set_cell_style(0, 2, 1, &struck()).unwrap(); // own style inside the bold row
        a.set_cell_style(0, 7, 3, &struck()).unwrap(); // own style inside the italic column
        let mut wire = a.flush();

        // What each cell inherits before anything is deleted.
        assert_eq!(a.get_style_for_cell(0, 2, 5), Ok(bold()));
        assert_eq!(a.get_style_for_cell(0, 6, 3), Ok(italic()));
        assert_eq!(a.get_style_for_cell(0, 2, 1), Ok(struck()));

        // A copy reads the source's effective style: its own here, its row's below.
        a.copy_cell_style((0, 7, 3), (0, 9, 9)).unwrap();
        a.copy_cell_style((0, 2, 5), (0, 10, 9)).unwrap();
        assert_eq!(a.get_cell_style_or_none(0, 9, 9), Ok(Some(struck())));
        assert_eq!(a.get_cell_style_or_none(0, 10, 9), Ok(Some(bold())));
        wire.extend(a.flush());

        // The row's style goes; the cell that had its own, and the copy taken off the row, do not.
        a.delete_row_style(0, 2).unwrap();
        assert_eq!(a.get_style_for_cell(0, 2, 5), Ok(plain.clone()));
        assert_eq!(a.get_style_for_cell(0, 2, 1), Ok(struck()));
        assert_eq!(a.get_cell_style_or_none(0, 10, 9), Ok(Some(bold())));
        let deleted_row = a.flush();
        assert_eq!(deleted_row.len(), 1); // one user action, one commit

        // Same for the column.
        a.delete_column_style(0, 3).unwrap();
        assert_eq!(a.get_style_for_cell(0, 6, 3), Ok(plain.clone()));
        assert_eq!(a.get_style_for_cell(0, 7, 3), Ok(struck()));
        let deleted_col = a.flush();
        assert_eq!(deleted_col.len(), 1);

        // Nothing to reset is not an edit — the style just cleared, one never set on a row and a
        // column the sheet does hold, and one on a row and a column it has no key for at all.
        a.delete_row_style(0, 2).unwrap();
        a.delete_column_style(0, 3).unwrap();
        a.delete_row_style(0, 7).unwrap();
        a.delete_column_style(0, 1).unwrap();
        a.delete_row_style(0, 400).unwrap();
        a.delete_column_style(0, 40).unwrap();
        assert!(a.flush().is_empty());

        assert_eq!(a.delete_column_style(0, 0), Ok(()));
        assert!(a.flush().is_empty());

        // Upstream's validation, error strings included; a rejected call emits nothing.
        let bad_sheet = Err("Invalid sheet index".to_string());
        assert_eq!(a.delete_row_style(9, 1), bad_sheet);
        assert_eq!(a.delete_column_style(9, 1), bad_sheet);
        assert_eq!(a.copy_cell_style((9, 1, 1), (0, 1, 1)), bad_sheet);
        assert_eq!(a.copy_cell_style((0, 1, 1), (9, 1, 1)), bad_sheet);
        assert_eq!(
            a.copy_cell_style((0, 1, 1), (0, 0, 1)),
            Err("Incorrect row or column".to_string())
        );
        assert!(a.flush().is_empty());

        // The deletion's prev is all undo needs: no inversion of its own.
        let undo: Vec<Patch> = invert_patches(&deleted_row[0].patches);
        a.commit_local(undo);
        assert_eq!(a.get_style_for_cell(0, 2, 5), Ok(bold()));
        assert_eq!(a.get_style_for_cell(0, 6, 3), Ok(plain));

        wire.extend(deleted_row);
        wire.extend(deleted_col);
        wire.extend(a.flush());
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &wire);
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn named_styles() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        let mut wire = a.flush();

        // create, apply, read back
        a.create_named_style("bold", &bold(), StyleIncludes::default())
            .unwrap();
        assert_eq!(a.get_named_style("bold"), Ok(bold()));
        assert_eq!(a.get_named_style_list(), ["normal", "bold"]);
        assert_eq!(
            a.create_named_style("bold", &italic(), StyleIncludes::default()),
            Err("A style with that name already exists".to_string())
        );
        a.set_cell_style_by_name(0, 1, 1, "bold").unwrap();
        a.set_row_style(0, 2, &bold()).unwrap();
        a.set_column_style(0, 3, &bold()).unwrap();
        // Never named, styled the same way by hand and not follow the style
        a.set_cell_style(0, 5, 5, &bold()).unwrap();
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bold()));

        // modify named style
        let mut bolder = bold();
        bolder.font.i = true;
        a.update_named_style("bold", "bold", &bolder, StyleIncludes::default())
            .unwrap();
        assert_eq!(a.get_named_style("bold"), Ok(bolder.clone()));
        // Only the cell parented to the style follows.
        // The row and the column were styled by value.
        // Hand-styled cell just looks the same.
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bolder.clone()));
        for (row, column) in [(2, 5), (6, 3), (5, 5)] {
            assert_eq!(
                a.get_style_for_cell(0, row, column),
                Ok(bold()),
                "cell ({row}, {column})"
            );
        }

        // rename to 'strong': now 'bold' should be free to be reused
        a.update_named_style("bold", "strong", &bolder, StyleIncludes::default())
            .unwrap();
        assert_eq!(a.get_named_style_list(), ["normal", "strong"]);
        a.create_named_style("bold", &italic(), StyleIncludes::default())
            .unwrap();
        assert_eq!(a.get_named_style("bold"), Ok(italic()));
        assert_eq!(a.get_named_style("strong"), Ok(bolder.clone()));
        // Two registers, not one: the second "bold" salted its way past the live id.
        assert_eq!(a.workbook.meta.named_styles.len(), 2);

        // delete named style 'strong'
        wire.extend(a.flush());
        let strong = a.style_id_by_name("strong").unwrap();
        a.delete_named_style("strong").unwrap();
        // style is no longer reachable by name; the cell keeps its look, and its reference.
        assert!(a.get_named_style("strong").is_err());
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bolder.clone()));
        let deleted = a.flush();
        a.commit_local(invert_patches(&deleted[0].patches));
        assert_eq!(a.get_named_style("strong"), Ok(bolder.clone()));
        assert_eq!(a.style_id_by_name("strong"), Ok(strong));
        wire.extend(deleted);
        wire.extend(a.flush());

        assert!(
            a.delete_named_style("normal").is_err(),
            "can't delete built-in style"
        );
        assert!(
            a.update_named_style("normal", "plain", &bold(), StyleIncludes::default())
                .is_err(),
            "can't modify built-in styles"
        );
        assert!(a.delete_named_style("nope").is_err(), "style missing");
        assert!(
            a.update_named_style("nope", "x", &bold(), StyleIncludes::default())
                .is_err(),
            "style missing"
        );
        assert!(
            a.update_named_style("bold", "strong", &italic(), StyleIncludes::default())
                .is_err(),
            "rename to existing"
        );
        assert!(a.flush().is_empty());

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &wire);
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);

        // two peers creating the same style give it the same id
        a.create_named_style("shared", &bold(), StyleIncludes::default())
            .unwrap();
        b.create_named_style("shared", &italic(), StyleIncludes::default())
            .unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut a, 2, &from_b);
        deliver(&mut b, 1, &from_a);
        for peer in [&a, &b] {
            // The later definition stands, and there is only ever one name to hold it.
            assert_eq!(peer.get_named_style("shared"), Ok(italic()));
            assert_eq!(
                peer.get_named_style_list()
                    .iter()
                    .filter(|n| n.starts_with("shared"))
                    .count(),
                1
            );
        }
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);

        // two peers rename the same style and update separate properties
        a.update_named_style("shared", "renamed", &italic(), StyleIncludes::default())
            .unwrap();
        b.update_named_style("shared", "shared", &bold(), StyleIncludes::default())
            .unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut a, 2, &from_b);
        deliver(&mut b, 1, &from_a);
        for peer in [&a, &b] {
            // rename last-write-wins conflict resolution
            assert_eq!(peer.get_named_style("renamed"), Ok(bold()));
        }
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);

        // two peers rename different styles to the same name
        a.update_named_style("renamed", "same", &bold(), StyleIncludes::default())
            .unwrap();
        b.update_named_style("bold", "same", &italic(), StyleIncludes::default())
            .unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut a, 2, &from_b);
        deliver(&mut b, 1, &from_a);
        for peer in [&a, &b] {
            // same rename conflict resolution -> add " (1)" to differentiate
            assert_eq!(peer.get_named_style("same"), Ok(bold()));
            assert_eq!(peer.get_named_style("same (1)"), Ok(italic()));
        }
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// Partial includes: the style stamps its number format and leaves the cell's bold alone, and
    /// an update travels as the style's own patches, every parented cell following on apply.
    #[test]
    fn partial_includes_merge_across_peers() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "0.5".to_string()).unwrap(); // A1=0.5
        a.set_cell_style(0, 1, 1, &bold()).unwrap(); // A1={bold}
        let percent = Style {
            num_fmt: "0%".to_string(),
            ..Default::default()
        };
        let number_format = StyleIncludes {
            number_format: true, // only number format with 0% string
            font: false,
            fill: false,
            border: false,
            alignment: false,
            protection: false,
        };
        a.create_named_style("pct", &percent, number_format)
            .unwrap();
        a.set_cell_style_by_name(0, 1, 1, "pct").unwrap(); // A1={pct}
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        for peer in [&a, &b] {
            let a1 = peer.get_style_for_cell(0, 1, 1).unwrap();
            assert!(a1.font.b); // {bold} set previously
            assert_eq!(a1.num_fmt, "0%"); // 0% received from {pct}
            assert_eq!(peer.get_named_style_includes("pct"), Ok(number_format));
        }

        // The font is not included: the italic must not reach the cell.
        let mut update = percent.clone();
        update.num_fmt = "0.00%".to_string();
        update.font.i = true;
        a.update_named_style("pct", "pct", &update, number_format)
            .unwrap();
        let commits = a.flush();
        assert_eq!(commits.len(), 1);
        assert!(commits[0]
            .patches
            .iter()
            .all(|p| matches!(p, Patch::SetNamedStyle { .. })));
        deliver(&mut b, 1, &commits);
        for peer in [&a, &b] {
            let a1 = peer.get_style_for_cell(0, 1, 1).unwrap();
            assert!(a1.font.b);
            assert!(!a1.font.i);
            assert_eq!(a1.num_fmt, "0.00%");
        }

        // Clearing the contents keeps the cell under the style; clearing the formatting drops it.
        a.cell_clear_contents(0, 1, 1).unwrap();
        a.set_user_input(0, 2, 1, "0.5".to_string()).unwrap();
        a.set_cell_style_by_name(0, 2, 1, "pct").unwrap();
        a.range_clear_formatting(&area(2, 1, 1, 1)).unwrap();
        update.num_fmt = "0.000%".to_string();
        a.update_named_style("pct", "pct", &update, number_format)
            .unwrap();
        deliver(&mut b, 1, &a.flush());
        for peer in [&a, &b] {
            let a1 = peer.get_style_for_cell(0, 1, 1).unwrap();
            assert!(a1.font.b);
            assert_eq!(a1.num_fmt, "0.000%");
            assert_eq!(peer.get_style_for_cell(0, 2, 1), Ok(Style::default()));
        }
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// A write to a parented cell keeps the link and owns the category it lands in — the whole
    /// category, not just the attribute: a font color override stops the style's later font
    /// changes, a fill override only the style's fill.
    #[test]
    fn override_keeps_link() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.create_named_style("bold", &bold(), StyleIncludes::default())
            .unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        // B's writes are concurrent with A's application, and stamped after it.
        a.set_cell_style_by_name(0, 1, 1, "bold").unwrap();
        a.set_cell_style_by_name(0, 2, 1, "bold").unwrap();
        b.update_range_style(&area(1, 1, 1, 1), "font.color", "#FF0000")
            .unwrap();
        b.update_range_style(&area(2, 1, 1, 1), "fill.color", "#FFFF00")
            .unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut a, 2, &from_b);
        deliver(&mut b, 1, &from_a);
        let red = Color::from_param("#FF0000").unwrap();
        let yellow = Color::from_param("#FFFF00").unwrap();
        for peer in [&a, &b] {
            let a1 = peer.get_style_for_cell(0, 1, 1).unwrap();
            assert!(a1.font.b);
            assert_eq!(a1.font.color, red);
            let a2 = peer.get_style_for_cell(0, 2, 1).unwrap();
            assert!(a2.font.b);
            assert_eq!(a2.fill.color, yellow);
        }

        let mut bolder = bold();
        bolder.font.i = true;
        a.update_named_style("bold", "bold", &bolder, StyleIncludes::default())
            .unwrap();
        deliver(&mut b, 1, &a.flush());
        for peer in [&a, &b] {
            // A1 owns its font: the italic stays out, the red stays in.
            let a1 = peer.get_style_for_cell(0, 1, 1).unwrap();
            assert!(a1.font.b);
            assert!(!a1.font.i);
            assert_eq!(a1.font.color, red);
            // A2 owns only its fill: the font follows the style.
            let a2 = peer.get_style_for_cell(0, 2, 1).unwrap();
            assert!(a2.font.b);
            assert!(a2.font.i);
            assert_eq!(a2.fill.color, yellow);
        }
        // No whole-workbook comparison: the peers saw the concurrent writes in different orders,
        // so their style tables interned the same looks at different indices.
    }

    #[test]
    fn same_look_styles_are_independent_across_peers() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        // create two named styles that looks the same
        // but we still consider them a separate entities
        a.create_named_style("one", &bold(), StyleIncludes::default())
            .unwrap();
        a.create_named_style("two", &bold(), StyleIncludes::default())
            .unwrap();
        a.set_cell_style_by_name(0, 1, 1, "one").unwrap();
        a.set_cell_style_by_name(0, 2, 1, "two").unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        let mut bolder = bold();
        bolder.font.i = true;
        // update in `one` shouldn't affect `two`
        b.update_named_style("one", "one", &bolder, StyleIncludes::default())
            .unwrap();
        deliver(&mut a, 2, &b.flush());
        for peer in [&a, &b] {
            assert_eq!(peer.get_style_for_cell(0, 1, 1), Ok(bolder.clone()));
            assert_eq!(peer.get_style_for_cell(0, 2, 1), Ok(bold())); // `two` unaffected
            assert_eq!(peer.get_named_style("two"), Ok(bold()));
        }
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// Deleting a style keeps its cells' look and their reference, so undoing the delete puts the
    /// cells back under the style's updates.
    #[test]
    fn delete_and_undo_reparents() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.create_named_style("bold", &bold(), StyleIncludes::default())
            .unwrap();
        a.set_cell_style_by_name(0, 1, 1, "bold").unwrap(); // A1={bold}
        let mut wire = a.flush();

        a.delete_named_style("bold").unwrap();
        assert!(a.get_named_style("bold").is_err());
        // {bold} is deleted but its style formatting remains on A1
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bold()));
        let deleted = a.flush();
        // revert deletion
        a.commit_local(invert_patches(&deleted[0].patches));
        assert_eq!(a.get_named_style("bold"), Ok(bold()));
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bold()));

        // make sure that after undo, named style is still linked to A1
        let mut bolder = bold();
        bolder.font.i = true;
        a.update_named_style("bold", "bold", &bolder, StyleIncludes::default())
            .unwrap();
        // A1 applies named style updates
        assert_eq!(a.get_style_for_cell(0, 1, 1), Ok(bolder));
        wire.extend(deleted);
        wire.extend(a.flush());
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &wire);
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    /// A snapshot and a sheet copy both keep each cell's reference and what it owns, so a later
    /// update of the style reaches the restored and the copied cells alike.
    #[test]
    fn parents_survive_snapshot_and_sheet_copy() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.create_named_style("bold", &bold(), StyleIncludes::default())
            .unwrap();
        a.set_cell_style_by_name(0, 1, 1, "bold").unwrap(); // A1={bold}
                                                            // A2 owns its font.
        a.set_cell_style_by_name(0, 2, 1, "bold").unwrap(); // A2={bold}
        a.update_range_style(&area(2, 1, 1, 1), "font.color", "#FF0000")
            .unwrap(); // A2:A2={font.color=red}
        a.flush();

        let mut r = CollabModel::decode(&a.encode(), 3).unwrap();
        assert_eq!(r.workbook.worksheets[0].index.parents.len(), 2);
        a.duplicate_sheet(0).unwrap();
        assert_eq!(
            a.workbook.worksheets[1].index.parents,
            a.workbook.worksheets[0].index.parents
        );

        let mut update = bold();
        update.font.i = true;
        update.fill.color = Color::from_param("#FFFF00").unwrap();
        a.update_named_style("bold", "bold", &update, StyleIncludes::default())
            .unwrap(); // {bold} is now also italic and yellow
        deliver(&mut r, 1, &a.flush());
        let red = Color::from_param("#FF0000").unwrap();
        for peer in [&a, &r] {
            for sheet in [0, 1] {
                // A1 inherited all {bold} changes
                assert_eq!(peer.get_style_for_cell(sheet, 1, 1), Ok(update.clone()));
                let a2 = peer.get_style_for_cell(sheet, 2, 1).unwrap();
                assert_eq!(a2.fill.color, update.fill.color, "sheet {sheet}");
                assert!(!a2.font.i, "sheet {sheet}");
                // A2 inherited {bold} changes except {font.color} which was its own
                assert_eq!(a2.font.color, red, "sheet {sheet}");
            }
        }
    }

    /// Ships each replica's pending commits to the other, then checks they converged.
    fn exchange(a: &mut CollabModel<'_>, b: &mut CollabModel<'_>) {
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(a, 2, &from_b);
        deliver(b, 1, &from_a);
        a.evaluate();
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn defined_name_identity() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Other").unwrap();
        a.set_user_input(0, 3, 1, "7".to_string()).unwrap(); // A3=7
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);
        let (sheet1_id, other_id) = (
            a.workbook.worksheets[0].sheet_id,
            a.workbook.worksheets[1].sheet_id,
        );

        // same name on both peers => same entity (case-insensitive)
        a.new_defined_name("total", None, "Sheet1!$A$1").unwrap();
        b.new_defined_name("Total", None, "Sheet1!$A$2").unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.workbook.meta.defined_names.len(), 1);
        // Both of the later commit's registers won, its spelling of the name included.
        assert_eq!(
            defined(&a),
            [("Total".to_string(), None, "Sheet1!$A$2".to_string())]
        );

        // names are unique per scope
        a.new_defined_name("total", Some(1), "Other!$A$1").unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(
            defined(&a),
            [
                ("Total".to_string(), None, "Sheet1!$A$2".to_string()),
                (
                    "total".to_string(),
                    Some(other_id),
                    "Other!$A$1".to_string()
                ),
            ]
        );

        // A renames, B changes definition -> both succeed (grand=Sheet1!$A$3)
        a.update_defined_name("Total", None, "grand", None, "Sheet1!$A$2")
            .unwrap();
        b.update_defined_name("Total", None, "Total", None, "Sheet1!$A$3")
            .unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.workbook.meta.defined_names.len(), 2);
        assert!(defined(&a).contains(&("grand".to_string(), None, "Sheet1!$A$3".to_string())));

        // 2 peers, 2 different names for the same formula -> 2 different entities
        a.new_defined_name("alpha", None, "Sheet1!$A$1").unwrap();
        a.new_defined_name("beta", None, "Sheet1!$A$2").unwrap();
        exchange(&mut a, &mut b);
        // renamed 2 defined names to the same one should trigger name repair
        a.update_defined_name("alpha", None, "merged", None, "Sheet1!$A$1")
            .unwrap();
        b.update_defined_name("beta", None, "merged", None, "Sheet1!$A$2")
            .unwrap();
        exchange(&mut a, &mut b);
        for peer in [&a, &b] {
            let names = defined(peer);
            // name repair
            assert!(names.contains(&("merged".to_string(), None, "Sheet1!$A$1".to_string())));
            assert!(names.contains(&("merged (1)".to_string(), None, "Sheet1!$A$2".to_string())));
        }

        // 'alpha' was renamed in the past, reusing the name creates new entity
        a.new_defined_name("alpha", None, "Other!$A$1").unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.workbook.meta.defined_names.len(), 5);
        let names = defined(&a);
        assert!(names.contains(&("alpha".to_string(), None, "Other!$A$1".to_string())));
        assert!(names.contains(&("merged".to_string(), None, "Sheet1!$A$1".to_string())));

        a.update_defined_name("alpha", None, "alpha", Some(0), "Other!$A$1")
            .unwrap();
        b.update_defined_name("alpha", None, "alpha", None, "Sheet1!$A$9")
            .unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.workbook.meta.defined_names.len(), 5);
        assert!(defined(&a).contains(&(
            "alpha".to_string(),
            Some(sheet1_id),
            "Sheet1!$A$9".to_string()
        )));

        // delete keeps the entry, so the undo revives id, address and formula
        let before = defined(&a);
        a.delete_defined_name("merged", None).unwrap();
        let gone = a.flush();
        deliver(&mut b, 1, &gone);
        let after_delete = defined(&a);
        assert_eq!(after_delete.len(), before.len() - 1);
        // Repair is derived, not authored: with the winner gone the loser stops being renumbered.
        assert!(after_delete.contains(&("merged".to_string(), None, "Sheet1!$A$2".to_string())));
        assert!(!after_delete.iter().any(|(name, ..)| name == "merged (1)"));
        let undo: Vec<Patch> = gone
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        exchange(&mut a, &mut b);
        assert_eq!(defined(&a), before);
        assert_eq!(a.workbook.meta.defined_names.len(), 5);

        // ---- formulas still name a defined name by display text, so a rename rewrites them.
        //      Pre-`Node<A: Position>` semantics, pinned as such ----
        a.new_defined_name("rate", None, "Sheet1!$A$3").unwrap();
        a.set_user_input(0, 1, 2, "=rate*2".to_string()).unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("14".to_string()));
        a.update_defined_name("rate", None, "fee", None, "Sheet1!$A$3")
            .unwrap();
        exchange(&mut a, &mut b);
        assert_eq!(a.get_cell_formula(0, 1, 2), Ok(Some("=fee*2".to_string())));
        assert_eq!(b.get_formatted_cell_value(0, 1, 2), Ok("14".to_string()));

        // an update that changes neither register produces no changes
        a.update_defined_name("fee", None, "fee", None, "Sheet1!$A$3")
            .unwrap();
        assert!(a.flush().is_empty());

        // upstream's validation, word for word
        assert_eq!(
            a.new_defined_name("1bad", None, "Sheet1!$A$1"),
            Err("Name: Invalid defined name".to_string())
        );
        assert_eq!(
            a.new_defined_name("FEE", None, "Sheet1!$A$1"),
            Err("Name: Defined name already exists".to_string())
        );
        assert_eq!(
            a.new_defined_name("x", Some(9), "Sheet1!$A$1"),
            Err("Scope: Invalid sheet index".to_string())
        );
        assert_eq!(
            a.delete_defined_name("nope", None),
            Err("Defined name not found".to_string())
        );
        assert_eq!(
            a.update_defined_name("nope", None, "y", None, "Sheet1!$A$1"),
            Err("Defined name not found".to_string())
        );
        assert_eq!(
            a.update_defined_name("fee", None, "1bad", None, "Sheet1!$A$1"),
            Err("Name: Invalid defined name".to_string())
        );
        assert_eq!(
            a.update_defined_name("fee", None, "alpha", Some(0), "Sheet1!$A$1"),
            Err("Name: Defined name already exists".to_string())
        );
        assert!(a.flush().is_empty());
    }

    /// Clearing a range: contents go, formatting stays or goes with them, and the coordinates the
    /// range names but the sheet does not hold are left alone — nothing is materialized.
    #[test]
    fn range_clear() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap(); // A1=1
        a.set_user_input(0, 2, 1, "=A1*2".to_string()).unwrap(); // A2=A1*2
        a.set_cell_style(0, 1, 2, &bold()).unwrap(); // B1=(bold)
        a.set_user_input(0, 2, 2, "keep".to_string()).unwrap(); // B2="keep"
        a.set_cell_style(0, 2, 2, &italic()).unwrap(); // B2=(italic)
        a.set_user_input(0, 1, 3, "100".to_string()).unwrap(); // C1=100
        a.flush();

        // A1:B4 — rows 3 and 4 do not exist yet, and A3..B4 were never written.
        a.range_clear_contents(&area(1, 1, 2, 4)).unwrap();
        a.evaluate();

        let commits = a.flush();
        assert_eq!(commits.len(), 1); // one user action, one commit
        let clear = &commits[0];
        // Only the four cells the sheet holds are written, and nothing is materialized for the rest.
        assert_eq!(value_shapes(clear), [(true, 4)]);
        // A1 and A2 write back the same default style, so they share a block.
        assert_eq!(count(clear, |p| matches!(p, Patch::SetCellStyle { .. })), 3);
        assert_eq!(clear.patches.len(), 4);
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), 2);

        // Contents gone, formatting kept.
        for (row, column) in [(1, 1), (2, 1), (2, 2)] {
            assert_eq!(
                a.get_formatted_cell_value(0, row, column),
                Ok(String::new()),
                "value at ({row}, {column})"
            );
        }
        assert_eq!(a.get_cell_formula(0, 2, 1), Ok(None));
        assert_eq!(a.get_cell_style_or_none(0, 1, 2), Ok(Some(bold())));
        assert_eq!(a.get_cell_style_or_none(0, 2, 2), Ok(Some(italic())));
        // Outside the range nothing moved.
        assert_eq!(a.get_formatted_cell_value(0, 1, 3), Ok("100".to_string()));

        // The clear left the two styled cells behind; the two that held no style of their own went
        // with their contents, so only two cells are there to clear again.
        a.range_clear_all(&area(1, 1, 2, 4)).unwrap();
        let commits = a.flush();
        assert_eq!(commits.len(), 1);
        // One tombstone block over B1:B2, one style write per old style.
        assert_eq!(commits[0].patches.len(), 3);
        assert_eq!(a.get_cell_style_or_none(0, 1, 2), Ok(None));
        assert_eq!(a.get_cell_style_or_none(0, 2, 2), Ok(None));
        // Nothing left in the range at all — only C1 survives.
        assert_eq!(a.get_all_cells().len(), 1);
        assert_eq!(a.get_formatted_cell_value(0, 1, 3), Ok("100".to_string()));

        // A range the sheet holds nothing in is not an edit at all: no commit, no rows minted.
        a.range_clear_all(&area(6, 4, 2, 2)).unwrap();
        a.range_clear_contents(&area(1, 1, 2, 4)).unwrap();
        assert!(a.flush().is_empty());
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), 2);
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), 3);

        // Upstream's validation, error string included; a rejected call emits nothing.
        let bad = "Row or column is outside valid range.".to_string();
        assert_eq!(a.range_clear_contents(&area(0, 1, 1, 1)), Err(bad.clone()));
        assert_eq!(a.range_clear_all(&area(1, 0, 1, 1)), Err(bad));
        let off_sheet = Area {
            sheet: 9,
            row: 1,
            column: 1,
            width: 1,
            height: 1,
        };
        assert_eq!(
            a.range_clear_all(&off_sheet),
            Err("Invalid sheet index".to_string())
        );
        assert!(a.flush().is_empty());
    }

    #[test]
    fn range_clear_converges() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.set_user_input(0, 1, 2, "2".to_string()).unwrap();
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Both stamped below the clear and reaching A only after it. A1 is a cell the clear can
        // see; B3 is not — row 3 does not exist when the clear is authored.
        b.set_user_input(0, 1, 1, "11".to_string()).unwrap();
        b.set_user_input(0, 3, 2, "33".to_string()).unwrap();
        a.range_clear_contents(&area(1, 1, 2, 3)).unwrap();
        // Later in program order, so the shared clock stamps it above the clear.
        b.set_user_input(0, 1, 2, "42".to_string()).unwrap();

        let clear = a.flush();
        let from_b = b.flush();
        deliver(&mut b, 1, &clear);
        deliver(&mut a, 2, &from_b);
        a.evaluate();
        b.evaluate();

        for m in [&a, &b] {
            // The older write to a cell the clear saw lost; the newer one to the same cell won.
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok(String::new()));
            assert_eq!(m.get_formatted_cell_value(0, 1, 2), Ok("42".to_string()));
            // The clear never named B3, so nothing there was ever contested.
            assert_eq!(m.get_formatted_cell_value(0, 3, 2), Ok("33".to_string()));
        }
        assert_eq!(b.workbook, a.workbook);
    }

    fn converged(a: &CollabModel<'_>, b: &CollabModel<'_>) {
        let sa = &a.workbook.worksheets[0];
        let sb = &b.workbook.worksheets[0];
        assert_eq!(sb.index, sa.index);
        let cells = |s: &Worksheet<Stable>| -> Vec<_> {
            s.sheet_data.cells().map(|(r, c, _)| (r, c)).collect()
        };
        assert_eq!(cells(sb), cells(sa));
        for row in 1..=6 {
            for col in 1..=6 {
                assert_eq!(
                    b.get_formatted_cell_value(0, row, col),
                    a.get_formatted_cell_value(0, row, col)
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
    fn concurrent_style_attributes() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // peer A: A1={bold}
        a.update_range_style(&area(1, 1, 1, 1), "font.b", "true")
            .unwrap();
        let bolded = a.flush();
        // peer B: A1={italic}
        b.set_cell_style(0, 1, 1, &italic()).unwrap();
        // peer A: B2={fill.color}
        a.update_range_style(&area(2, 2, 1, 1), "fill.color", "#FF0000")
            .unwrap();
        // peer B: B2={num_fmt}
        b.update_range_style(&area(2, 2, 1, 1), "num_fmt", "0.00")
            .unwrap();
        // peer A: C1={font.color} (losing)
        a.update_range_style(&area(1, 3, 1, 1), "font.color", "#00FF00")
            .unwrap();
        // peer B: C1={font.color} (winning)
        b.update_range_style(&area(1, 3, 1, 1), "font.color", "#0000FF")
            .unwrap();
        // Row 5 and column E as wholes. Each side's column write also lands on E5, the cell sitting
        // on its own styled row, so E5 ends up merging all four attributes.
        a.update_range_style(&area(5, 1, LAST_COLUMN, 1), "font.b", "true")
            .unwrap();
        b.update_range_style(&area(5, 1, LAST_COLUMN, 1), "font.i", "true")
            .unwrap();
        a.update_range_style(&area(1, 5, 1, LAST_ROW), "fill.color", "#FF0000")
            .unwrap();
        b.update_range_style(&area(1, 5, 1, LAST_ROW), "num_fmt", "0.00")
            .unwrap();

        let from_a = a.flush();
        let from_b = b.flush();
        deliver(&mut b, 1, &bolded);
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        a.evaluate();
        b.evaluate();

        let red = Color::Rgb("#FF0000".to_string());
        for m in [&a, &b] {
            let a1 = m.get_style_for_cell(0, 1, 1).unwrap(); // A1={bold & italic}
            assert!(a1.font.b && a1.font.i);
            let b2 = m.get_style_for_cell(0, 2, 2).unwrap(); // B2={fill.color & num_fmt}
            assert_eq!(
                (b2.fill.color.clone(), b2.num_fmt.as_str()),
                (red.clone(), "0.00")
            );
            let c1 = m.get_style_for_cell(0, 1, 3).unwrap(); // C1={font.color} (peer B's)
            assert_eq!(c1.font.color, Color::Rgb("#0000FF".to_string()));
            // Inherited: no cell at A5 or E1.
            let a5 = m.get_style_for_cell(0, 5, 1).unwrap();
            assert!(a5.font.b && a5.font.i);
            let e1 = m.get_style_for_cell(0, 1, 5).unwrap();
            assert_eq!(
                (e1.fill.color.clone(), e1.num_fmt.as_str()),
                (red.clone(), "0.00")
            );
            let e5 = m.get_style_for_cell(0, 5, 5).unwrap();
            assert!(e5.font.b && e5.font.i && e5.fill.color == red && e5.num_fmt == "0.00");
        }
        converged(&a, &b);

        // Undoing A's bold on A1 retracts that attribute only.
        let undo: Vec<Patch> = bolded
            .iter()
            .rev()
            .flat_map(|c| invert_patches(&c.patches))
            .collect();
        a.commit_local(undo);
        deliver(&mut b, 1, &a.flush());
        for m in [&a, &b] {
            let a1 = m.get_style_for_cell(0, 1, 1).unwrap();
            assert!(!a1.font.b && a1.font.i);
        }
        converged(&a, &b);

        // A deletes row 5 while B underlines E5. The delete outranks every attribute written before
        // it: the row's own style and E5's four go, the newer underline stays on the dead cell. B
        // trims E5 to the underline; A rebuilds E5 from that write alone. Same cell either way.
        a.delete_rows(0, 5, 1).unwrap();
        let deleted = a.flush();
        b.update_range_style(&area(5, 5, 1, 1), "font.u", "true")
            .unwrap();
        deliver(&mut a, 2, &b.flush());
        deliver(&mut b, 1, &deleted);
        converged(&a, &b);

        // Undoing delete brings the row and its cells back at their original stamps, so the
        // surviving underline is added to, not replaced.
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|c| invert_patches(&c.patches))
            .collect();
        a.commit_local(undo);
        deliver(&mut b, 1, &a.flush());
        a.evaluate();
        b.evaluate();
        for m in [&a, &b] {
            let a5 = m.get_style_for_cell(0, 5, 1).unwrap();
            assert!(a5.font.b && a5.font.i);
            let e5 = m.get_style_for_cell(0, 5, 5).unwrap();
            assert!(
                e5.font.b && e5.font.i && e5.font.u && e5.fill.color == red && e5.num_fmt == "0.00"
            );
        }
        converged(&a, &b);
    }

    #[test]
    fn range_clear_undo_concurrent() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.set_cell_style(0, 1, 1, &bold()).unwrap();
        a.set_user_input(0, 2, 1, "edit-me".to_string()).unwrap();
        a.set_user_input(0, 3, 1, "3".to_string()).unwrap();
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // A clear is nothing but register writes, so its inverse is nothing but register writes.
        a.range_clear_all(&area(1, 1, 1, 3)).unwrap();
        b.set_user_input(0, 2, 1, "999".to_string()).unwrap();

        let cleared = a.flush();
        let undo: Vec<Patch> = cleared
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);

        let undone = a.flush();
        deliver(&mut b, 1, &cleared);
        deliver(&mut b, 1, &undone);
        deliver(&mut a, 2, &b.flush());
        a.evaluate();
        b.evaluate();

        for m in [&a, &b] {
            // The uncontested cells came back, style included.
            assert_eq!(m.get_formatted_cell_value(0, 1, 1), Ok("1".to_string()));
            assert_eq!(m.get_cell_style_or_none(0, 1, 1), Ok(Some(bold())));
            assert_eq!(m.get_formatted_cell_value(0, 3, 1), Ok("3".to_string()));
            // The contested one too: the undo's stamp is above B's edit, so the restore wins.
            //TODO: should contesting undo win over concurrent edit?
            assert_eq!(
                m.get_formatted_cell_value(0, 2, 1),
                Ok("edit-me".to_string())
            );
        }
        assert_eq!(b.workbook, a.workbook);
    }

    /// The tab order a replica shows.
    fn names(model: &CollabModel<'_>) -> Vec<String> {
        model
            .get_worksheets_properties()
            .into_iter()
            .map(|p| p.name)
            .collect()
    }

    /// Sheet lifecycle: named creation, insertion anywhere in the tab order, deletion by name and
    /// the undo of an add — all of it converging on a second replica.
    #[test]
    fn sheet_lifecycle() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Beta").unwrap();
        a.add_sheet("Gamma").unwrap();
        assert_eq!(names(&a), ["Sheet1", "Beta", "Gamma"]);
        // A named add lands at the end, and the ordinal writers can address it there.
        a.set_user_input(2, 1, 1, "gamma".to_string()).unwrap();

        a.insert_sheet("Mid", 1, None).unwrap();
        assert_eq!(names(&a), ["Sheet1", "Mid", "Beta", "Gamma"]);
        a.insert_sheet("First", 0, None).unwrap();
        a.insert_sheet("Last", 5, None).unwrap();
        assert_eq!(
            names(&a),
            ["First", "Sheet1", "Mid", "Beta", "Gamma", "Last"]
        );
        // Two inserts into the same gap still order by the index each named.
        a.insert_sheet("Mid2", 3, None).unwrap();
        assert_eq!(
            names(&a),
            ["First", "Sheet1", "Mid", "Mid2", "Beta", "Gamma", "Last"]
        );

        // Validation, with the ordinal writers' messages verbatim.
        assert_eq!(
            a.add_sheet("bad/name"),
            Err("Invalid name for a sheet: 'bad/name'".to_string())
        );
        assert_eq!(
            a.add_sheet("bETA"),
            Err("A worksheet already exists with that name".to_string())
        );
        assert_eq!(
            a.insert_sheet("Nope", 99, None),
            Err("Sheet index out of range".to_string())
        );
        // An id already spoken for is refused: reusing one would address that sheet, not create one.
        let taken = a.workbook.worksheets[0].sheet_id;
        assert_eq!(
            a.insert_sheet("Nope", 0, Some(taken)),
            Err(format!("Sheet id {taken} is not available"))
        );
        assert_eq!(
            a.insert_sheet("Nope", 0, Some(0)),
            Err("Sheet id 0 is not available".to_string())
        );
        a.insert_sheet("Chosen", 0, Some(4242)).unwrap();
        assert_eq!(a.workbook.worksheets[0].sheet_id, 4242);

        // Deletion by name is case insensitive, and an unknown name is an error, not a no-op.
        a.delete_sheet_by_name("mid2").unwrap();
        assert_eq!(
            a.delete_sheet_by_name("Mid2"),
            Err("Sheet not found".to_string())
        );
        assert_eq!(
            names(&a),
            ["Chosen", "First", "Sheet1", "Mid", "Beta", "Gamma", "Last"]
        );

        // A dead sheet's key is still filed, so an insert into the gap it left must not re-mint it.
        a.insert_sheet("Revived", 3, None).unwrap();
        assert_eq!(names(&a)[3], "Revived");
        assert_eq!(a.workbook.worksheets.len(), 8);

        // Undo of an add removes the sheet again.
        let setup = a.flush();
        a.add_sheet("Doomed").unwrap();
        assert_eq!(names(&a).last().map(String::as_str), Some("Doomed"));
        let added = a.flush();
        let undo: Vec<Patch> = added
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        assert!(!names(&a).contains(&"Doomed".to_string()));
        assert_eq!(a.workbook.worksheets.len(), 8);

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);
        deliver(&mut b, 1, &added);
        deliver(&mut b, 1, &a.flush());
        a.evaluate();
        b.evaluate();
        assert_eq!(names(&b), names(&a));
        let gamma = names(&b).iter().position(|n| n == "Gamma").unwrap() as u32;
        assert_eq!(
            b.get_formatted_cell_value(gamma, 1, 1),
            Ok("gamma".to_string())
        );
        assert_eq!(b.workbook, a.workbook);

        // Concurrent inserts at the same index: both survive, in the same order on both replicas.
        a.insert_sheet("FromA", 1, None).unwrap();
        b.insert_sheet("FromB", 1, None).unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        assert!(names(&a).contains(&"FromA".to_string()));
        assert!(names(&a).contains(&"FromB".to_string()));
        assert_eq!(names(&b), names(&a));
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn move_sheet_converges() {
        let mut a = CollabModel::new(1);
        for _ in 0..4 {
            a.new_sheet();
        }
        assert_eq!(names(&a), ["Sheet1", "Sheet2", "Sheet3", "Sheet4"]);
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // Different sheets moved concurrently: each write lands on its own register.
        a.move_sheet(0, 3).unwrap(); // Sheet1 to the end
        b.move_sheet(3, 0).unwrap(); // Sheet4 to the front
        let (moved, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &moved);
        deliver(&mut a, 2, &from_b);
        assert_eq!(names(&a), ["Sheet4", "Sheet2", "Sheet3", "Sheet1"]);
        assert_eq!(names(&b), names(&a));

        // The same sheet from both sides: the later stamp wins, on both replicas.
        a.move_sheet(1, 3).unwrap(); // Sheet2 to the end
        b.move_sheet(1, 0).unwrap(); // Sheet2 to the front, later in program order
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        assert_eq!(names(&a), ["Sheet2", "Sheet4", "Sheet3", "Sheet1"]);
        assert_eq!(names(&b), names(&a));

        // Undoing A's first move restores Sheet1's original key.
        let undo: Vec<Patch> = moved
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        deliver(&mut b, 1, &a.flush());
        assert_eq!(names(&a), ["Sheet2", "Sheet4", "Sheet1", "Sheet3"]);
        assert_eq!(names(&b), names(&a));

        // A move and an insert aiming at the same gap: no claim on which wins, only that they agree.
        a.move_sheet(3, 1).unwrap();
        b.insert_sheet("New", 1, None).unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        assert_eq!(names(&a), names(&b));
        assert_eq!(
            a.workbook.meta.sheet_positions,
            b.workbook.meta.sheet_positions
        );

        // A move to the index it already sits at writes nothing; a bad index is an error.
        a.move_sheet(1, 1).unwrap();
        assert!(a.flush().is_empty());
        assert_eq!(a.move_sheet(9, 0), Err("Sheet index too large".to_string()));
        assert_eq!(
            a.move_sheet(0, 9),
            Err("Target sheet index too large".to_string())
        );
    }

    /// The sheet each display name ended up on. Equality of this across replicas is the real
    /// convergence claim: agreeing on the *set* of names would not stop two replicas swapping them.
    fn naming<'a>(model: &'a CollabModel<'_>) -> Vec<(&'a str, SheetId)> {
        model
            .workbook
            .worksheets
            .iter()
            .map(|ws| (ws.name.as_str(), ws.sheet_id))
            .collect()
    }

    /// The id of the sheet a single-`AddSheet` commit created.
    fn added_id(commits: &[Commit]) -> SheetId {
        match commits.first().and_then(|c| c.patches.first()) {
            Some(Patch::AddSheet { id, .. }) => *id,
            other => panic!("expected an AddSheet, got {other:?}"),
        }
    }

    /// The display name `model` gave the sheet with this id.
    fn sheet_name<'a>(model: &'a CollabModel<'_>, id: SheetId) -> &'a str {
        model
            .workbook
            .worksheets
            .iter()
            .find(|ws| ws.sheet_id == id)
            .map(|ws| ws.name.as_str())
            .unwrap()
    }

    fn sorted_names(model: &CollabModel<'_>) -> Vec<String> {
        let mut out = names(model);
        out.sort();
        out
    }

    /// Concurrent adds and renames can author the same name on different replicas. Excel needs them
    /// case-insensitively unique, so the losers are renumbered — the same way everywhere.
    #[test]
    fn sheet_name_repair() {
        // One Sheet1, shared by three replicas.
        let mut p1 = CollabModel::new(1);
        p1.new_sheet();
        let setup = p1.flush();
        let mut p2 = CollabModel::new(2);
        let mut p3 = CollabModel::new(3);
        deliver(&mut p2, 1, &setup);
        deliver(&mut p3, 1, &setup);

        // All three add "Data" without having seen each other. Local validation cannot see it.
        p1.add_sheet("Data").unwrap();
        p2.add_sheet("Data").unwrap();
        p3.add_sheet("Data").unwrap();
        let (c1, c2, c3) = (p1.flush(), p2.flush(), p3.flush());
        let (id1, id2, id3) = (added_id(&c1), added_id(&c2), added_id(&c3));

        deliver(&mut p1, 2, &c2);
        deliver(&mut p1, 3, &c3);
        deliver(&mut p2, 1, &c1);
        deliver(&mut p2, 3, &c3);
        deliver(&mut p3, 1, &c1);
        deliver(&mut p3, 2, &c2);

        let expected = ["Data", "Data (1)", "Data (2)", "Sheet1"];
        for peer in [&p1, &p2, &p3] {
            assert_eq!(peer.workbook.worksheets.len(), 4);
            assert_eq!(sorted_names(peer), expected);
            // First write wins: p1 authored first, so p1's sheet keeps the name unsuffixed.
            assert_eq!(sheet_name(peer, id1), "Data");
        }
        // Same names *on the same sheets*, not merely the same set of names.
        assert_eq!(naming(&p1), naming(&p2));
        assert_eq!(naming(&p2), naming(&p3));

        // Commutativity: delivery order cannot change what a replica ends up showing.
        let authored = [(1u32, &c1), (2, &c2), (3, &c3)];
        let orders = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let replays: Vec<CollabModel<'static>> = orders
            .iter()
            .map(|order| {
                let mut consumer = CollabModel::new(9);
                deliver(&mut consumer, 1, &setup);
                for &i in order {
                    let (session, commits) = authored[i];
                    deliver(&mut consumer, session, commits);
                }
                consumer
            })
            .collect();
        for (order, replay) in orders.iter().zip(&replays) {
            assert_eq!(naming(replay), naming(&replays[0]), "order {order:?}");
            assert_eq!(replay.workbook, replays[0].workbook, "order {order:?}");
        }
        assert_eq!(naming(&replays[0]), naming(&p1));

        // A replica that never saw the collision authors "Data (1)" itself. The trailing " (1)" is
        // a number to continue, not a base to suffix again, so it lands on "Data (3)".
        let mut p4 = CollabModel::new(4);
        deliver(&mut p4, 1, &setup);
        p4.add_sheet("Data (1)").unwrap();
        let c4 = p4.flush();
        let id4 = added_id(&c4);
        deliver(&mut p4, 1, &c1);
        deliver(&mut p4, 2, &c2);
        deliver(&mut p4, 3, &c3);
        deliver(&mut p1, 4, &c4);
        for peer in [&p1, &p4] {
            assert_eq!(
                sorted_names(peer),
                ["Data", "Data (1)", "Data (2)", "Data (3)", "Sheet1"]
            );
            assert_eq!(sheet_name(peer, id4), "Data (3)");
            assert_eq!(sheet_name(peer, id1), "Data");
        }
        assert_eq!(naming(&p1), naming(&p4));
        // The other two sheets kept whatever the first pass gave them.
        assert_eq!(sheet_name(&p1, id2), sheet_name(&p2, id2));
        assert_eq!(sheet_name(&p1, id3), sheet_name(&p2, id3));

        // Two replicas rename *different* sheets to the same name.
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Other").unwrap();
        let base = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &base);
        let (sheet1, other) = (
            a.workbook.worksheets[0].sheet_id,
            a.workbook.worksheets[1].sheet_id,
        );
        a.rename_sheet_by_index(0, "X").unwrap();
        b.rename_sheet_by_index(1, "X").unwrap();
        let (ra, rb) = (a.flush(), b.flush());
        deliver(&mut a, 2, &rb);
        deliver(&mut b, 1, &ra);
        for peer in [&a, &b] {
            assert_eq!(sorted_names(peer), ["X", "X (1)"]);
            assert_eq!(sheet_name(peer, sheet1), "X");
            assert_eq!(sheet_name(peer, other), "X (1)");
        }
        assert_eq!(naming(&a), naming(&b));

        // The auto-generated name races too: both replicas mint "Sheet2" off the same tab list.
        let mut c = CollabModel::new(1);
        c.new_sheet();
        let one = c.flush();
        let mut d = CollabModel::new(2);
        deliver(&mut d, 1, &one);
        assert_eq!(c.new_sheet().0, "Sheet2");
        assert_eq!(d.new_sheet().0, "Sheet2");
        let (two_c, two_d) = (c.flush(), d.flush());
        deliver(&mut c, 2, &two_d);
        deliver(&mut d, 1, &two_c);
        for peer in [&c, &d] {
            assert_eq!(sorted_names(peer), ["Sheet1", "Sheet2", "Sheet2 (1)"]);
            assert_eq!(sheet_name(peer, added_id(&two_c)), "Sheet2");
        }
        assert_eq!(naming(&c), naming(&d));
    }

    /// Every defined name, as `(name, scope, formula)`. Sorted: storage order is by identity hash,
    /// which says nothing about the document.
    fn defined(model: &CollabModel<'_>) -> Vec<(String, Option<SheetId>, String)> {
        let mut names: Vec<_> = model
            .workbook
            .defined_names
            .iter()
            .map(|dn| (dn.name.clone(), dn.sheet_id, dn.formula.clone()))
            .collect();
        names.sort();
        names
    }

    /// A copy carries the whole sheet: contents, formatting, sheet properties and the defined names
    /// that named it — with every reference to the original retargeted at the copy.
    #[test]
    fn duplicate_sheet_scenario() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Other").unwrap();
        a.set_user_input(1, 1, 1, "5".to_string()).unwrap();

        a.set_user_input(0, 1, 1, "10".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "=Sheet1!A1*2".to_string())
            .unwrap();
        a.set_user_input(0, 3, 1, "=A1+1".to_string()).unwrap();
        a.set_user_input(0, 4, 1, "=Other!A1".to_string()).unwrap();
        let mut style = Style::default();
        style.font.b = true;
        a.set_cell_style(0, 1, 1, &style).unwrap();
        a.set_row_height(0, 2, 42.0).unwrap();
        let merged = RangeRef::parse_a1("B1:C2").unwrap();
        a.set_merged_range(0, &merged, true).unwrap();
        a.new_defined_name("loc", Some(0), "Sheet1!$A$1").unwrap();
        a.new_defined_name("glob", None, "Sheet1!$A$1").unwrap();
        a.new_defined_name("elsewhere", None, "Other!$A$1").unwrap();
        a.evaluate();

        let (name, at) = a.duplicate_sheet(0).unwrap();
        assert_eq!((name.as_str(), at), ("Sheet1 (1)", 1));
        // The copy sits right after the original, which keeps its own name.
        assert_eq!(names(&a), ["Sheet1", "Sheet1 (1)", "Other"]);
        a.evaluate();

        // An explicit self-reference now names the copy; an implicit one follows its host, and a
        // reference to a third sheet is left where it pointed.
        assert_eq!(
            a.get_cell_formula(1, 2, 1),
            Ok(Some("='Sheet1 (1)'!A1*2".to_string()))
        );
        assert_eq!(a.get_cell_formula(1, 3, 1), Ok(Some("=A1+1".to_string())));
        assert_eq!(
            a.get_cell_formula(1, 4, 1),
            Ok(Some("=Other!A1".to_string()))
        );
        // The source is untouched.
        assert_eq!(
            a.get_cell_formula(0, 2, 1),
            Ok(Some("=Sheet1!A1*2".to_string()))
        );
        for sheet in [0, 1] {
            assert_eq!(
                a.get_formatted_cell_value(sheet, 1, 1),
                Ok("10".to_string())
            );
            assert_eq!(
                a.get_formatted_cell_value(sheet, 2, 1),
                Ok("20".to_string())
            );
            assert_eq!(
                a.get_formatted_cell_value(sheet, 3, 1),
                Ok("11".to_string())
            );
            assert_eq!(a.get_formatted_cell_value(sheet, 4, 1), Ok("5".to_string()));
        }
        // Formatting, row properties and merges came along.
        assert_eq!(a.get_cell_style_or_none(1, 1, 1), Ok(Some(style)));
        assert_eq!(a.get_row_height(1, 2), Ok(42.0));
        assert_eq!(
            a.workbook.worksheets[1].merged_cells,
            a.workbook.worksheets[0].merged_cells
        );

        // Upstream's naming rules: the local name is copied as a local of the copy, the global one
        // that named the source gets a local copy beside it, the unrelated global is left alone.
        let copy_id = a.workbook.worksheets[1].sheet_id;
        let source_id = a.workbook.worksheets[0].sheet_id;
        assert_eq!(
            defined(&a),
            [
                ("elsewhere".to_string(), None, "Other!$A$1".to_string()),
                ("glob".to_string(), None, "Sheet1!$A$1".to_string()),
                (
                    "glob".to_string(),
                    Some(copy_id),
                    "'Sheet1 (1)'!$A$1".to_string()
                ),
                (
                    "loc".to_string(),
                    Some(copy_id),
                    "'Sheet1 (1)'!$A$1".to_string()
                ),
                (
                    "loc".to_string(),
                    Some(source_id),
                    "Sheet1!$A$1".to_string()
                ),
            ]
        );

        // The two sheets are independent documents from here on.
        a.set_user_input(0, 1, 1, "100".to_string()).unwrap();
        a.set_user_input(1, 1, 1, "7".to_string()).unwrap();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("200".to_string()));
        assert_eq!(a.get_formatted_cell_value(1, 2, 1), Ok("14".to_string()));

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.evaluate();
        assert_eq!(names(&b), names(&a));
        assert_eq!(defined(&b), defined(&a));
        for (sheet, row) in [(0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (1, 4)] {
            assert_eq!(
                b.get_formatted_cell_value(sheet, row, 1),
                a.get_formatted_cell_value(sheet, row, 1),
                "value at ({sheet}, {row})"
            );
        }
        assert_eq!(b.workbook, a.workbook);

        // Out of range is an error, with the ordinal writer's message.
        assert_eq!(
            a.duplicate_sheet(99),
            Err("Invalid sheet index".to_string())
        );
    }

    /// A copy carries the source's whole index, so every cell keeps the ordinals it had.
    #[test]
    fn duplicate_sheet_keeps_positions() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 2, 2, "x".to_string()).unwrap();
        a.set_row_height(0, 5, 42.0).unwrap();
        a.merge_cells(&area(3, 3, 2, 2)).unwrap();
        a.duplicate_sheet(0).unwrap();
        a.evaluate();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.evaluate();
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(1, 2, 2), Ok("x".to_string()));
            assert_eq!(m.get_formatted_cell_value(1, 1, 1), Ok(String::new()));
            assert_eq!(m.get_row_height(1, 5), Ok(42.0));
            assert_eq!(
                m.get_merged_cells(1).unwrap(),
                vec![MergedCell {
                    row: 3,
                    column: 3,
                    width: 2,
                    height: 2
                }]
            );
        }
        assert_eq!(
            b.workbook.worksheets[1].index.rows,
            a.workbook.worksheets[1].index.rows
        );
        assert_eq!(
            b.workbook.worksheets[1].index.cols,
            a.workbook.worksheets[1].index.cols
        );
    }

    /// A copy seeds each kind of cell, a formula and a styled empty cell included, alike on a peer.
    #[test]
    fn duplicate_sheet_seeds_every_cell_kind() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "3".to_string()).unwrap();
        a.set_user_input(0, 2, 1, "hi".to_string()).unwrap();
        a.set_user_input(0, 3, 1, "=A1*2".to_string()).unwrap();
        let mut bold = Style::default();
        bold.font.b = true;
        a.set_cell_style(0, 3, 1, &bold).unwrap();
        a.set_cell_style(0, 4, 2, &bold).unwrap(); // a styled empty cell
        a.duplicate_sheet(0).unwrap();
        a.evaluate();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.evaluate();
        assert_eq!(b.workbook, a.workbook);
        for (row, col, value) in [(1, 1, "3"), (2, 1, "hi"), (3, 1, "6"), (4, 2, "")] {
            assert_eq!(
                a.get_formatted_cell_value(1, row, col),
                Ok(value.to_string())
            );
        }
        assert_eq!(a.get_cell_formula(1, 3, 1), Ok(Some("=A1*2".to_string())));
        assert_eq!(a.get_cell_style_or_none(1, 3, 1), Ok(Some(bold.clone())));
        assert_eq!(a.get_cell_style_or_none(1, 4, 2), Ok(Some(bold)));
    }

    #[test]
    fn malformed_sheet_index_payload_is_an_error_not_a_panic() {
        use crate::collab::log::Consumer;
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.duplicate_sheet(0).unwrap();
        let mut commits = a.flush();
        let tampered = commits
            .iter_mut()
            .position(|commit| {
                commit.patches.iter_mut().any(|patch| match patch {
                    Patch::AddSheet {
                        content: Some(content),
                        ..
                    } => {
                        content.index = SheetIndexSeed::Encoded {
                            rows: vec![0xff],
                            columns: vec![0xff],
                        };
                        true
                    }
                    _ => false,
                })
            })
            .unwrap();

        let mut b = CollabModel::new(2);
        for commit in &commits[..tampered] {
            b.apply(commit).unwrap();
        }
        assert!(b.apply(&commits[tampered]).is_err());
    }

    /// The undo of a delete restores the index too, so nothing shifts.
    #[test]
    fn delete_sheet_undo_keeps_positions() {
        let mut a = UserModel::new_empty_with_session("model", "en", "UTC", "en", 1).unwrap();
        let mut b = UserModel::new_empty_with_session("model", "en", "UTC", "en", 2).unwrap();
        a.new_sheet().unwrap();
        a.set_user_input(1, 2, 2, "x").unwrap();
        let merged = Area {
            sheet: 1,
            row: 3,
            column: 3,
            width: 2,
            height: 2,
        };
        a.merge_cells(&merged).unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();

        a.delete_sheet(1).unwrap();
        a.undo().unwrap();
        b.apply_external_diffs(&a.flush_send_queue()).unwrap();
        for m in [&a, &b] {
            assert_eq!(m.get_formatted_cell_value(1, 2, 2).unwrap(), "x");
            assert_eq!(m.get_formatted_cell_value(1, 1, 1).unwrap(), "");
            assert_eq!(
                m.get_merged_cells(1).unwrap(),
                vec![MergedCell {
                    row: 3,
                    column: 3,
                    width: 2,
                    height: 2
                }]
            );
        }
    }

    #[test]
    fn delete_sheet_undo() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Tail").unwrap();
        a.insert_sheet("Data", 1, None).unwrap();
        a.set_user_input(1, 1, 1, "10".to_string()).unwrap();
        a.set_user_input(1, 2, 1, "=A1*2".to_string()).unwrap();
        let mut style = Style::default();
        style.font.b = true;
        a.set_cell_style(1, 1, 1, &style).unwrap();
        a.set_row_height(1, 1, 42.0).unwrap();
        a.set_sheet_color(1, &Color::Rgb("#00ff00".to_string()))
            .unwrap();
        // Scoped to another sheet: the delete must leave it alone.
        a.new_defined_name("kept", Some(0), "Sheet1!$A$1").unwrap();
        a.evaluate();
        let data_id = a.workbook.worksheets[1].sheet_id;
        let data_key = a.workbook.meta.sheet_positions[&data_id].value.clone();
        let before = projection(&a);
        let setup = a.flush();

        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        // B edits the sheet A is deleting. Reaching A after the delete, the edit is dropped there —
        // and the restore holds what A captured, so it is lost on B too rather than resurrected.
        b.set_user_input(1, 1, 1, "999".to_string()).unwrap();
        a.delete_sheet(1).unwrap();
        let deleted = a.flush();
        deliver(&mut a, 2, &b.flush());
        deliver(&mut b, 1, &deleted);
        assert_eq!(names(&a), ["Sheet1", "Tail"]);
        assert_eq!(names(&b), names(&a));
        assert_eq!(b.workbook, a.workbook);

        // Undo: everything the sheet held comes back.
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let undone = a.flush();
        deliver(&mut b, 1, &undone);
        a.evaluate();
        b.evaluate();
        assert_eq!(projection(&a), before);
        assert_eq!(a.workbook.worksheets[1].sheet_id, data_id);
        assert_eq!(a.get_formatted_cell_value(1, 1, 1), Ok("10".to_string()));
        assert_eq!(a.get_formatted_cell_value(1, 2, 1), Ok("20".to_string()));
        assert_eq!(names(&b), names(&a));
        assert_eq!(b.workbook, a.workbook);

        // Redo takes it away again.
        let redo: Vec<Patch> = undone
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(redo);
        let redone = a.flush();
        deliver(&mut b, 1, &redone);
        assert_eq!(names(&a), ["Sheet1", "Tail"]);
        assert_eq!(names(&b), names(&a));
        assert_eq!(b.workbook, a.workbook);

        // While it is dead B takes its name, and A fills the gap it left in the tab order.
        b.add_sheet("Data").unwrap();
        let grabbed = b.flush();
        a.insert_sheet("Filler", 1, None).unwrap();
        let filler_id = a.workbook.worksheets[1].sheet_id;
        // The gap re-mints the very key the dead sheet still holds: only the id separates them.
        assert_eq!(a.workbook.meta.sheet_positions[&filler_id].value, data_key);
        let filled = a.flush();
        deliver(&mut a, 2, &grabbed);
        deliver(&mut b, 1, &filled);

        let undo: Vec<Patch> = redone
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let revived = a.flush();
        deliver(&mut b, 1, &revived);

        // A third replica meets the two sheets sharing a key in the opposite order, which only the
        // id tiebreak keeps from showing them in the opposite order too.
        let mut c = CollabModel::new(3);
        for (session, commits) in [
            (1, &setup),
            (1, &deleted),
            (1, &undone),
            (1, &redone),
            (2, &grabbed),
            (1, &revived),
            (1, &filled),
        ] {
            deliver(&mut c, session, commits);
        }
        a.evaluate();
        b.evaluate();
        c.evaluate();
        for peer in [&a, &b, &c] {
            // The revival authors the name anew, so B's earlier "Data" keeps it and the sheet
            // coming back gives way.
            assert_eq!(
                sorted_names(peer),
                ["Data", "Data (1)", "Filler", "Sheet1", "Tail"]
            );
            assert_eq!(sheet_name(peer, data_id), "Data (1)");
            let data = peer.get_sheet_index_by_sheet_id(data_id).unwrap();
            assert_eq!(
                peer.get_formatted_cell_value(data, 2, 1),
                Ok("20".to_string())
            );
        }
        assert_eq!(naming(&a), naming(&b));
        assert_eq!(naming(&a), naming(&c));
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn late_edit_to_revived_sheet() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.add_sheet("Data").unwrap();
        a.set_user_input(1, 1, 1, "10".to_string()).unwrap(); // A: Data!A1=10
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        b.set_user_input(1, 5, 1, "999".to_string()).unwrap(); // B: Data!A5=999
        let early = b.flush();
        a.delete_sheet(1).unwrap(); // A: delete 'Data'
        let deleted = a.flush();
        b.set_user_input(1, 6, 1, "888".to_string()).unwrap(); // B (concurrently): Data!A6=888
        let late = b.flush();
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        let undone = a.flush();

        // A meets both edits after the revive; B meets the delete after making them.
        deliver(&mut a, 2, &early);
        deliver(&mut a, 2, &late);
        deliver(&mut b, 1, &deleted);
        deliver(&mut b, 1, &undone);
        a.evaluate();
        b.evaluate();
        // Dropped on both, not merely agreed on: the revive stamp outranks either edit's.
        assert_eq!(a.get_formatted_cell_value(1, 5, 1), Ok("".to_string()));
        assert_eq!(b.get_formatted_cell_value(1, 5, 1), Ok("".to_string()));
        assert_eq!(a.get_formatted_cell_value(1, 1, 1), Ok("10".to_string()));
        // A resurrected row would re-enter the index right after the snapshot's, so the ordinal the
        // edit was authored at says nothing: what proves it gone is the sheet still being one row.
        let rows = |m: &CollabModel<'_>| m.workbook.worksheets[1].sheet_data.rows().len();
        assert_eq!((rows(&a), rows(&b)), (1, 1));
        assert_eq!(b.workbook, a.workbook);

        // Only writes from before the revive die: new work on the revived sheet applies as usual.
        b.set_user_input(1, 5, 1, "42".to_string()).unwrap();
        deliver(&mut a, 2, &b.flush());
        a.evaluate();
        b.evaluate();
        assert_eq!(a.get_formatted_cell_value(1, 5, 1), Ok("42".to_string()));
        assert_eq!(b.get_formatted_cell_value(1, 5, 1), Ok("42".to_string()));
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn wrong_references_and_late_names() {
        // Cells under test: A1 `=Nope!A1`, B1 `=SUM(Nope!A1:B2)`, A2 `=total*2`, A3 the name's body.
        let cells = [(1, 1), (1, 2), (2, 1), (3, 1)];
        let same = |o: &Model, c: &CollabModel<'_>, step: &str| {
            for (row, col) in cells {
                assert_eq!(
                    c.get_formatted_cell_value(0, row, col),
                    o.get_formatted_cell_value(0, row, col),
                    "value at {row}:{col} after {step}"
                );
                assert_eq!(
                    c.get_cell_formula(0, row, col),
                    o.get_cell_formula(0, row, col),
                    "formula at {row}:{col} after {step}"
                );
            }
        };

        let mut o = Model::new_empty("model", "en", "UTC", "en").unwrap();
        let mut a = CollabModel::new(1);
        a.new_sheet();
        for (row, col, value) in [
            (1, 1, "=Nope!A1"),
            (1, 2, "=SUM(Nope!A1:B2)"),
            (2, 1, "=total*2"),
            (3, 1, "5"),
        ] {
            o.set_user_input(0, row, col, value.to_string()).unwrap();
            a.set_user_input(0, row, col, value.to_string()).unwrap();
        }
        o.evaluate();
        a.evaluate();
        assert_eq!(
            a.get_cell_formula(0, 1, 1),
            Ok(Some("=Nope!A1".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(0, 1, 1), Ok("#REF!".to_string()));
        assert_eq!(
            a.get_cell_formula(0, 1, 2),
            Ok(Some("=SUM(Nope!A1:B2)".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("#REF!".to_string()));
        // The name does not exist yet.
        assert_eq!(
            a.get_formatted_cell_value(0, 2, 1),
            Ok("#NAME?".to_string())
        );
        same(&o, &a, "seed");

        // The name arrives after the formula that uses it, and the formula picks it up.
        o.new_defined_name("total", None, "Sheet1!$A$3").unwrap();
        a.new_defined_name("total", None, "Sheet1!$A$3").unwrap();
        o.evaluate();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("10".to_string()));
        same(&o, &a, "new_defined_name");

        // Renaming the defined name keeps the formula on it, as a formula typed after the name would.
        a.update_defined_name("total", None, "grand", None, "Sheet1!$A$3")
            .unwrap();
        a.evaluate();
        assert_eq!(
            a.get_cell_formula(0, 2, 1),
            Ok(Some("=grand*2".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(0, 2, 1), Ok("10".to_string()));
        // Back to the authored name, so the delete below still finds it.
        a.update_defined_name("grand", None, "total", None, "Sheet1!$A$3")
            .unwrap();
        a.evaluate();

        // And loses it again when the name goes.
        o.delete_defined_name("total", None).unwrap();
        a.delete_defined_name("total", None).unwrap();
        o.evaluate();
        a.evaluate();
        assert_eq!(
            a.get_formatted_cell_value(0, 2, 1),
            Ok("#NAME?".to_string())
        );
        same(&o, &a, "delete_defined_name");

        // A cell that named the sheet and was then overwritten: the register keeps a stale entry.
        a.set_user_input(0, 1, 3, "=Nope!B1".to_string()).unwrap();
        a.set_user_input(0, 1, 3, "9".to_string()).unwrap();
        assert!(a
            .local
            .unresolved
            .get("NOPE")
            .is_some_and(|cells| !cells.is_empty()));

        // A replica restoring from a snapshot rebuilds the register, so it rebinds too.
        let mut r = CollabModel::decode(&a.encode(), 3).unwrap();

        // A sheet by that name showing up later repairs the reference, as upstream's reparse does.
        o.new_sheet();
        a.new_sheet();
        o.rename_sheet_by_index(1, "Nope").unwrap();
        a.rename_sheet_by_index(1, "Nope").unwrap();
        o.set_user_input(1, 1, 1, "3".to_string()).unwrap();
        a.set_user_input(1, 1, 1, "3".to_string()).unwrap();
        o.evaluate();
        a.evaluate();
        assert_eq!(a.get_formatted_cell_value(0, 1, 1), Ok("3".to_string()));
        assert_eq!(a.get_formatted_cell_value(0, 1, 2), Ok("3".to_string()));
        same(&o, &a, "the sheet appears");
        // The overwritten cell is not touched, and its entry is gone with the rest.
        assert_eq!(a.get_formatted_cell_value(0, 1, 3), Ok("9".to_string()));
        assert_eq!(a.local.unresolved.get("NOPE"), None);

        // The restored replica rebinds the same way from its rebuilt register.
        r.new_sheet();
        r.rename_sheet_by_index(1, "Nope").unwrap();
        r.set_user_input(1, 1, 1, "3".to_string()).unwrap();
        r.evaluate();
        assert_eq!(r.get_formatted_cell_value(0, 1, 1), Ok("3".to_string()));
        assert_eq!(
            r.get_cell_formula(0, 1, 1),
            Ok(Some("=Nope!A1".to_string()))
        );

        // Renaming the sheet keeps the reference: it was bound to the id when the sheet arrived.
        o.rename_sheet_by_index(1, "Other").unwrap();
        a.rename_sheet_by_index(1, "Other").unwrap();
        o.evaluate();
        a.evaluate();
        assert_eq!(
            a.get_cell_formula(0, 1, 1),
            Ok(Some("=Other!A1".to_string()))
        );
        assert_eq!(a.get_formatted_cell_value(0, 1, 1), Ok("3".to_string()));
        same(&o, &a, "the sheet is renamed");

        // All of it over the wire: a peer that only saw the commits reads the same cells.
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());
        b.evaluate();
        for (row, col) in cells {
            assert_eq!(
                b.get_formatted_cell_value(0, row, col),
                a.get_formatted_cell_value(0, row, col),
                "value at {row}:{col} on the peer"
            );
            assert_eq!(
                b.get_cell_formula(0, row, col),
                a.get_cell_formula(0, row, col),
                "formula at {row}:{col} on the peer"
            );
        }
    }

    /// Two cells at different positions can author the identical binding — same keys, same
    /// relative flags.
    #[test]
    fn shared_binding_serves_every_host() {
        let mut model = CollabModel::new(1);
        model.new_sheet();
        model.set_user_input(0, 1, 1, "5".to_string()).unwrap();
        model.set_user_input(0, 1, 4, "=A1".to_string()).unwrap();
        model.set_user_input(0, 1, 5, "=A1".to_string()).unwrap();
        model.evaluate();

        assert_eq!(model.get_formatted_cell_value(0, 1, 4), Ok("5".to_string()));
        assert_eq!(model.get_formatted_cell_value(0, 1, 5), Ok("5".to_string()));

        // A row above everything: the target and both hosts slide down together.
        model.insert_rows(0, 1, 1).unwrap();
        model.evaluate();
        assert_eq!(model.get_formatted_cell_value(0, 2, 4), Ok("5".to_string()));
        assert_eq!(model.get_formatted_cell_value(0, 2, 5), Ok("5".to_string()));
        assert_eq!(model.get_cell_formula(0, 2, 4), Ok(Some("=A2".to_string())));
    }

    /// The `$` flags are display metadata the binding carries: a relative reference is shown
    /// relative, an absolute one with its dollars, whatever the evaluator is handed.
    #[test]
    fn display_keeps_the_dollars_it_was_given() {
        let mut model = CollabModel::new(1);
        model.new_sheet();
        model.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        model.set_user_input(0, 3, 2, "=A1".to_string()).unwrap();
        model.set_user_input(0, 4, 2, "=$A$1".to_string()).unwrap();
        model
            .set_user_input(0, 5, 2, "=SUM($A1:A$1)".to_string())
            .unwrap();
        assert_eq!(model.get_cell_formula(0, 3, 2), Ok(Some("=A1".to_string())));
        assert_eq!(
            model.get_cell_formula(0, 4, 2),
            Ok(Some("=$A$1".to_string()))
        );
        assert_eq!(
            model.get_cell_formula(0, 5, 2),
            Ok(Some("=SUM($A1:A$1)".to_string()))
        );
    }

    /// A rename writes one register and nothing else. A peer that bound `=Sheet1!A1` before the
    /// rename landed still points at the same sheet, and shows it under its new name.
    #[test]
    fn rename_needs_no_formula_rewrite() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.new_sheet();
        a.set_user_input(0, 1, 1, "7".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        // Concurrent: `a` renames the sheet, `b` writes a formula naming it by its old name.
        a.rename_sheet_by_index(0, "Data").unwrap();
        b.set_user_input(1, 1, 1, "=Sheet1!A1".to_string()).unwrap();
        let (from_a, from_b) = (a.flush(), b.flush());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);
        a.evaluate();
        b.evaluate();

        assert_eq!(a.workbook, b.workbook);
        for model in [&a, &b] {
            assert_eq!(model.workbook.worksheets[0].name, "Data");
            assert_eq!(
                model.get_cell_formula(1, 1, 1),
                Ok(Some("=Data!A1".to_string()))
            );
            assert_eq!(model.get_formatted_cell_value(1, 1, 1), Ok("7".to_string()));
        }
    }

    /// A defined name's body is bound too, so it follows a sheet rename with no rewrite — the
    /// text `get_defined_name_list` shows is a projection of the binding, not stored state.
    #[test]
    fn defined_name_body_follows_a_rename() {
        let mut model = CollabModel::new(1);
        model.new_sheet();
        model.set_user_input(0, 1, 1, "42".to_string()).unwrap();
        model
            .new_defined_name("MyName", None, "Sheet1!$A$1")
            .unwrap();
        model
            .set_user_input(0, 5, 5, "=MyName".to_string())
            .unwrap();
        model.evaluate();
        assert_eq!(
            model.get_formatted_cell_value(0, 5, 5),
            Ok("42".to_string())
        );

        model.rename_sheet_by_index(0, "Data").unwrap();
        model.evaluate();
        assert_eq!(
            model.get_defined_name_list(),
            vec![("MyName".to_string(), None, "Data!$A$1".to_string())]
        );
        assert_eq!(
            model.get_formatted_cell_value(0, 5, 5),
            Ok("42".to_string())
        );
    }

    /// A reference naming a sheet that is not there is stored and evaluates to `#REF!`, as ordinal
    /// does.
    #[test]
    fn unbindable_input_is_refused() {
        let mut model = CollabModel::new(1);
        model.new_sheet();
        model
            .set_user_input(0, 1, 1, "=NoSuchSheet!A1".to_string())
            .unwrap();
        model
            .update_cell_with_formula(0, 1, 2, "=NoSuchSheet!A1".to_string())
            .unwrap();
        model
            .new_defined_name("Nope", None, "NoSuchSheet!$A$1")
            .unwrap();
        model.evaluate();
        assert_eq!(
            model.get_formatted_cell_value(0, 1, 1),
            Ok("#REF!".to_string())
        );
        assert_eq!(
            model.get_formatted_cell_value(0, 1, 2),
            Ok("#REF!".to_string())
        );
        assert_eq!(model.workbook.defined_names.len(), 1);
        // A scope index that is not a sheet has nothing to hang the name on.
        assert!(model
            .new_defined_name("Nope2", Some(9), "Sheet1!$A$1")
            .is_err());
    }

    #[test]
    fn redundant_style_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        a.set_cell_style(0, 1, 1, &bold()).unwrap();
        assert_eq!(a.flush().len(), 1);

        a.set_cell_style(0, 1, 1, &bold()).unwrap();
        assert!(a.flush().is_empty()); // redundant

        a.set_cell_style(0, 2, 2, &bold()).unwrap();
        a.flush();
        a.copy_cell_style((0, 1, 1), (0, 2, 2)).unwrap();
        assert!(a.flush().is_empty());
        // A different style still emits.
        a.set_cell_style(0, 1, 1, &italic()).unwrap();
        assert_eq!(a.flush().len(), 1);
        assert_eq!(a.get_cell_style_or_none(0, 1, 1), Ok(Some(italic())));
    }

    #[test]
    fn redundant_merge_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        let range = RangeRef::parse_a1("A1:B2").unwrap();
        a.set_merged_range(0, &range, true).unwrap();
        assert_eq!(a.flush().len(), 1);

        a.set_merged_range(0, &range, true).unwrap();
        assert!(a.flush().is_empty()); // redundant

        // range outside materialized window of cells, no patch is produced
        let other = RangeRef::parse_a1("D4:E5").unwrap();
        let (rows, cols) = (
            a.workbook.worksheets[0].index.rows.len(),
            a.workbook.worksheets[0].index.cols.len(),
        );
        a.set_merged_range(0, &other, false).unwrap();
        assert!(a.flush().is_empty());
        // Unmaterialized corners stayed unmaterialized: the skipped patch minted no keys.
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), rows);
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), cols);

        // Unmerging what is merged still emits, once.
        a.set_merged_range(0, &range, false).unwrap();
        assert_eq!(a.flush().len(), 1);
        assert!(a.workbook.worksheets[0].merged_cells.is_empty());
        a.set_merged_range(0, &range, false).unwrap();
        assert!(a.flush().is_empty());
    }

    #[test]
    fn redundant_comment_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        a.set_comment(0, 1, 1, Some(("note".into(), "me".into())))
            .unwrap();
        assert_eq!(a.flush().len(), 1);

        a.set_comment(0, 1, 1, Some(("note".into(), "me".into())))
            .unwrap();
        assert!(a.flush().is_empty()); // redundant

        // No comment there to remove — on a materialized cell, and on one that does not exist.
        let (rows, cols) = (
            a.workbook.worksheets[0].index.rows.len(),
            a.workbook.worksheets[0].index.cols.len(),
        );
        a.set_comment(0, 1, 2, None).unwrap();
        a.set_comment(0, 40, 40, None).unwrap();
        assert!(a.flush().is_empty());
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), rows);
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), cols);

        // Different text, and then the removal, both change something.
        a.set_comment(0, 1, 1, Some(("other".into(), "me".into())))
            .unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_comment(0, 1, 1, None).unwrap();
        assert_eq!(a.flush().len(), 1);
        assert!(a.workbook.worksheets[0].comments.is_empty());
    }

    #[test]
    fn redundant_rename_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        a.rename_sheet_by_index(0, "Data").unwrap();
        assert_eq!(a.flush().len(), 1);

        a.rename_sheet_by_index(0, "Data").unwrap();
        assert!(a.flush().is_empty()); // redundant
        assert_eq!(a.workbook.worksheets[0].get_name(), "Data");

        // Validation is unchanged, and still runs first.
        a.new_sheet();
        assert!(a.rename_sheet_by_index(1, "Data").is_err());
        assert!(a.rename_sheet_by_index(0, "[").is_err());
        // Renaming a sheet to its own name is a no-op, not a collision error.
        a.flush();
        let own_name = a.workbook.worksheets[1].get_name();
        a.rename_sheet_by_index(1, &own_name).unwrap();
        assert!(a.flush().is_empty());
    }

    #[test]
    fn deleting_unmaterialized_rows_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.flush();

        a.delete_rows(0, 50, 3).unwrap();
        a.delete_columns(0, 50, 3).unwrap();
        assert!(a.flush().is_empty());

        // A range that does hold materialized ordinals still commits.
        a.delete_rows(0, 1, 3).unwrap();
        assert_eq!(a.flush().len(), 1);

        // Validation is unchanged.
        assert!(a.delete_rows(0, 1, 0).is_err());
        assert!(a.delete_columns(0, 1, 0).is_err());
    }

    #[test]
    fn redundant_row_property_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.flush();

        a.set_row_height(0, 1, 40.0).unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_row_height(0, 1, 40.0).unwrap();
        assert!(a.flush().is_empty()); // redundant

        a.set_row_hidden(0, 1, true).unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_row_hidden(0, 1, true).unwrap();
        assert!(a.flush().is_empty()); // redundant

        // An unmaterialized row already holds the defaults, so writing them mints no key.
        let rows = a.workbook.worksheets[0].index.rows.len();
        a.set_row_height(0, 40, DEFAULT_ROW_HEIGHT).unwrap();
        a.set_row_hidden(0, 40, false).unwrap();
        assert!(a.flush().is_empty());
        assert_eq!(a.workbook.worksheets[0].index.rows.len(), rows);

        // Validation is unchanged, and still runs first.
        assert!(a.set_row_height(0, 1, -1.0).is_err());
        assert!(a.set_row_hidden(0, 0, true).is_err());

        // Different values still emit.
        a.set_row_height(0, 1, 60.0).unwrap();
        a.set_row_hidden(0, 1, false).unwrap();
        assert_eq!(a.flush().len(), 2);
        assert_eq!(a.get_row_height(0, 1), Ok(60.0));
        assert_eq!(a.is_row_hidden(0, 1), Ok(false));
    }

    #[test]
    fn redundant_column_property_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        a.flush();

        a.set_column_width(0, 1, 120.0).unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_column_width(0, 1, 120.0).unwrap();
        assert!(a.flush().is_empty()); // redundant

        a.set_column_hidden(0, 1, true).unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_column_hidden(0, 1, true).unwrap();
        assert!(a.flush().is_empty()); // redundant

        // An unmaterialized column already holds the defaults, so writing them mints no key.
        let cols = a.workbook.worksheets[0].index.cols.len();
        a.set_column_width(0, 30, DEFAULT_COLUMN_WIDTH).unwrap();
        a.set_column_hidden(0, 30, false).unwrap();
        assert!(a.flush().is_empty());
        assert_eq!(a.workbook.worksheets[0].index.cols.len(), cols);

        // Validation is unchanged, and still runs first.
        assert!(a.set_column_width(0, 1, -1.0).is_err());
        assert!(a.set_column_hidden(0, 0, true).is_err());

        // Different values still emit.
        a.set_column_width(0, 1, 200.0).unwrap();
        a.set_column_hidden(0, 1, false).unwrap();
        assert_eq!(a.flush().len(), 2);
        assert_eq!(a.get_column_width(0, 1), Ok(200.0));
        assert_eq!(a.is_column_hidden(0, 1), Ok(false));
    }

    #[test]
    fn redundant_sheet_property_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        let red = Color::Rgb("#FF0000".to_string());
        a.set_sheet_color(0, &red).unwrap();
        assert_eq!(a.flush().len(), 1);
        a.set_sheet_color(0, &red).unwrap();
        assert!(a.flush().is_empty()); // redundant

        a.set_show_grid_lines(0, false).unwrap();
        a.set_frozen_rows(0, 2).unwrap();
        assert_eq!(a.flush().len(), 2);
        a.set_show_grid_lines(0, false).unwrap();
        a.set_frozen_rows(0, 2).unwrap();
        assert!(a.flush().is_empty()); // redundant

        // The values the sheet already has, never written by anyone.
        a.set_frozen_columns(0, 0).unwrap();
        a.set_sheet_state(0, SheetState::Visible).unwrap();
        assert!(a.flush().is_empty());

        // Validation is unchanged, and still runs first.
        assert!(a.set_frozen_rows(0, -1).is_err());
        assert!(a.set_frozen_columns(0, -1).is_err());

        // A different value still emits.
        a.set_frozen_rows(0, 3).unwrap();
        assert_eq!(a.flush().len(), 1);
        assert_eq!(a.workbook.worksheets[0].frozen_rows, 3);
    }

    #[test]
    fn redundant_workbook_property_emits_nothing() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.flush();
        a.set_locale("en-GB").unwrap();
        a.set_timezone("Europe/Berlin").unwrap();
        assert_eq!(a.flush().len(), 2);
        a.set_locale("en-GB").unwrap();
        a.set_timezone("Europe/Berlin").unwrap();
        assert!(a.flush().is_empty()); // redundant

        // The theme the workbook already has.
        let theme = a.workbook.theme.clone();
        a.set_theme(theme);
        assert!(a.flush().is_empty());

        // Validation is unchanged, and still runs first.
        assert!(a.set_locale("nope").is_err());
        assert!(a.set_timezone("Nowhere/Nothing").is_err());

        // A different value still emits.
        a.set_locale("es").unwrap();
        assert_eq!(a.flush().len(), 1);
        assert_eq!(a.workbook.settings.locale, "es");
    }

    #[test]
    fn redundant_height_loses_to_a_concurrent_edit() {
        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_row_height(0, 1, 40.0).unwrap();
        let setup = a.flush();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &setup);

        b.set_row_height(0, 1, 80.0).unwrap();
        a.set_row_height(0, 1, 40.0).unwrap(); // redundant, and later than B's write
        let (from_a, from_b) = (a.flush(), b.flush());
        assert!(from_a.is_empty());
        deliver(&mut b, 1, &from_a);
        deliver(&mut a, 2, &from_b);

        for m in [&a, &b] {
            assert_eq!(m.get_row_height(0, 1), Ok(80.0));
        }
        assert_eq!(b.workbook, a.workbook);
    }

    #[test]
    fn links_replicate() {
        let external = |target: &str| Link::External {
            target: target.to_string(),
            tooltip: None,
        };
        let internal = |location: &str| Link::Internal {
            location: location.to_string(),
            tooltip: None,
        };
        fn agree(a: &CollabModel<'_>, b: &CollabModel<'_>) {
            let list = a.get_links_list(0).unwrap();
            assert_eq!(b.get_links_list(0), Ok(list.clone()));
            let mut sorted = list.clone();
            sorted.sort_by_key(|l| (l.row, l.column));
            assert_eq!(sorted, list);
            let links_a = &a.workbook.worksheets[0].index.registers.links;
            let links_b = &b.workbook.worksheets[0].index.registers.links;
            assert_eq!(links_a, links_b);
        }

        let mut a = CollabModel::new(1);
        a.new_sheet();
        a.set_user_input(0, 1, 1, "1".to_string()).unwrap();
        let mut b = CollabModel::new(2);
        deliver(&mut b, 1, &a.flush());

        a.set_cell_link(0, 1, 1, external("https://ironcalc.com"))
            .unwrap();
        assert_eq!(
            a.get_cell_link(0, 1, 1),
            Ok(Some(external("https://ironcalc.com")))
        );
        exchange(&mut a, &mut b);
        agree(&a, &b);
        a.set_cell_link(0, 1, 1, external("https://ironcalc.com"))
            .unwrap(); // identity action
        assert!(a.flush().is_empty());
        // assert that only valid location string can be used
        assert!(a.set_cell_link(0, 1, 2, internal("A1+1")).is_err());
        assert!(a.set_cell_link(0, 1, 2, internal("SUM(A1:A2)")).is_err());
        assert!(a.flush().is_empty());

        a.set_cell_link(0, 1, 2, external("https://a.only"))
            .unwrap();
        a.set_cell_link(0, 2, 2, external("https://from.a"))
            .unwrap();
        b.set_cell_link(0, 2, 2, external("https://from.b"))
            .unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(
                m.get_cell_link(0, 2, 2),
                Ok(Some(external("https://from.b")))
            );
            assert_eq!(
                m.get_cell_link(0, 1, 2),
                Ok(Some(external("https://a.only")))
            );
        }

        a.delete_cell_link(0, 2, 2).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 2, 2), Ok(None));
        }
        a.delete_cell_link(0, 2, 2).unwrap();
        assert!(a.flush().is_empty());

        // assert auto-link on URL
        a.set_user_input(0, 1, 3, "https://example.com".to_string())
            .unwrap();
        a.set_user_input(0, 2, 3, "'https://example.com".to_string())
            .unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(
                m.get_cell_link(0, 1, 3),
                Ok(Some(external("https://example.com")))
            );
            assert_eq!(m.get_cell_link(0, 2, 3), Ok(None));
            assert_eq!(
                m.get_formatted_cell_value(0, 1, 3),
                Ok("https://example.com".to_string())
            );
            let style = m.get_style_for_cell(0, 1, 3).unwrap();
            assert!(style.font.u);
            assert_eq!(style.font.color, Color::Theme(THEME_COLOR_HYPERLINK, 0.0));
        }

        // clear content - delete link but leave formatting
        a.range_clear_contents(&area(1, 3, 1, 1)).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 1, 3), Ok(None));
            assert!(m.get_style_for_cell(0, 1, 3).unwrap().font.u);
        }

        // a link on a deleted row is unreachable, and comes back with the row an undo restores.
        a.delete_rows(0, 1, 1).unwrap();
        let deleted = a.flush();
        deliver(&mut b, 1, &deleted);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 1, 2), Ok(None));
        }
        let undo: Vec<Patch> = deleted
            .iter()
            .rev()
            .flat_map(|commit| invert_patches(&commit.patches))
            .collect();
        a.commit_local(undo);
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(
                m.get_cell_link(0, 1, 2),
                Ok(Some(external("https://a.only")))
            );
        }

        // a dynamic link shows up in the list, and a stored link on the same cell wins.
        a.set_user_input(0, 4, 4, "=HYPERLINK(\"https://x.y\")".to_string())
            .unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        let dynamic = |m: &CollabModel<'_>| {
            m.get_links_list(0)
                .unwrap()
                .into_iter()
                .find(|l| (l.row, l.column) == (4, 4))
                .map(|l| (l.dynamic, l.link))
        };
        for m in [&a, &b] {
            assert_eq!(dynamic(m), Some((true, external("https://x.y"))));
        }
        a.set_cell_link(0, 4, 4, external("https://z.z")).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(dynamic(m), Some((false, external("https://z.z"))));
        }

        // an internal location follows its target through an insert and the sheet through a
        // rename, exactly as a formula naming the same cell would.
        a.set_cell_link(0, 1, 5, internal("Sheet1!A30")).unwrap();
        assert_eq!(a.get_cell_link(0, 1, 5), Ok(Some(internal("Sheet1!A30"))));
        exchange(&mut a, &mut b);
        agree(&a, &b);
        a.insert_rows(0, 10, 2).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 1, 5), Ok(Some(internal("Sheet1!A32"))));
        }
        a.rename_sheet_by_index(0, "Data").unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 1, 5), Ok(Some(internal("Data!A32"))));
        }

        // a location naming a sheet that does not exist reads back as typed. The sheet arrives
        // from the other replica, which never saw the link, so nothing rebinds it then; the
        // rename on this side binds it to the id first, and the new name carries it.
        a.set_cell_link(0, 2, 5, internal("Nope!B2")).unwrap();
        assert_eq!(a.get_cell_link(0, 2, 5), Ok(Some(internal("Nope!B2"))));
        b.new_sheet();
        b.rename_sheet_by_index(1, "Nope").unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 2, 5), Ok(Some(internal("Nope!B2"))));
        }
        a.rename_sheet_by_index(1, "Other").unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        for m in [&a, &b] {
            assert_eq!(m.get_cell_link(0, 2, 5), Ok(Some(internal("Other!B2"))));
        }

        // a link written against a cell another replica clears concurrently: a stale link is
        // fine as long as both replicas hold the same one.
        a.set_user_input(0, 1, 6, "x".to_string()).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        a.set_cell_link(0, 1, 6, external("https://f.one")).unwrap();
        b.range_clear_contents(&area(1, 6, 1, 1)).unwrap();
        exchange(&mut a, &mut b);
        agree(&a, &b);
        assert_eq!(b.get_cell_link(0, 1, 6), a.get_cell_link(0, 1, 6));
        assert_eq!(
            b.get_formatted_cell_value(0, 1, 6),
            a.get_formatted_cell_value(0, 1, 6)
        );
    }
}
