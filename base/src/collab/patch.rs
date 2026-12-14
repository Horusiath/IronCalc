//! Replicated operations.
//!
//! A [`Patch`] is an assignment `register ← value`. The register is addressed by a scope (workbook,
//! sheet, row, column, cell, defined name, ...) together with a *property discriminant*, and removal
//! is expressed as `None` rather than a dedicated operation.
//!
//! The property discriminant being part of the register address is what makes concurrent edits to
//! different properties of the same object survive: renaming a sheet and recolouring it are writes
//! to two different registers, so neither loses. Collapsing a property sub-enum into a single
//! register would silently change that.
//!
//! Column spans are the one register address that is not a single object. A sequential edit shatters
//! any wide span it partly overlaps eagerly — the wide register is removed and the narrower ones
//! written in the same commit — so locally spans never overlap. Only concurrency can make them, and
//! overlapping spans are then resolved per position by register write timestamp: LWW, newest
//! covering span wins. v1 emitters never shatter: a column property write is a point write to the
//! single-column span `(k, k)`, and the read-time resolution handles narrow-over-wide. Open-ended
//! spans are spelled two
//! ways on purpose: `Option` axes in the generic [`RangeRef`](crate::types::RangeRef) world, where
//! [`Ordinal`](crate::types::Ordinal) has no sentinel to spare, and [`FractionalKey::NULL`]
//! brackets in this FractionalKey-native patch and storage layer.
//!
//! Patches must be **index-free**: they may not carry values whose meaning depends on a replica's
//! local tables. Style indices into `Styles.cell_xfs`, shared-string indices and shared-formula
//! indices are all assigned by local insertion order, so two replicas can mint the same index for
//! different content. Patches therefore carry resolved values ([`Style`], the formula text, ...) and
//! each replica interns them locally on apply. Rows, columns and sheets are addressed by
//! [`FractionalKey`] instead, which every replica agrees on by construction.
//!
//! Every `prev` field is undo data. It is `#[bitcode(skip)]`, so it is populated only on locally
//! generated patches and comes back defaulted on anything received from a peer.
//!
//! # Wire format
//!
//! [`encode_patches`] writes a [`PATCH_FORMAT_VERSION`] byte, then the bitcode payload. bitcode
//! encodes an enum variant as its *index*, so [`Patch`] variants and the property enums below may
//! only ever be **appended** — reordering or removing one silently reinterprets older payloads.
//!
//! Caveat: a malformed [`FractionalKey`], [`KeyList`] or
//! [`FractionalIndex`](super::fractional_index::FractionalIndex) payload panics inside the bitcode
//! decoder instead of erroring, so untrusted bytes must not reach [`decode_patches`] yet.

use crate::cf_types::CfRule;
use crate::collab::codec::KeyList;
use crate::collab::formula::StableFormula;
use crate::collab::fractional_index::{virtual_ordinal, FractionalKey};
use crate::collab::log::Timestamp;
use crate::collab::model::{CommentBody, StableCellAddress, StableLink, StableRange};
use crate::collab::DynError;
use crate::constants::{DEFAULT_COLUMN_WIDTH, DEFAULT_ROW_HEIGHT};
use crate::expressions::token::Error;
use crate::types::{
    BorderItem, Color, Dxf, FontScheme, HorizontalAlignment, SheetState, Style, StyleIncludes,
    Theme, VerticalAlignment,
};
use crate::{COLUMN_WIDTH_FACTOR, ROW_HEIGHT_FACTOR};
use bitcode::{Decode, Encode};
use smallvec::{smallvec, SmallVec};
use std::collections::HashMap;

/// Identifies a sheet. Minted by hashing the creating replica's session, so two peers adding a
/// sheet concurrently do not collide.
pub type SheetId = u32;

/// Identifies a named style. Hashed from the name it was created under, so two peers creating the
/// same style concurrently write one register rather than two.
pub type NamedStyleId = u64;

/// Identifies a defined name. Hashed from the scope and case-folded name it was created under, so
/// two peers creating the same name concurrently write one register rather than two.
pub type DefinedNameId = u64;

/// Version byte prefixing every [`encode_patches`] payload.
pub const PATCH_FORMAT_VERSION: u8 = 1;

/// Encodes a commit's worth of patches: the version byte, then the bitcode payload.
pub fn encode_patches(patches: &[Patch]) -> Result<Vec<u8>, DynError> {
    let mut out = Vec::new();
    out.push(PATCH_FORMAT_VERSION);
    out.extend_from_slice(&bitcode::encode(patches));
    Ok(out)
}

/// Reads back what [`encode_patches`] wrote, rejecting a payload this build cannot interpret.
pub fn decode_patches(bytes: &[u8]) -> Result<Vec<Patch>, DynError> {
    let (&version, payload) = bytes.split_first().ok_or("empty patch payload")?;
    if version != PATCH_FORMAT_VERSION {
        return Err(format!("unsupported patch format version: {version}").into());
    }
    Ok(bitcode::decode(payload)?)
}

/// The patches that undo `patches`, in reverse order. Undo is a new commit — see
/// [`log`](crate::collab::log) — so an inverse wins by being later, never by rewriting history.
///
/// It is built from the `prev` fields, which are local-only, so this is meaningful only on patches
/// this replica authored. What inverts: every `Set*` whose `prev` is populated, an insert into the
/// matching delete, and a delete into the matching insert followed by restores of the snapshot's
/// state and cells. What does not, and is dropped:
///
/// - an insert of [virtual keys](virtual_ordinal): those are not the author's. Every replica
///   reaching that far mints the same ones, so a peer may hold content under them that this
///   replica has not seen, and deleting them would take it along. They stay, empty,
/// - `DeleteSheet` with no [`SheetRestore`] captured — a user-initiated delete still takes no
///   snapshot, so only the one an `AddSheet` inverted into puts its sheet back,
/// - anything whose `prev` came off the wire, where it decodes as the default.
///
/// A delete's cell and row restores apply at the undo's own stamp: at the captured one they would
/// be dead under the delete they undo.
/// The keys of an insert its author minted, which are the ones its inverse may delete.
fn inserted_by_a_session(keys: &KeyList) -> KeyList {
    keys.iter()
        .filter(|key| virtual_ordinal(key).is_none()) // non-virtual keys
        .collect()
}

pub fn invert_patches(patches: &[Patch]) -> Vec<Patch> {
    let mut out = Vec::new();
    for patch in patches.iter().rev() {
        match patch {
            Patch::SetCellValue {
                sheet,
                at,
                value,
                prev,
                ..
            } => {
                if prev.len() == at.len() {
                    let writes = (at.cells().zip(prev))
                        .map(|(at, prev)| (at, prev.clone(), value.clone()))
                        .collect();
                    out.extend(group_cell_values(*sheet, writes));
                }
            }
            Patch::SetCellStyle {
                sheet,
                at,
                props,
                prev,
                ..
            } => {
                if !prev.is_empty() {
                    out.push(Patch::SetCellStyle {
                        sheet: *sheet,
                        at: at.clone(),
                        props: prev.clone(),
                        ts: None,
                        prev: props.clone(),
                    });
                }
            }
            Patch::InsertRows { sheet, keys } => {
                let keys = inserted_by_a_session(keys);
                if keys.is_empty() {
                    continue;
                }
                out.push(Patch::DeleteRows {
                    sheet: *sheet,
                    prev: keys
                        .iter()
                        .map(|k| RowSnapshot {
                            key: k.clone(),
                            state: RowState::default(),
                            props: Vec::new(),
                            cell_values: Vec::new(),
                            cell_styles: Vec::new(),
                        })
                        .collect(),
                    keys,
                })
            }
            Patch::InsertColumns { sheet, keys } => {
                let keys = inserted_by_a_session(keys);
                if keys.is_empty() {
                    continue;
                }
                out.push(Patch::DeleteColumns {
                    sheet: *sheet,
                    prev: keys
                        .iter()
                        .map(|k| ColumnSnapshot {
                            key: k.clone(),
                            state: ColState::default(),
                            props: Vec::new(),
                            cell_values: Vec::new(),
                            cell_styles: Vec::new(),
                        })
                        .collect(),
                    keys,
                })
            }
            Patch::SetRowProperty {
                sheet,
                rows,
                props,
                prev,
                ..
            } => {
                if !prev.is_empty() {
                    out.push(Patch::SetRowProperty {
                        sheet: *sheet,
                        rows: rows.clone(),
                        props: prev.clone(),
                        ts: None,
                        prev: props.clone(),
                    });
                }
            }
            Patch::SetColumnSpan {
                sheet,
                span,
                props,
                prev,
                ..
            } => {
                if !prev.is_empty() {
                    out.push(Patch::SetColumnSpan {
                        sheet: *sheet,
                        span: span.clone(),
                        props: prev.clone(),
                        ts: None,
                        prev: props.clone(),
                    });
                }
            }
            Patch::SetSheetProperty { sheet, prev, .. } => {
                if let Some(property) = prev {
                    out.push(Patch::SetSheetProperty {
                        sheet: *sheet,
                        property: property.clone(),
                        prev: None,
                    });
                }
            }
            Patch::SetWorkbookProperty { prev, .. } => {
                if let Some(property) = prev {
                    out.push(Patch::SetWorkbookProperty {
                        property: property.clone(),
                        prev: None,
                    });
                }
            }
            Patch::SetDefinedName { id, property, prev } => {
                if let Some(previous) = prev {
                    out.push(Patch::SetDefinedName {
                        id: *id,
                        property: previous.clone(),
                        prev: Some(property.clone()),
                    });
                }
            }
            Patch::SetNamedStyle { id, property, prev } => {
                if let Some(previous) = prev {
                    out.push(Patch::SetNamedStyle {
                        id: *id,
                        property: previous.clone(),
                        prev: Some(property.clone()),
                    });
                }
            }
            Patch::AddConditionalFormat { sheet, key, .. } => {
                out.push(Patch::DeleteConditionalFormat {
                    sheet: *sheet,
                    key: key.clone(),
                    prev: None,
                })
            }
            Patch::DeleteConditionalFormat { sheet, key, prev } => {
                if let Some(state) = prev {
                    out.push(Patch::AddConditionalFormat {
                        sheet: *sheet,
                        key: key.clone(),
                        rule: Box::new(state.rule.clone()),
                        ranges: state.ranges.clone(),
                    });
                }
            }
            Patch::SetConditionalFormat {
                sheet, key, prev, ..
            } => {
                if let Some(property) = prev {
                    out.push(Patch::SetConditionalFormat {
                        sheet: *sheet,
                        key: key.clone(),
                        property: property.clone(),
                        prev: None,
                    });
                }
            }
            Patch::SetMergedRange {
                sheet,
                range,
                merged,
                prev,
            } => out.push(Patch::SetMergedRange {
                sheet: *sheet,
                range: range.clone(),
                merged: *prev,
                prev: *merged,
            }),
            Patch::SetComment {
                sheet,
                at,
                comment,
                prev,
            } => out.push(Patch::SetComment {
                sheet: *sheet,
                at: at.clone(),
                comment: prev.clone(),
                prev: comment.clone(),
            }),
            Patch::SetCellLink {
                sheet,
                at,
                link,
                prev,
            } => out.push(Patch::SetCellLink {
                sheet: *sheet,
                at: at.clone(),
                link: prev.clone(),
                prev: link.clone(),
            }),
            Patch::DeleteRows { sheet, keys, prev } => {
                // Snapshots came off the wire, or none were taken: there is nothing to restore.
                if prev.len() != keys.len() {
                    continue;
                }
                out.push(Patch::InsertRows {
                    sheet: *sheet,
                    keys: keys.clone(),
                });
                // Restores take the undo's stamp: at their captured one they would be older than the
                // delete they undo, so dead.
                let mut rows = Vec::new();
                for snap in prev {
                    for (props, _) in &snap.props {
                        rows.push((snap.key.clone(), props.clone(), Vec::new()));
                    }
                }
                out.extend(group_row_props(*sheet, rows));
                for snap in prev {
                    for (col, input, _) in &snap.cell_values {
                        out.push(Patch::SetCellValue {
                            sheet: *sheet,
                            at: CellTarget::Cell((snap.key.clone(), col.clone())),
                            value: Some(input.clone()),
                            ts: None,
                            prev: vec![None],
                        });
                    }
                }
                let mut styles = Vec::new();
                for snap in prev {
                    for (col, props, _) in &snap.cell_styles {
                        let at = (snap.key.clone(), col.clone());
                        styles.push((at, props.clone(), Vec::new()));
                    }
                }
                out.extend(group_cell_styles(*sheet, styles));
            }
            Patch::DeleteColumns { sheet, keys, prev } => {
                if prev.len() != keys.len() {
                    continue;
                }
                out.push(Patch::InsertColumns {
                    sheet: *sheet,
                    keys: keys.clone(),
                });
                for snap in prev {
                    let span = (snap.key.clone(), snap.key.clone());
                    for (props, at) in &snap.props {
                        out.push(Patch::SetColumnSpan {
                            sheet: *sheet,
                            span: span.clone(),
                            props: props.clone(),
                            ts: Some(*at),
                            prev: Vec::new(),
                        });
                    }
                }
                for snap in prev {
                    for (row, input, _) in &snap.cell_values {
                        out.push(Patch::SetCellValue {
                            sheet: *sheet,
                            at: CellTarget::Cell((row.clone(), snap.key.clone())),
                            value: Some(input.clone()),
                            ts: None,
                            prev: vec![None],
                        });
                    }
                }
                let mut styles = Vec::new();
                for snap in prev {
                    for (row, props, _) in &snap.cell_styles {
                        let at = (row.clone(), snap.key.clone());
                        styles.push((at, props.clone(), Vec::new()));
                    }
                }
                out.extend(group_cell_styles(*sheet, styles));
            }
            Patch::MoveRows {
                sheet,
                from,
                to,
                prev,
            } => {
                if prev.len() != from.len() {
                    continue; // came off the wire: no undo data
                }
                out.push(Patch::MoveRows {
                    sheet: *sheet,
                    from: from.clone(),
                    to: prev.iter().collect(),
                    // The forward destinations, so inverting the inverse moves them forward again.
                    prev: to.to_vec(),
                });
            }
            Patch::MoveColumns {
                sheet,
                from,
                to,
                prev,
            } => {
                if prev.len() != from.0.len() {
                    continue;
                }
                out.push(Patch::MoveColumns {
                    sheet: *sheet,
                    from: from.clone(),
                    to: prev.iter().collect(),
                    prev: to.to_vec(),
                });
            }
            Patch::AddSheet {
                id,
                name,
                position,
                content,
            } => out.push(Patch::DeleteSheet {
                sheet: *id,
                // The redo reuses the id, so references to the sheet resolve again.
                prev: Some(Box::new(SheetRestore {
                    name: name.clone(),
                    position: position.clone(),
                    content: content.clone(),
                })),
            }),
            Patch::DeleteSheet {
                sheet,
                prev: Some(restore),
            } => out.push(Patch::AddSheet {
                id: *sheet,
                name: restore.name.clone(),
                position: restore.position.clone(),
                content: restore.content.clone(),
            }),
            Patch::DeleteSheet { prev: None, .. } => {}
        }
    }
    out
}

/// One cell's style write: `(at, props, prev)`.
pub(crate) type StyleWrite = (StableCellAddress, Vec<Property>, Vec<Property>);

/// One cell's value write: `(at, value, prev)`.
pub(crate) type ValueWrite = (StableCellAddress, Option<CellInput>, Option<CellInput>);

/// Packs per-cell writes into targets: instead of writing each cell individually as
/// `(row * col, value) * N`, we group them into blocks `(rows * N, cols * M, values * M * N)`.
/// `K` is a grouping key.
fn pack_cells<K: Encode + Clone, P>(
    writes: impl IntoIterator<Item = (StableCellAddress, K, P)>,
) -> Vec<(K, CellTarget, Vec<P>)> {
    type Keys = SmallVec<[FractionalKey; 1]>;
    // The key, then each column with its rows and payloads, and where each column sits.
    type Column<P> = (FractionalKey, Keys, Vec<P>);
    type Group<K, P> = (K, Vec<Column<P>>, HashMap<FractionalKey, usize>);
    // Rows, columns, and each column's payloads.
    type Block<P> = (Keys, Keys, Vec<Vec<P>>);
    let mut buffer = bitcode::Buffer::new();
    let mut group_of: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut groups: Vec<Group<K, P>> = Vec::new();
    for ((row, col), key, payload) in writes {
        let bytes = buffer.encode(&key);
        let g = match group_of.get(bytes) {
            Some(&g) => g,
            None => {
                group_of.insert(bytes.to_vec(), groups.len());
                groups.push((key, Vec::new(), HashMap::new()));
                groups.len() - 1
            }
        };
        let (_, columns, column_of) = &mut groups[g];
        let c = *column_of.entry(col.clone()).or_insert_with(|| {
            columns.push((col, SmallVec::new(), Vec::new()));
            columns.len() - 1
        });
        columns[c].1.push(row);
        columns[c].2.push(payload);
    }
    let mut out = Vec::new();
    for (key, columns, _) in groups {
        // Few blocks per group: a scan beats hashing whole row lists.
        let mut blocks: Vec<Block<P>> = Vec::new();
        for (col, rows, payloads) in columns {
            match blocks.iter().position(|(r, ..)| *r == rows) {
                Some(b) => {
                    blocks[b].1.push(col);
                    blocks[b].2.push(payloads);
                }
                None => blocks.push((rows, smallvec![col], vec![payloads])),
            }
        }
        for (mut rows, mut cols, payloads) in blocks {
            // Payloads are filed per column; targets list rows outer, columns inner.
            let mut columns: Vec<_> = payloads.into_iter().map(Vec::into_iter).collect();
            let mut cells = Vec::with_capacity(rows.len() * cols.len());
            for _ in 0..rows.len() {
                cells.extend(columns.iter_mut().filter_map(Iterator::next));
            }
            let at = if rows.len() == 1 && cols.len() == 1 {
                CellTarget::Cell((rows.remove(0), cols.remove(0)))
            } else {
                CellTarget::Block(KeyList(rows), KeyList(cols))
            };
            out.push((key.clone(), at, cells));
        }
    }
    out
}

/// Group the individual cell styles together into patches using [CellTarget::Block].
pub(crate) fn group_cell_styles(id: SheetId, writes: Vec<StyleWrite>) -> Vec<Patch> {
    let writes = writes
        .into_iter()
        .map(|(at, props, prev)| (at, (props, prev), ()));
    pack_cells(writes)
        .into_iter()
        .map(|((props, prev), at, _)| Patch::SetCellStyle {
            sheet: id,
            at,
            props,
            ts: None,
            prev,
        })
        .collect()
}

/// Group cell values into patches using [CellTarget::Block], by the value written alone: each
/// patch keeps every cell's `prev`.
pub(crate) fn group_cell_values(id: SheetId, writes: Vec<ValueWrite>) -> Vec<Patch> {
    pack_cells(writes)
        .into_iter()
        .map(|(value, at, prev)| Patch::SetCellValue {
            sheet: id,
            at,
            value,
            ts: None,
            prev,
        })
        .collect()
}

/// One row's property write: `(row, props, prev)`.
pub(crate) type RowWrite = (FractionalKey, Vec<Property>, Vec<Property>);

/// Group row writes into patches by `(props, prev)`: groups in first-seen order, rows in write
/// order.
pub(crate) fn group_row_props(id: SheetId, writes: Vec<RowWrite>) -> Vec<Patch> {
    type Group = ((Vec<Property>, Vec<Property>), KeyList);
    // Property is not `Hash`, so groups are keyed by their bitcode bytes.
    let mut buffer = bitcode::Buffer::new();
    let mut group_of: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut groups: Vec<Group> = Vec::new();
    for (row, props, prev) in writes {
        let key = (props, prev);
        let bytes = buffer.encode(&key);
        match group_of.get(bytes) {
            Some(&g) => groups[g].1 .0.push(row),
            None => {
                group_of.insert(bytes.to_vec(), groups.len());
                groups.push((key, KeyList(smallvec![row])));
            }
        }
    }
    let patch = |((props, prev), rows): Group| Patch::SetRowProperty {
        sheet: id,
        rows,
        props,
        ts: None,
        prev,
    };
    groups.into_iter().map(patch).collect()
}

/// The cells a patch writes, fixed by its author: rows inserted later are not covered.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum CellTarget {
    /// A single cell: a bare [`StableCellAddress`] plus the variant tag on the wire.
    Cell(StableCellAddress),
    /// Every row × column combination of the two lists: `(rows, cols)`.
    Block(KeyList, KeyList),
}

impl CellTarget {
    /// Every cell named, rows outer and columns inner.
    pub fn cells(&self) -> impl Iterator<Item = StableCellAddress> + '_ {
        let (rows, cols): (&[FractionalKey], &[FractionalKey]) = match self {
            CellTarget::Cell((row, col)) => (std::slice::from_ref(row), std::slice::from_ref(col)),
            CellTarget::Block(rows, cols) => (&rows.0, &cols.0),
        };
        (rows.iter()).flat_map(move |r| cols.iter().map(move |c| (r.clone(), c.clone())))
    }

    /// Number of cells named.
    pub fn len(&self) -> usize {
        match self {
            CellTarget::Cell(_) => 1,
            CellTarget::Block(rows, cols) => rows.0.len() * cols.0.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum Patch {
    /// `value` written into every cell `at` names; `None` clears the contents. Each cell is still
    /// a single-register assignment.
    SetCellValue {
        sheet: SheetId,
        at: CellTarget,
        value: Option<CellInput>,

        /// `None` applies at the commit's stamp; `Some` replays at the given stamp — undo restores
        /// use it so they lose to concurrent newer edits.
        ts: Option<Timestamp>,

        /// What each cell held before, in `at.cells()` order. Undo data; empty from a peer.
        #[bitcode(skip)]
        prev: Vec<Option<CellInput>>,
    },
    /// The listed attributes of the own formatting of every cell `at` names.
    /// To clear single style property is to set it to default value.
    /// To clear entire style is to list all style properties with their default values.
    SetCellStyle {
        sheet: SheetId,
        at: CellTarget,
        props: Vec<Property>,

        /// See [`Patch::SetCellValue`]'s `ts`.
        ts: Option<Timestamp>,

        /// What each register in `props` held before, same order. Undo data; empty from a peer.
        #[bitcode(skip)]
        prev: Vec<Property>,
    },

    // ---- Rows ----
    InsertRows {
        sheet: SheetId,
        keys: KeyList,
    },
    DeleteRows {
        sheet: SheetId,
        keys: KeyList,

        #[bitcode(skip)]
        prev: Vec<RowSnapshot>,
    },
    /// Moves `from[i]` (source identity) to `to[i]` (destination key): two aligned lists, both
    /// minted by the author. Minting is session-dependent, so destinations travel in the patch:
    /// every replica applies the keys it is given rather than minting its own.
    MoveRows {
        sheet: SheetId,
        from: KeyList,
        to: KeyList,

        /// The key each element held before the move, aligned with `from` — what the inverse files
        /// it back to.
        #[bitcode(skip)]
        prev: Vec<FractionalKey>,
    },
    /// The listed properties of every row `rows` names. `Width` does not apply to a row and is
    /// ignored.
    SetRowProperty {
        sheet: SheetId,
        rows: KeyList,
        props: Vec<Property>,

        /// See [`Patch::SetCellValue`]'s `ts`.
        ts: Option<Timestamp>,

        /// What each register in `props` held before, same order. Undo data; empty from a peer.
        #[bitcode(skip)]
        prev: Vec<Property>,
    },

    // ---- Columns ----
    InsertColumns {
        sheet: SheetId,
        keys: KeyList,
    },
    DeleteColumns {
        sheet: SheetId,
        keys: KeyList,

        #[bitcode(skip)]
        prev: Vec<ColumnSnapshot>,
    },
    /// Aligned `from` / `to` lists — see [`Patch::MoveRows`].
    MoveColumns {
        sheet: SheetId,
        from: KeyList,
        to: KeyList,

        /// The key each element held before the move, aligned with `from` — what the inverse files
        /// it back to.
        #[bitcode(skip)]
        prev: Vec<FractionalKey>,
    },
    /// A property write over a column *span*, addressed by its corner keys — see
    /// [`ColSpan`](crate::collab::model::ColSpan) for what a span covers. A [`FractionalKey::NULL`] corner is an
    /// open end: `(NULL, k)` and `(k, NULL)` are half-open, and `(NULL, NULL)` is every column,
    /// including ones no replica has materialized yet — the register whole-sheet styling writes to,
    /// which ordinal code spells as a `(1, LAST_COLUMN)` record and stable-land cannot, having no
    /// "last" key.
    SetColumnSpan {
        sheet: SheetId,
        span: (FractionalKey, FractionalKey),
        props: Vec<Property>,

        /// See [`Patch::SetCellValue`]'s `ts`.
        ts: Option<Timestamp>,

        /// What each register in `props` held before, same order. Undo data; empty from a peer.
        #[bitcode(skip)]
        prev: Vec<Property>,
    },

    // ---- Sheets ----
    /// `content: None` creates a blank sheet. `Some(..)` covers both duplicating an existing sheet
    /// and undoing a [`Patch::DeleteSheet`] — in the latter case `id` is the deleted sheet's own
    /// id, so existing [`SheetId`] references resolve again.
    ///
    /// The content is captured on the authoring replica at commit time, never resolved at apply
    /// time. Resolving on apply would make the result depend on which concurrent edits to the source
    /// sheet a replica had already seen, and replicas would diverge.
    ///
    /// `position` is the sheet's place in the tab order.
    AddSheet {
        id: u32,
        name: String,
        position: FractionalKey,
        content: Option<Box<SheetContent>>,
    },
    DeleteSheet {
        sheet: SheetId,

        #[bitcode(skip)]
        prev: Option<Box<SheetRestore>>,
    },
    SetSheetProperty {
        sheet: SheetId,
        property: SheetProperty,

        /// Same discriminant as `property`, holding the value it replaced.
        #[bitcode(skip)]
        prev: Option<SheetProperty>,
    },

    // ---- Workbook ----
    SetWorkbookProperty {
        property: WorkbookProperty,

        /// Same discriminant as `property`, holding the value it replaced.
        #[bitcode(skip)]
        prev: Option<WorkbookProperty>,
    },

    SetDefinedName {
        id: DefinedNameId,
        property: DefinedNameProperty,

        #[bitcode(skip)]
        prev: Option<DefinedNameProperty>,
    },

    SetNamedStyle {
        id: NamedStyleId,
        property: NamedStyleProperty,

        #[bitcode(skip)]
        prev: Option<NamedStyleProperty>,
    },

    // ---- Conditional formatting ----
    // A rule is identified by the `FractionalKey` minted when it was created, and its priority is
    // its position in the worksheet's conditional formatting index. Reordering is therefore a move,
    // not a property write, and the `u32` priority together with the swap operation it required both
    // disappear.
    AddConditionalFormat {
        sheet: SheetId,
        key: FractionalKey,
        rule: Box<StableCfRule>,
        ranges: Vec<StableRange>,
    },
    DeleteConditionalFormat {
        sheet: SheetId,
        key: FractionalKey,

        #[bitcode(skip)]
        prev: Option<Box<ConditionalFormatState>>,
    },
    SetConditionalFormat {
        sheet: SheetId,
        key: FractionalKey,
        property: CfProperty,

        /// Same discriminant as `property`, holding the value it replaced.
        #[bitcode(skip)]
        prev: Option<CfProperty>,
    },

    /// Whether the cells `range` covers are merged.
    SetMergedRange {
        sheet: SheetId,
        range: StableRange,
        merged: bool,

        #[bitcode(skip)]
        prev: bool,
    },
    /// `comment: None` removes the comment on `at`.
    SetComment {
        sheet: SheetId,
        at: StableCellAddress,
        comment: Option<CommentBody>,

        #[bitcode(skip)]
        prev: Option<CommentBody>,
    },
    /// The link on a cell. Dynamic links (the ones `HYPERLINK` produces)
    /// are derived by evaluation and never written.
    SetCellLink {
        sheet: SheetId,
        at: StableCellAddress,
        link: Option<StableLink>,

        #[bitcode(skip)]
        prev: Option<StableLink>,
    },
}

impl Patch {
    /// The sheet this writes *into*, if any. Workbook-scoped patches answer `None`, and so do
    /// [`Patch::AddSheet`]/[`Patch::DeleteSheet`], which manage sheet existence rather than obey it.
    pub(crate) fn target_sheet(&self) -> Option<SheetId> {
        match self {
            Patch::SetCellValue { sheet, .. }
            | Patch::SetCellStyle { sheet, .. }
            | Patch::InsertRows { sheet, .. }
            | Patch::DeleteRows { sheet, .. }
            | Patch::MoveRows { sheet, .. }
            | Patch::SetRowProperty { sheet, .. }
            | Patch::InsertColumns { sheet, .. }
            | Patch::DeleteColumns { sheet, .. }
            | Patch::MoveColumns { sheet, .. }
            | Patch::SetColumnSpan { sheet, .. }
            | Patch::SetSheetProperty { sheet, .. }
            | Patch::AddConditionalFormat { sheet, .. }
            | Patch::DeleteConditionalFormat { sheet, .. }
            | Patch::SetConditionalFormat { sheet, .. }
            | Patch::SetMergedRange { sheet, .. }
            | Patch::SetComment { sheet, .. }
            | Patch::SetCellLink { sheet, .. } => Some(*sheet),
            // `SetDefinedName`'s scope is a name scope, not a place a write lands.
            Patch::AddSheet { .. }
            | Patch::DeleteSheet { .. }
            | Patch::SetWorkbookProperty { .. }
            | Patch::SetDefinedName { .. }
            | Patch::SetNamedStyle { .. } => None,
        }
    }
}

/// A property of a row, a column span or a cell.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum Property {
    Height(f64),
    Width(f64),
    Hidden(bool),
    NumFmt(String),
    QuotePrefix(bool),
    FontBold(bool),
    FontItalic(bool),
    FontUnderline(bool),
    FontStrike(bool),
    FontSize(i32),
    FontColor(Color),
    FontName(String),
    FontFamily(i32),
    FontScheme(FontScheme),
    FillColor(Color),
    BorderLeft(Option<BorderItem>),
    BorderRight(Option<BorderItem>),
    BorderTop(Option<BorderItem>),
    BorderBottom(Option<BorderItem>),
    BorderDiagonal(Option<BorderItem>),
    DiagonalUp(bool),
    DiagonalDown(bool),
    AlignHorizontal(HorizontalAlignment),
    AlignVertical(VerticalAlignment),
    WrapText(bool),
    /// The named style a cell is parented to. Not part of style properties.
    StyleRef(Option<NamedStyleId>),
}

/// The register a [`Property`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum PropKind {
    Height,
    Width,
    Hidden,
    NumFmt,
    QuotePrefix,
    FontBold,
    FontItalic,
    FontUnderline,
    FontStrike,
    FontSize,
    FontColor,
    FontName,
    FontFamily,
    FontScheme,
    FillColor,
    BorderLeft,
    BorderRight,
    BorderTop,
    BorderBottom,
    BorderDiagonal,
    DiagonalUp,
    DiagonalDown,
    AlignHorizontal,
    AlignVertical,
    WrapText,
    StyleRef,
}

impl PropKind {
    #[inline]
    pub fn rank(self) -> u8 {
        self as u8
    }
}

/// A formatting category a named style may include (Excel's "Style Includes").
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StyleCategory {
    NumberFormat,
    Font,
    Fill,
    Border,
    Alignment,
}

impl StyleCategory {
    pub const ALL: [StyleCategory; 5] = [
        StyleCategory::NumberFormat,
        StyleCategory::Font,
        StyleCategory::Fill,
        StyleCategory::Border,
        StyleCategory::Alignment,
    ];

    /// Whether a style with these `includes` carries this category.
    pub fn included(self, includes: &StyleIncludes) -> bool {
        match self {
            StyleCategory::NumberFormat => includes.number_format,
            StyleCategory::Font => includes.font,
            StyleCategory::Fill => includes.fill,
            StyleCategory::Border => includes.border,
            StyleCategory::Alignment => includes.alignment,
        }
    }

    /// Marks this category in `includes`.
    pub fn mark(self, includes: &mut StyleIncludes) {
        match self {
            StyleCategory::NumberFormat => includes.number_format = true,
            StyleCategory::Font => includes.font = true,
            StyleCategory::Fill => includes.fill = true,
            StyleCategory::Border => includes.border = true,
            StyleCategory::Alignment => includes.alignment = true,
        }
    }

    /// Copies this category of `from` into `into`.
    pub fn copy(self, from: &Style, into: &mut Style) {
        match self {
            StyleCategory::NumberFormat => into.num_fmt = from.num_fmt.clone(),
            StyleCategory::Font => into.font = from.font.clone(),
            StyleCategory::Fill => into.fill = from.fill.clone(),
            StyleCategory::Border => into.border = from.border.clone(),
            StyleCategory::Alignment => into.alignment = from.alignment.clone(),
        }
    }
}

impl PropKind {
    /// Every kind.
    pub const ALL: [PropKind; 26] = [
        PropKind::Height,
        PropKind::Width,
        PropKind::Hidden,
        PropKind::NumFmt,
        PropKind::QuotePrefix,
        PropKind::FontBold,
        PropKind::FontItalic,
        PropKind::FontUnderline,
        PropKind::FontStrike,
        PropKind::FontSize,
        PropKind::FontColor,
        PropKind::FontName,
        PropKind::FontFamily,
        PropKind::FontScheme,
        PropKind::FillColor,
        PropKind::BorderLeft,
        PropKind::BorderRight,
        PropKind::BorderTop,
        PropKind::BorderBottom,
        PropKind::BorderDiagonal,
        PropKind::DiagonalUp,
        PropKind::DiagonalDown,
        PropKind::AlignHorizontal,
        PropKind::AlignVertical,
        PropKind::WrapText,
        PropKind::StyleRef,
    ];

    /// The formatting kinds: what a [`Style`] holds.
    pub const STYLE: [PropKind; 22] = [
        PropKind::NumFmt,
        PropKind::QuotePrefix,
        PropKind::FontBold,
        PropKind::FontItalic,
        PropKind::FontUnderline,
        PropKind::FontStrike,
        PropKind::FontSize,
        PropKind::FontColor,
        PropKind::FontName,
        PropKind::FontFamily,
        PropKind::FontScheme,
        PropKind::FillColor,
        PropKind::BorderLeft,
        PropKind::BorderRight,
        PropKind::BorderTop,
        PropKind::BorderBottom,
        PropKind::BorderDiagonal,
        PropKind::DiagonalUp,
        PropKind::DiagonalDown,
        PropKind::AlignHorizontal,
        PropKind::AlignVertical,
        PropKind::WrapText,
    ];

    /// The named-style category this kind belongs to. Doesn't include inherited styles.
    pub fn category(self) -> Option<StyleCategory> {
        Some(match self {
            PropKind::NumFmt => StyleCategory::NumberFormat,
            PropKind::FontBold
            | PropKind::FontItalic
            | PropKind::FontUnderline
            | PropKind::FontStrike
            | PropKind::FontSize
            | PropKind::FontColor
            | PropKind::FontName
            | PropKind::FontFamily
            | PropKind::FontScheme => StyleCategory::Font,
            PropKind::FillColor => StyleCategory::Fill,
            PropKind::BorderLeft
            | PropKind::BorderRight
            | PropKind::BorderTop
            | PropKind::BorderBottom
            | PropKind::BorderDiagonal
            | PropKind::DiagonalUp
            | PropKind::DiagonalDown => StyleCategory::Border,
            PropKind::AlignHorizontal | PropKind::AlignVertical | PropKind::WrapText => {
                StyleCategory::Alignment
            }
            PropKind::Height
            | PropKind::Width
            | PropKind::Hidden
            | PropKind::QuotePrefix
            | PropKind::StyleRef => return None,
        })
    }
}

impl Property {
    pub fn kind(&self) -> PropKind {
        match self {
            Property::Height(_) => PropKind::Height,
            Property::Width(_) => PropKind::Width,
            Property::Hidden(_) => PropKind::Hidden,
            Property::NumFmt(_) => PropKind::NumFmt,
            Property::QuotePrefix(_) => PropKind::QuotePrefix,
            Property::FontBold(_) => PropKind::FontBold,
            Property::FontItalic(_) => PropKind::FontItalic,
            Property::FontUnderline(_) => PropKind::FontUnderline,
            Property::FontStrike(_) => PropKind::FontStrike,
            Property::FontSize(_) => PropKind::FontSize,
            Property::FontColor(_) => PropKind::FontColor,
            Property::FontName(_) => PropKind::FontName,
            Property::FontFamily(_) => PropKind::FontFamily,
            Property::FontScheme(_) => PropKind::FontScheme,
            Property::FillColor(_) => PropKind::FillColor,
            Property::BorderLeft(_) => PropKind::BorderLeft,
            Property::BorderRight(_) => PropKind::BorderRight,
            Property::BorderTop(_) => PropKind::BorderTop,
            Property::BorderBottom(_) => PropKind::BorderBottom,
            Property::BorderDiagonal(_) => PropKind::BorderDiagonal,
            Property::DiagonalUp(_) => PropKind::DiagonalUp,
            Property::DiagonalDown(_) => PropKind::DiagonalDown,
            Property::AlignHorizontal(_) => PropKind::AlignHorizontal,
            Property::AlignVertical(_) => PropKind::AlignVertical,
            Property::WrapText(_) => PropKind::WrapText,
            Property::StyleRef(_) => PropKind::StyleRef,
        }
    }

    pub fn read(style: &Style, kind: PropKind) -> Option<Property> {
        let alignment = style.alignment.clone().unwrap_or_default();
        Some(match kind {
            PropKind::Height | PropKind::Width | PropKind::Hidden | PropKind::StyleRef => {
                return None
            }
            PropKind::NumFmt => Property::NumFmt(style.num_fmt.clone()),
            PropKind::QuotePrefix => Property::QuotePrefix(style.quote_prefix),
            PropKind::FontBold => Property::FontBold(style.font.b),
            PropKind::FontItalic => Property::FontItalic(style.font.i),
            PropKind::FontUnderline => Property::FontUnderline(style.font.u),
            PropKind::FontStrike => Property::FontStrike(style.font.strike),
            PropKind::FontSize => Property::FontSize(style.font.sz),
            PropKind::FontColor => Property::FontColor(style.font.color.clone()),
            PropKind::FontName => Property::FontName(style.font.name.clone()),
            PropKind::FontFamily => Property::FontFamily(style.font.family),
            PropKind::FontScheme => Property::FontScheme(style.font.scheme.clone()),
            PropKind::FillColor => Property::FillColor(style.fill.color.clone()),
            PropKind::BorderLeft => Property::BorderLeft(style.border.left.clone()),
            PropKind::BorderRight => Property::BorderRight(style.border.right.clone()),
            PropKind::BorderTop => Property::BorderTop(style.border.top.clone()),
            PropKind::BorderBottom => Property::BorderBottom(style.border.bottom.clone()),
            PropKind::BorderDiagonal => Property::BorderDiagonal(style.border.diagonal.clone()),
            PropKind::DiagonalUp => Property::DiagonalUp(style.border.diagonal_up),
            PropKind::DiagonalDown => Property::DiagonalDown(style.border.diagonal_down),
            PropKind::AlignHorizontal => Property::AlignHorizontal(alignment.horizontal.clone()),
            PropKind::AlignVertical => Property::AlignVertical(alignment.vertical.clone()),
            PropKind::WrapText => Property::WrapText(alignment.wrap_text),
        })
    }

    /// Writes a formatting value into `style`.
    pub fn write_into(&self, style: &mut Style) {
        match self {
            Property::Height(_)
            | Property::Width(_)
            | Property::Hidden(_)
            | Property::StyleRef(_) => {}
            Property::NumFmt(v) => style.num_fmt = v.clone(),
            Property::QuotePrefix(v) => style.quote_prefix = *v,
            Property::FontBold(v) => style.font.b = *v,
            Property::FontItalic(v) => style.font.i = *v,
            Property::FontUnderline(v) => style.font.u = *v,
            Property::FontStrike(v) => style.font.strike = *v,
            Property::FontSize(v) => style.font.sz = *v,
            Property::FontColor(v) => style.font.color = v.clone(),
            Property::FontName(v) => style.font.name = v.clone(),
            Property::FontFamily(v) => style.font.family = *v,
            Property::FontScheme(v) => style.font.scheme = v.clone(),
            Property::FillColor(v) => style.fill.color = v.clone(),
            Property::BorderLeft(v) => style.border.left = v.clone(),
            Property::BorderRight(v) => style.border.right = v.clone(),
            Property::BorderTop(v) => style.border.top = v.clone(),
            Property::BorderBottom(v) => style.border.bottom = v.clone(),
            Property::BorderDiagonal(v) => style.border.diagonal = v.clone(),
            Property::DiagonalUp(v) => style.border.diagonal_up = *v,
            Property::DiagonalDown(v) => style.border.diagonal_down = *v,
            Property::AlignHorizontal(v) => {
                style
                    .alignment
                    .get_or_insert_with(Default::default)
                    .horizontal = v.clone()
            }
            Property::AlignVertical(v) => {
                style
                    .alignment
                    .get_or_insert_with(Default::default)
                    .vertical = v.clone()
            }
            Property::WrapText(v) => {
                style
                    .alignment
                    .get_or_insert_with(Default::default)
                    .wrap_text = *v
            }
        }
    }

    /// Every formatting attribute of `style`, in [`PropKind::STYLE`] order.
    pub fn all(style: &Style) -> Vec<Property> {
        PropKind::STYLE
            .into_iter()
            .filter_map(|kind| Property::read(style, kind))
            .collect()
    }

    /// `(new, old)` split into two lists, for every formatting attribute
    /// (and only for formatting attributes) where they differ.
    pub fn diff(old: &Style, new: &Style) -> (Vec<Property>, Vec<Property>) {
        let mut props = Vec::new();
        let mut prev = Vec::new();
        for kind in PropKind::STYLE {
            let (Some(before), Some(after)) =
                (Property::read(old, kind), Property::read(new, kind))
            else {
                continue;
            };
            if before != after {
                props.push(after);
                prev.push(before);
            }
        }
        (props, prev)
    }
}

/// A property of a single worksheet. Each variant is a distinct register.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum SheetProperty {
    Name(String),
    Color(Color),
    State(SheetState),
    ShowGridLines(bool),
    FrozenRows(i32),
    FrozenColumns(i32),
    /// Where the sheet sits in the tab order. Moving a sheet is a write to this register.
    Position(FractionalKey),
}

/// The register a [`SheetProperty`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum SheetPropKind {
    Name,
    Color,
    State,
    ShowGridLines,
    FrozenRows,
    FrozenColumns,
    Position,
}

impl SheetProperty {
    pub fn kind(&self) -> SheetPropKind {
        match self {
            SheetProperty::Name(_) => SheetPropKind::Name,
            SheetProperty::Color(_) => SheetPropKind::Color,
            SheetProperty::State(_) => SheetPropKind::State,
            SheetProperty::ShowGridLines(_) => SheetPropKind::ShowGridLines,
            SheetProperty::FrozenRows(_) => SheetPropKind::FrozenRows,
            SheetProperty::FrozenColumns(_) => SheetPropKind::FrozenColumns,
            SheetProperty::Position(_) => SheetPropKind::Position,
        }
    }
}

/// A workbook-global property. Each variant is a distinct register.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum WorkbookProperty {
    Theme(Box<Theme>),
    Locale(String),
    Timezone(String),
    Name(String),
}

/// The register a [`WorkbookProperty`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum WorkbookPropKind {
    Theme,
    Locale,
    Timezone,
    Name,
}

impl WorkbookProperty {
    pub fn kind(&self) -> WorkbookPropKind {
        match self {
            WorkbookProperty::Theme(_) => WorkbookPropKind::Theme,
            WorkbookProperty::Locale(_) => WorkbookPropKind::Locale,
            WorkbookProperty::Timezone(_) => WorkbookPropKind::Timezone,
            WorkbookProperty::Name(_) => WorkbookPropKind::Name,
        }
    }
}

/// A property of a single conditional formatting rule. Each variant is a distinct register.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum CfProperty {
    Rule(Box<StableCfRule>),
    Ranges(Vec<StableRange>),
    /// Where the rule sits among the sheet's rules, which is what its priority *is*. A rule with
    /// no position written sorts by its own identity key.
    Priority(FractionalKey),
}

/// The register a [`CfProperty`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum CfPropKind {
    Rule,
    Ranges,
    Priority,
}

impl CfProperty {
    pub fn kind(&self) -> CfPropKind {
        match self {
            CfProperty::Rule(_) => CfPropKind::Rule,
            CfProperty::Ranges(_) => CfPropKind::Ranges,
            CfProperty::Priority(_) => CfPropKind::Priority,
        }
    }
}

/// A named cell style, carried by value rather than as an `xf_id` index into
/// `Styles.cell_style_xfs`, which is assigned per replica. `builtin_id` is an OOXML constant and is
/// safe to replicate as-is.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct NamedStyle {
    pub style: Style,
    pub builtin_id: i32,
    /// The categories the style carries — what a cell parented to it inherits.
    pub includes: StyleIncludes,
}

/// A property of a named style. Each variant is a distinct register.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum NamedStyleProperty {
    /// What the author called it. The name shown in the style table is derived from this and
    /// repaired for collisions, exactly as a sheet's is.
    Name(String),
    /// `None` deletes the style. Its name register survives, so an undo can revive it.
    Definition(Option<Box<NamedStyle>>),
}

/// The register a [`NamedStyleProperty`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum NamedStylePropKind {
    Name,
    Definition,
}

impl NamedStyleProperty {
    pub fn kind(&self) -> NamedStylePropKind {
        match self {
            NamedStyleProperty::Name(_) => NamedStylePropKind::Name,
            NamedStyleProperty::Definition(_) => NamedStylePropKind::Definition,
        }
    }
}

/// A property of a defined name. Each variant is a distinct register, so a concurrent rename and
/// redefinition of the same name both survive.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum DefinedNameProperty {
    /// Where the name lives and what the author called it. A scope move is address-shaped like a
    /// rename, so both ride one register. The name shown is derived from this and repaired for
    /// collisions, exactly as a sheet's is.
    Name((Option<SheetId>, String)),
    /// `None` deletes the name. Its address register survives, so an undo can revive it.
    Definition(Option<DefinedNameBody>),
}

/// What a defined name is defined as: the bound stream, and whether the author wrote the leading
/// `=` that upstream keeps in the text it stores and shows back through `get_defined_name_list`.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct DefinedNameBody {
    pub formula: StableFormula,
    pub equals: bool,
}

/// The register a [`DefinedNameProperty`] writes to, without its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Encode, Decode)]
pub enum DefinedNamePropKind {
    Name,
    Definition,
}

impl DefinedNameProperty {
    pub fn kind(&self) -> DefinedNamePropKind {
        match self {
            DefinedNameProperty::Name(_) => DefinedNamePropKind::Name,
            DefinedNameProperty::Definition(_) => DefinedNamePropKind::Definition,
        }
    }
}

/// A conditional formatting rule as it travels: a replica-local `dxf_id` and a replica-local A1
/// formula string both mean nothing to a peer, so the format rides by value and each formula slot
/// rides as a bound stream. The rule's own strings and `dxf_id` are derived on apply.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct StableCfRule {
    /// The rule with every formula slot blanked and `dxf_id` zeroed.
    pub shape: CfRule,
    /// One entry per formula slot, in [`CfRule::formulas_mut`] order.
    pub formulas: Vec<DefinedNameBody>,
    pub dxf: Option<Dxf>,
}

/// A conditional formatting rule, together with where it sits among the sheet's rules — which is
/// what its priority is.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct ConditionalFormatState {
    pub rule: StableCfRule,
    pub ranges: Vec<StableRange>,
    /// The rule's position register, when one was ever written for it.
    pub position: Option<FractionalKey>,
}

/// Everything a [`Patch::DeleteSheet`] removed, as the [`Patch::AddSheet`] that puts it back.
/// Local-only undo data.
#[derive(Clone, Debug, PartialEq)]
pub struct SheetRestore {
    pub name: String,
    pub position: FractionalKey,
    pub content: Option<Box<SheetContent>>,
}

/// How a seeded sheet gets its row and column indexes.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum SheetIndexSeed {
    /// An import: virtual keys `1..=n` per axis; the content's own keys fill in the rest.
    Extent { rows: u32, columns: u32 },
    /// A copy or restore: the source indexes as `FractionalIndex::encode` bytes.
    Encoded { rows: Vec<u8>, columns: Vec<u8> },
}

/// A complete worksheet payload, used to seed [`Patch::AddSheet`] and to restore a
/// [`Patch::DeleteSheet`]. The sheet's name is carried by `AddSheet` itself and so is absent here.
///
/// Cells are addressed by ordinal within the seed's own index and point into the payload's own
/// tables; every other field is index-free — see the module documentation.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct SheetContent {
    pub state: SheetState,
    pub color: Color,
    pub show_grid_lines: bool,
    pub frozen_rows: i32,
    pub frozen_columns: i32,
    pub index: SheetIndexSeed,
    /// Ordered by [`FractionalKey`].
    pub rows: Vec<(FractionalKey, RowState)>,
    /// Column spans, addressed by corner keys; a [`FractionalKey::NULL`] corner is an open end, so
    /// `(NULL, NULL)` is the whole-sheet span.
    pub columns: Vec<((FractionalKey, FractionalKey), ColState)>,
    /// Ordered by `(row, column)`.
    pub cells: Vec<SeedCell>,
    /// The distinct cell styles, in first-use order.
    pub styles: Vec<Style>,
    /// The distinct texts, in first-use order.
    pub strings: Vec<String>,
    /// The named style each parented cell points at, with the categories the cell owns rather
    /// than inherits (its overrides), ordered by address.
    pub cell_parents: Vec<(StableCellAddress, NamedStyleId, StyleIncludes)>,
    pub merge_cells: Vec<StableRange>,
    pub comments: Vec<(StableCellAddress, CommentBody)>,
    pub links: Vec<(StableCellAddress, StableLink)>,
    /// Ordered by the [`FractionalKey`] that is each rule's identity.
    pub conditional_formatting: Vec<(FractionalKey, ConditionalFormatState)>,
}

#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct SeedCell {
    pub row: u32,
    pub column: u32,
    /// `None` for a styled empty cell.
    pub value: Option<SeedValue>,
    /// Index into [`SheetContent::styles`]; `None` when the cell has no style of its own.
    pub style: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum SeedValue {
    Number(f64),
    Boolean(bool),
    Error(Error),
    /// Index into [`SheetContent::strings`].
    Text(u32),
    Formula(Box<CellInput>),
}

#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct RowState {
    pub height: f64,
    pub hidden: bool,
    pub style: Option<Box<Style>>,
    pub custom_height: bool,
    pub custom_format: bool,
}

impl Default for RowState {
    fn default() -> Self {
        RowState {
            height: DEFAULT_ROW_HEIGHT / ROW_HEIGHT_FACTOR,
            hidden: false,
            style: None,
            custom_height: false,
            custom_format: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub struct ColState {
    pub width: f64,
    pub hidden: bool,
    pub style: Option<Box<Style>>,
    pub custom_width: bool,
}

impl Default for ColState {
    fn default() -> Self {
        ColState {
            width: DEFAULT_COLUMN_WIDTH / COLUMN_WIDTH_FACTOR,
            hidden: false,
            style: None,
            custom_width: false,
        }
    }
}

/// Everything a [`Patch::DeleteRows`] removed, so that undo can put it back. Local-only undo data.
/// Each entry carries the stamp of the write it captured.
#[derive(Clone, Debug, PartialEq)]
pub struct RowSnapshot {
    pub key: FractionalKey,
    pub state: RowState,
    /// The row's own properties, grouped by the stamp they were written at.
    pub props: Vec<(Vec<Property>, Timestamp)>,
    /// Keyed by column.
    pub cell_values: Vec<(FractionalKey, CellInput, Timestamp)>,
    /// Keyed by column, grouped by stamp as [`RowSnapshot::props`] is.
    pub cell_styles: Vec<(FractionalKey, Vec<Property>, Timestamp)>,
}

/// Everything a [`Patch::DeleteColumns`] removed, so that undo can put it back. Local-only undo
/// data.
#[derive(Clone, Debug, PartialEq)]
pub struct ColumnSnapshot {
    pub key: FractionalKey,
    pub state: ColState,
    /// The column's own properties, grouped by the stamp they were written at.
    pub props: Vec<(Vec<Property>, Timestamp)>,
    /// Keyed by row.
    pub cell_values: Vec<(FractionalKey, CellInput, Timestamp)>,
    /// Keyed by row, grouped by stamp as [`ColumnSnapshot::props`] is.
    pub cell_styles: Vec<(FractionalKey, Vec<Property>, Timestamp)>,
}

/// The contents of a cell as authored, never as evaluated.
///
/// Literals are carried already parsed rather than as the text the user typed: parsing depends on
/// the workbook locale, which is itself a replicated register, so re-parsing on each replica could
/// resolve differently. Formulas are carried in the internal (English) form for the same reason.
///
/// Evaluated results — [`FormulaValue`](crate::types::FormulaValue), spill values and spill cells —
/// are derived state. They are recomputed locally and never replicated.
#[derive(Clone, Debug, PartialEq, Encode, Decode)]
pub enum CellInput {
    Number(f64),
    Boolean(bool),
    Text(String),
    Error(Error),
    Formula(StableFormula),
    Array(StableFormula),
    /// A CSE (legacy) array anchor. Its extent is declared by the author rather than computed, so
    /// it travels with the formula; the covered cells are derived like a dynamic spill.
    Cse {
        formula: StableFormula,
        width: i32,
        height: i32,
    },
}

#[cfg(test)]
mod test {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
    use super::*;
    use crate::collab::formula::{StableAxisRef, StableRef, StableSheetRef};
    use crate::collab::hlc::Hlc;

    /// A formula with one slot of each kind: these tests are about the wire format, not about what
    /// a formula says.
    fn formula() -> StableFormula {
        let axis = |byte| StableAxisRef {
            key: key(byte),
            absolute: false,
        };
        StableFormula {
            text: "R[0]C[0]+SUM(Data!R[1]C[0]:R[2]C[0])+tax+Nope!R1C1".to_string(),
            refs: vec![
                StableRef::Cell {
                    sheet: StableSheetRef::Current,
                    row: axis(1),
                    col: axis(3),
                },
                StableRef::Range {
                    sheet: StableSheetRef::Sheet(7),
                    row1: axis(1),
                    col1: axis(3),
                    row2: axis(2),
                    col2: axis(3),
                },
                StableRef::Name(3),
                StableRef::Unresolved("Nope".to_string()),
            ],
        }
    }

    fn key(byte: u8) -> FractionalKey {
        FractionalKey::from([byte, 0, 0, 0, 0].as_slice())
    }

    fn range() -> StableRange {
        StableRange {
            rows: Some((key(1), key(2))),
            cols: Some((key(3), FractionalKey::NULL)),
        }
    }

    fn comment() -> CommentBody {
        CommentBody {
            text: "note".to_string(),
            author_name: "me".to_string(),
            author_id: None,
        }
    }

    fn row_state() -> RowState {
        RowState {
            height: 20.0,
            hidden: false,
            style: Some(Box::default()),
            custom_height: true,
            custom_format: false,
        }
    }

    fn col_state() -> ColState {
        ColState {
            width: 40.0,
            hidden: true,
            style: None,
            custom_width: true,
        }
    }

    fn cf_rule() -> StableCfRule {
        StableCfRule {
            shape: CfRule::Formula {
                formula: String::new(),
                dxf_id: 0,
                stop_if_true: false,
            },
            formulas: vec![DefinedNameBody {
                formula: formula(),
                equals: false,
            }],
            dxf: Some(Dxf::default()),
        }
    }

    fn link() -> StableLink {
        StableLink::External {
            target: "https://ironcalc.com".to_string(),
            tooltip: None,
        }
    }

    fn content() -> SheetContent {
        SheetContent {
            state: SheetState::Visible,
            color: Color::Rgb("#112233".to_string()),
            show_grid_lines: false,
            frozen_rows: 1,
            frozen_columns: 2,
            index: SheetIndexSeed::Extent {
                rows: 3,
                columns: 4,
            },
            rows: vec![(key(1), row_state())],
            columns: vec![((key(3), key(4)), col_state())],
            cells: vec![SeedCell {
                row: 1,
                column: 3,
                value: Some(SeedValue::Number(3.5)),
                style: Some(0),
            }],
            styles: vec![Style::default()],
            strings: vec![],
            cell_parents: vec![((key(1), key(3)), 42, StyleIncludes::default())],
            merge_cells: vec![range()],
            comments: vec![((key(1), key(3)), comment())],
            links: vec![((key(1), key(3)), link())],
            conditional_formatting: vec![(
                key(9),
                ConditionalFormatState {
                    rule: cf_rule(),
                    ranges: vec![range()],
                    position: Some(key(10)),
                },
            )],
        }
    }

    /// One of every variant, with every `prev` left at its default so the round trip is an equality.
    fn every_variant() -> Vec<Patch> {
        vec![
            Patch::SetCellValue {
                sheet: 7,
                at: CellTarget::Cell((key(1), key(3))),
                value: Some(CellInput::Text("hi".to_string())),
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetCellValue {
                sheet: 7,
                at: CellTarget::Cell((key(1), key(3))),
                value: Some(CellInput::Array(formula())),
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetCellValue {
                sheet: 7,
                at: CellTarget::Cell((key(1), key(3))),
                value: Some(CellInput::Cse {
                    formula: formula(),
                    width: 2,
                    height: 3,
                }),
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetCellValue {
                sheet: 7,
                at: CellTarget::Block(
                    KeyList(smallvec![key(1), key(2)]),
                    KeyList(smallvec![key(3)]),
                ),
                value: None,
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetCellStyle {
                sheet: 7,
                at: CellTarget::Cell((key(1), key(3))),
                props: vec![Property::FontBold(true), Property::StyleRef(Some(42))],
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetCellStyle {
                sheet: 7,
                at: CellTarget::Block(
                    KeyList(smallvec![key(1), key(2)]),
                    KeyList(smallvec![key(3)]),
                ),
                props: vec![Property::FontBold(true)],
                ts: None,
                prev: Vec::new(),
            },
            Patch::InsertRows {
                sheet: 7,
                keys: KeyList(smallvec![key(1), key(2)]),
            },
            Patch::DeleteRows {
                sheet: 7,
                keys: KeyList(smallvec![key(2)]),
                prev: Vec::new(),
            },
            Patch::MoveRows {
                sheet: 7,
                from: KeyList(smallvec![key(1), key(2)]),
                to: KeyList(smallvec![key(5), key(6)]),
                prev: vec![],
            },
            Patch::SetRowProperty {
                sheet: 7,
                rows: KeyList(smallvec![key(1)]),
                props: vec![Property::Height(33.0)],
                // A restore's stamp travels: it is not `#[bitcode(skip)]` undo data.
                ts: Some(Timestamp::new(Hlc::new(42), 3)),
                prev: Vec::new(),
            },
            Patch::InsertColumns {
                sheet: 7,
                keys: KeyList(smallvec![key(3)]),
            },
            Patch::DeleteColumns {
                sheet: 7,
                keys: KeyList(smallvec![key(4)]),
                prev: Vec::new(),
            },
            Patch::MoveColumns {
                sheet: 7,
                from: KeyList(smallvec![key(3)]),
                to: KeyList(smallvec![key(6)]),
                prev: vec![],
            },
            Patch::SetColumnSpan {
                sheet: 7,
                span: (FractionalKey::NULL, FractionalKey::NULL),
                props: vec![Property::Width(77.0)],
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetRowProperty {
                sheet: 7,
                rows: KeyList(smallvec![key(1), key(2)]),
                props: vec![Property::NumFmt("0.00".to_string())],
                ts: None,
                prev: Vec::new(),
            },
            Patch::SetColumnSpan {
                sheet: 7,
                span: (key(3), key(4)),
                props: Property::all(&Style::default()),
                ts: None,
                prev: Vec::new(),
            },
            Patch::AddSheet {
                id: 7,
                name: "Sheet1".to_string(),
                position: key(1),
                content: Some(Box::new(content())),
            },
            Patch::DeleteSheet {
                sheet: 7,
                prev: None,
            },
            Patch::SetSheetProperty {
                sheet: 7,
                property: SheetProperty::Position(key(2)),
                prev: None,
            },
            Patch::SetWorkbookProperty {
                property: WorkbookProperty::Theme(Box::default()),
                prev: None,
            },
            Patch::SetDefinedName {
                id: 11,
                property: DefinedNameProperty::Name((Some(7), "total".to_string())),
                prev: None,
            },
            Patch::SetDefinedName {
                id: 11,
                property: DefinedNameProperty::Definition(Some(DefinedNameBody {
                    formula: formula(),
                    equals: false,
                })),
                prev: None,
            },
            Patch::SetNamedStyle {
                id: 42,
                property: NamedStyleProperty::Definition(Some(Box::new(NamedStyle {
                    style: Style::default(),
                    builtin_id: 26,
                    includes: StyleIncludes {
                        font: false,
                        ..Default::default()
                    },
                }))),
                prev: None,
            },
            Patch::SetNamedStyle {
                id: 42,
                property: NamedStyleProperty::Name("Good".to_string()),
                prev: None,
            },
            Patch::AddConditionalFormat {
                sheet: 7,
                key: key(9),
                rule: Box::new(cf_rule()),
                ranges: vec![range()],
            },
            Patch::DeleteConditionalFormat {
                sheet: 7,
                key: key(9),
                prev: None,
            },
            Patch::SetConditionalFormat {
                sheet: 7,
                key: key(9),
                property: CfProperty::Ranges(vec![range()]),
                prev: None,
            },
            Patch::SetMergedRange {
                sheet: 7,
                range: range(),
                merged: true,
                prev: false,
            },
            Patch::SetComment {
                sheet: 7,
                at: (key(1), key(3)),
                comment: Some(comment()),
                prev: None,
            },
            Patch::SetCellLink {
                sheet: 7,
                at: (key(1), key(3)),
                link: Some(link()),
                prev: None,
            },
            Patch::SetCellLink {
                sheet: 7,
                at: (key(1), key(3)),
                link: Some(StableLink::Internal {
                    location: formula(),
                    tooltip: Some("go".to_string()),
                }),
                prev: None,
            },
        ]
    }

    #[test]
    fn invert_keeps_virtual_keys() {
        use crate::collab::fractional_index::virtual_key;

        // non-virtual key creator
        let session = |byte: u8| FractionalKey::from([0, 0, byte, 0, 0, 0, 1].as_slice());
        // returns keys of columns and rows to be deleted by undo
        let deleted = |patches: &[Patch]| -> Vec<Vec<FractionalKey>> {
            invert_patches(patches)
                .into_iter()
                .map(|patch| match patch {
                    Patch::DeleteRows { keys, prev, .. } => {
                        assert_eq!(prev.len(), keys.0.len());
                        keys.to_vec()
                    }
                    Patch::DeleteColumns { keys, prev, .. } => {
                        assert_eq!(prev.len(), keys.0.len());
                        keys.to_vec()
                    }
                    other => panic!("wrong variant: {other:?}"),
                })
                .collect()
        };
        let insert = |keys: Vec<FractionalKey>| {
            let keys = KeyList(keys.into());
            [
                Patch::InsertRows {
                    sheet: 7,
                    keys: keys.clone(),
                },
                Patch::InsertColumns { sheet: 7, keys },
            ]
        };

        // session produces non-virtual keys
        assert!(virtual_ordinal(&session(3)).is_none());
        // undo over virtual keys returns no action
        assert!(deleted(&insert(vec![virtual_key(1), virtual_key(2)])).is_empty());
        // non-virtual keys can be undone
        assert_eq!(
            deleted(&insert(vec![session(3), session(5)])),
            [[session(3), session(5)], [session(3), session(5)]]
        );
        // undo on mix of virtual and non-virtual keys returns only non-virtual ones
        assert_eq!(
            deleted(&insert(vec![virtual_key(1), session(3), virtual_key(2)])),
            [[session(3)], [session(3)]]
        );
    }

    #[test]
    fn invert_value_block() {
        let text = |s: &str| Some(CellInput::Text(s.to_string()));
        let at = CellTarget::Block(
            KeyList(smallvec![key(1), key(2)]),
            KeyList(smallvec![key(3), key(4)]),
        );
        // Rows outer: (1, 3), (1, 4), (2, 3), (2, 4).
        let clear = vec![Patch::SetCellValue {
            sheet: 7,
            at,
            value: None,
            ts: None,
            prev: vec![text("a"), text("b"), text("a"), None],
        }];
        let restore = |at, value, cells| Patch::SetCellValue {
            sheet: 7,
            at,
            value,
            ts: None,
            prev: vec![None; cells],
        };
        let a = CellTarget::Block(
            KeyList(smallvec![key(1), key(2)]),
            KeyList(smallvec![key(3)]),
        );
        assert_eq!(
            invert_patches(&clear),
            [
                restore(a, text("a"), 2),
                restore(CellTarget::Cell((key(1), key(4))), text("b"), 1),
                restore(CellTarget::Cell((key(2), key(4))), None, 1),
            ]
        );

        // Off the wire there is no undo data: nothing to invert.
        let decoded = decode_patches(&encode_patches(&clear).unwrap()).unwrap();
        assert!(invert_patches(&decoded).is_empty());
    }

    #[test]
    fn group_and_invert_row_props() {
        let h = |height| vec![Property::Height(height)];
        let writes = vec![
            (key(1), h(30.0), h(15.0)),
            (key(2), h(30.0), h(40.0)),
            (key(3), h(30.0), h(15.0)),
        ];
        let patches = group_row_props(7, writes);
        let patch = |rows, props, prev| Patch::SetRowProperty {
            sheet: 7,
            rows,
            props,
            ts: None,
            prev,
        };
        let both = || KeyList(smallvec![key(1), key(3)]);
        assert_eq!(
            patches,
            [
                patch(both(), h(30.0), h(15.0)),
                patch(KeyList(smallvec![key(2)]), h(30.0), h(40.0)),
            ]
        );
        // The inverse keeps each patch's rows.
        assert_eq!(
            invert_patches(&patches),
            [
                patch(KeyList(smallvec![key(2)]), h(40.0), h(30.0)),
                patch(both(), h(15.0), h(30.0)),
            ]
        );
    }

    #[test]
    fn invert_move_keeps_lists_aligned() {
        let list = |keys: &[u8]| KeyList(keys.iter().map(|&b| key(b)).collect());
        let moved = |from: &[u8], to: &[u8], prev: &[u8]| Patch::MoveRows {
            sheet: 7,
            from: list(from),
            to: list(to),
            prev: prev.iter().map(|&b| key(b)).collect(),
        };
        // Rows 1, 2 held keys 3, 4 and move to 5, 6.
        let forward = vec![moved(&[1, 2], &[5, 6], &[3, 4])];
        let inverse = invert_patches(&forward);
        assert_eq!(inverse, [moved(&[1, 2], &[3, 4], &[5, 6])]);
        assert_eq!(invert_patches(&inverse), forward);
        // Off the wire there is no undo data, so nothing to invert.
        let decoded = decode_patches(&encode_patches(&forward).unwrap()).unwrap();
        assert_eq!(decoded, [moved(&[1, 2], &[5, 6], &[])]);
        assert!(invert_patches(&decoded).is_empty());
    }

    #[test]
    fn patch_wire_round_trip() {
        let patches = every_variant();
        let bytes = encode_patches(&patches).unwrap();
        assert_eq!(bytes[0], PATCH_FORMAT_VERSION);
        assert_eq!(decode_patches(&bytes).unwrap(), patches);

        // Undo data never leaves the replica that produced it: it decodes back as the default.
        let local = vec![Patch::SetRowProperty {
            sheet: 7,
            rows: KeyList(smallvec![key(1)]),
            props: vec![Property::Hidden(true)],
            ts: None,
            prev: vec![Property::Hidden(false)],
        }];
        let decoded = decode_patches(&encode_patches(&local).unwrap()).unwrap();
        assert_ne!(decoded, local);
        match &decoded[0] {
            Patch::SetRowProperty { props, prev, .. } => {
                assert_eq!(props, &vec![Property::Hidden(true)]);
                assert_eq!(prev, &Vec::new());
            }
            other => panic!("wrong variant: {other:?}"),
        }

        // A payload this build cannot interpret is rejected rather than misread.
        let mut wrong = bytes.clone();
        wrong[0] = PATCH_FORMAT_VERSION.wrapping_add(1);
        assert!(decode_patches(&wrong).is_err());
        assert!(decode_patches(&[]).is_err());

        // Every property enum reports the register it writes to.
        assert_eq!(Property::Height(1.0).kind(), PropKind::Height);
        assert_eq!(Property::Hidden(true).kind(), PropKind::Hidden);
        assert_eq!(Property::FontBold(true).kind(), PropKind::FontBold);
        assert_eq!(
            SheetProperty::Position(key(1)).kind(),
            SheetPropKind::Position
        );
        assert_eq!(
            WorkbookProperty::Locale("en".to_string()).kind(),
            WorkbookPropKind::Locale
        );
        assert_eq!(CfProperty::Ranges(vec![]).kind(), CfPropKind::Ranges);
        assert_eq!(
            NamedStyleProperty::Name(String::new()).kind(),
            NamedStylePropKind::Name
        );
        assert_eq!(
            DefinedNameProperty::Definition(None).kind(),
            DefinedNamePropKind::Definition
        );
    }
}
