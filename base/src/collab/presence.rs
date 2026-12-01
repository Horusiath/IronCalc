use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use bitcode::{Decode, Encode};
use serde::{Deserialize, Serialize};

use crate::collab::fractional_index::{FractionalIndex, FractionalKey};
use crate::collab::hlc::Hlc;
use crate::collab::log::{Lww, Presence, SessionId, Timestamp};
use crate::collab::model::{resolve_axis, CollabModel, Stable, StableRange};
use crate::collab::patch::SheetId;
use crate::constants::{LAST_COLUMN, LAST_ROW};
use crate::UserModel;

#[derive(Clone, Debug, Default, PartialEq, Eq, Encode, Decode, Serialize, Deserialize)]
pub struct UserInfo {
    /// Host identity, groups the sessions of one person.
    pub user_id: String,
    pub name: String,
    /// Url or `data:` uri.
    pub avatar: Option<String>,
    /// Css colour; `None` picks one from [`PresenceConfig::palette`].
    pub color: Option<String>,
    /// Custom host payload, never parsed by the model.
    #[serde(default)]
    pub extra: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Encode, Decode)]
pub struct Focus {
    pub sheet: SheetId,
    /// A single cell is a 1x1 range, an unbounded axis a whole row or column.
    pub range: StableRange,
}

/// A user's presence; locally, what we last shipped.
#[derive(Clone, Debug, Default, PartialEq, Eq, Encode, Decode)]
pub struct PresenceState {
    pub user: UserInfo,
    /// `None`: connected, nothing we could address.
    pub focus: Option<Focus>,
}

/// One message on the wire. `state: None` is a graceful leave.
#[derive(Clone, Debug, PartialEq, Eq, Encode, Decode)]
pub struct PresenceUpdate {
    pub session: SessionId,
    pub hlc: Hlc,
    pub state: Option<PresenceState>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PresenceConfig {
    /// Palette of users color discriminators. Can be configured or defined explicitly in
    /// `UserInfo.colour`.
    pub palette: Vec<String>,
}

impl Default for PresenceConfig {
    fn default() -> Self {
        let palette = [
            "#E15759", "#4E79A7", "#F28E2B", "#59A14F", "#B07AA1", "#76B7B2", "#9C755F", "#FF9DA7",
        ];
        PresenceConfig {
            palette: palette.iter().map(|c| c.to_string()).collect(),
        }
    }
}

impl PresenceConfig {
    /// The user's own colour, else `palette[hash(user_id) % len]`.
    pub fn color_of(&self, user: &UserInfo) -> String {
        if let Some(color) = &user.color {
            return color.clone();
        }
        let mut hasher = DefaultHasher::new();
        user.user_id.hash(&mut hasher);
        let i = hasher.finish() % self.palette.len() as u64;
        self.palette[i as usize].clone()
    }
}

#[derive(Clone, Debug)]
pub struct Peer {
    pub state: Lww<Option<PresenceState>>,
    /// Local receipt time of the last accepted update.
    pub seen_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ResolvedFocus {
    /// Tab index.
    pub sheet: u32,
    /// `[row1, column1, row2, column2]`, 1-based.
    pub range: [i32; 4],
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PresenceView {
    pub session: SessionId,
    pub user: UserInfo,
    /// The stamp's wall clock, ms since epoch.
    pub last_active_ms: u64,
    pub focus: Option<ResolvedFocus>,
}

pub fn encode(updates: &[PresenceUpdate]) -> Vec<u8> {
    bitcode::encode(updates)
}

pub fn decode(bytes: &[u8]) -> Result<Vec<PresenceUpdate>, String> {
    bitcode::decode(bytes).map_err(|_| "Error parsing presence updates".to_string())
}

/// Merges `update` into `peers`. Returns whether it was accepted; a rejected one does not count
/// as a sign of life.
pub fn merge_peer(
    peers: &mut HashMap<SessionId, Peer>,
    update: &PresenceUpdate,
    now_ms: u64,
) -> bool {
    let ts = Timestamp::new(Hlc::sync(update.hlc), update.session);
    let peer = peers.entry(update.session).or_insert_with(|| Peer {
        state: Lww::default(),
        seen_ms: now_ms,
    });
    if !peer.state.merge(update.state.clone(), &ts) {
        return false;
    }
    if peer.state.value.is_none() {
        peers.remove(&update.session);
    } else {
        peer.seen_ms = now_ms;
    }
    true
}

/// Drops the peers not heard from since `now_ms - timeout_ms`.
pub fn expire_peers(
    peers: &mut HashMap<SessionId, Peer>,
    now_ms: u64,
    timeout_ms: u64,
) -> Vec<SessionId> {
    let cutoff = now_ms.saturating_sub(timeout_ms);
    let mut dropped = Vec::new();
    peers.retain(|&session, peer| {
        let alive = peer.seen_ms >= cutoff;
        if !alive {
            dropped.push(session);
        }
        alive
    });
    dropped
}

impl CollabModel<'_> {
    /// The focus of `range` (`[row1, column1, row2, column2]`) on tab `sheet`. Mints nothing: an
    /// unmaterialized row or column gets the virtual key an edit there would.
    pub fn focus_of(&self, sheet: u32, range: [i32; 4]) -> Option<Focus> {
        let ws = self.workbook.worksheets.get(sheet as usize)?;
        let [r1, c1, r2, c2] = range;
        if r1 < 1 || c1 < 1 || r2 < r1 || c2 < c1 {
            return None;
        }
        let axis = |index: &FractionalIndex, lo: i32, hi: i32, last: i32| {
            (lo != 1 || hi != last).then(|| {
                (
                    index.key_or_virtual(lo as usize),
                    index.key_or_virtual(hi as usize),
                )
            })
        };
        Some(Focus {
            sheet: ws.sheet_id,
            range: StableRange {
                rows: axis(&ws.index.rows, r1, r2, LAST_ROW),
                cols: axis(&ws.index.cols, c1, c2, LAST_COLUMN),
            },
        })
    }

    /// Where `focus` sits now, `None` when its sheet or every row or column of it is gone.
    pub fn resolve_focus(&self, focus: &Focus) -> Option<ResolvedFocus> {
        let i = self.sheet_index(focus.sheet)?;
        let index = &self.workbook.worksheets[i].index;
        let axis =
            |index: &FractionalIndex, span: &Option<(FractionalKey, FractionalKey)>, last| {
                match span {
                    None => Some((1, last)),
                    Some(_) => resolve_axis(index, span),
                }
            };
        let (r1, r2) = axis(&index.rows, &focus.range.rows, LAST_ROW)?;
        let (c1, c2) = axis(&index.cols, &focus.range.cols, LAST_COLUMN)?;
        Some(ResolvedFocus {
            sheet: i as u32,
            range: [r1, c1, r2, c2],
        })
    }

    /// Every peer by session, resolved against the current index. Never ourselves.
    pub fn presence(&self) -> Vec<PresenceView> {
        let config = &self.local.presence_config;
        let mut views: Vec<PresenceView> = (self.local.peers.iter())
            .filter_map(|(&session, peer)| {
                let state = peer.state.value.as_ref()?;
                let mut user = state.user.clone();
                user.color = Some(config.color_of(&user));
                Some(PresenceView {
                    session,
                    user,
                    last_active_ms: peer.state.timestamp.hlc.get() >> 16,
                    focus: state.focus.as_ref().and_then(|f| self.resolve_focus(f)),
                })
            })
            .collect();
        views.sort_unstable_by_key(|view| view.session);
        views
    }
}

impl UserModel<'_, Stable> {
    /// Who we are to peers; the next flush ships it.
    pub fn set_presence_user(&mut self, user: UserInfo) {
        self.model.local.presence = PresenceState { user, focus: None };
    }

    /// Colours for users without their own; an empty palette restores the default.
    pub fn set_presence_palette(&mut self, palette: Vec<String>) {
        self.model.local.presence_config = if palette.is_empty() {
            PresenceConfig::default()
        } else {
            PresenceConfig { palette }
        };
    }

    /// See [`CollabModel::presence`].
    pub fn presence(&self) -> Vec<PresenceView> {
        self.model.presence()
    }
}

impl Presence for UserModel<'_, Stable> {
    type Error = String;

    fn apply_presence(&mut self, updates: &[PresenceUpdate], now_ms: u64) -> Result<(), String> {
        let local = &mut self.model.local;
        for update in updates.iter().filter(|u| u.session != local.session) {
            merge_peer(&mut local.peers, update, now_ms);
        }
        Ok(())
    }

    fn flush_presence(&mut self, force: bool) -> Option<PresenceUpdate> {
        let view = self.get_selected_view();
        let focus = self.model.focus_of(view.sheet, view.range);
        let local = &mut self.model.local;
        if !force && local.presence.focus == focus {
            return None;
        }
        local.presence.focus = focus;
        Some(PresenceUpdate {
            session: local.session,
            hlc: Hlc::now(),
            state: Some(local.presence.clone()),
        })
    }

    fn leave_presence(&mut self) -> PresenceUpdate {
        let local = &mut self.model.local;
        local.presence.focus = None;
        PresenceUpdate {
            session: local.session,
            hlc: Hlc::now(),
            state: None,
        }
    }

    fn expire_presence(&mut self, now_ms: u64, timeout_ms: u64) -> Vec<SessionId> {
        expire_peers(&mut self.model.local.peers, now_ms, timeout_ms)
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;

    /// A stamp in the past, so the process-wide clock is not dragged forward.
    fn hlc(step: u64) -> Hlc {
        Hlc::new((1_600_000_000_000 << 16) + step)
    }

    fn update(session: SessionId, step: u64, name: Option<&str>) -> PresenceUpdate {
        PresenceUpdate {
            session,
            hlc: hlc(step),
            state: name.map(|name| PresenceState {
                user: UserInfo {
                    user_id: name.to_lowercase(),
                    name: name.to_string(),
                    ..Default::default()
                },
                focus: None,
            }),
        }
    }

    fn name(peers: &HashMap<SessionId, Peer>, session: SessionId) -> Option<&str> {
        let state = peers.get(&session)?.state.value.as_ref()?;
        Some(state.user.name.as_str())
    }

    #[test]
    fn newest_stamp_wins_and_leave_removes() {
        let mut peers = HashMap::new();
        assert!(merge_peer(&mut peers, &update(2, 5, Some("Bob")), 100));
        // Older stamp: ignored, and no sign of life either.
        assert!(!merge_peer(&mut peers, &update(2, 4, Some("Old")), 200));
        assert_eq!(name(&peers, 2), Some("Bob"));
        assert_eq!(peers[&2].seen_ms, 100);
        // Redelivery is idempotent.
        assert!(merge_peer(&mut peers, &update(2, 5, Some("Bob")), 300));
        assert_eq!(name(&peers, 2), Some("Bob"));
        assert_eq!(peers.len(), 1);
        // A stale leave is ignored, a fresh one removes the entry.
        assert!(!merge_peer(&mut peers, &update(2, 3, None), 400));
        assert!(merge_peer(&mut peers, &update(2, 6, None), 400));
        assert!(peers.is_empty());
    }

    #[test]
    fn expiry_drops_only_silent_peers() {
        let mut peers = HashMap::new();
        merge_peer(&mut peers, &update(2, 1, Some("Bob")), 1_000);
        merge_peer(&mut peers, &update(3, 1, Some("Eve")), 1_000);
        merge_peer(&mut peers, &update(3, 2, Some("Eve")), 4_000);
        assert_eq!(expire_peers(&mut peers, 5_000, 3_000), vec![2]); // Bob's session
        assert_eq!(name(&peers, 3), Some("Eve")); // still present
        assert!(expire_peers(&mut peers, 5_000, 3_000).is_empty());
    }

    #[test]
    fn palette_fallback_and_bitcode_round_trip() {
        let config = PresenceConfig::default();
        let mut user = update(2, 1, Some("Bob")).state.unwrap().user;
        let color = config.color_of(&user);
        assert!(config.palette.contains(&color));
        assert_eq!(config.color_of(&user), color); // deterministic
        user.color = Some("#123456".to_string());
        assert_eq!(config.color_of(&user), "#123456");

        let batch = vec![update(2, 1, Some("Bob")), update(3, 2, None)];
        assert_eq!(decode(&encode(&batch)).unwrap(), batch);
    }
}
