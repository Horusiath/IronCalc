//! Abstraction over a partially ordered log (PO-Log) of operations.
//!
//! We do not own the log. It is supplied by the hosting framework, which is responsible for commit
//! identity, causality (the parent DAG), deduplication, persistence and transport. Our side is a
//! deterministic state function that the framework drives through [`Consumer`].
//!
//! # Contract
//!
//! The framework guarantees:
//!
//! - each commit — identified by its `(session, hlc)` pair — is delivered to [`Consumer::apply`]
//!   **at most once** — deduplication is the log's responsibility, not ours,
//! - commits arrive in **causal order**: every parent is applied before its children,
//! - commits are **append-only and immutable**; a delivered commit is never retracted or rewritten
//!   (an undo is a new commit carrying the inverse patches),
//! - [`Commit::hlc`] is the stamp its author minted for it (the HLC send rule), and every replica
//!   folds it back into its own clock on apply (the receive rule), so a commit's stamp always sorts
//!   above those of its ancestors.
//!
//! In return [`Consumer::apply`] is:
//!
//! - **deterministic**: the same sequence of commits always produces the same state,
//! - **commutative across concurrent commits**: two causally unrelated commits may arrive in either
//!   order and yield the same state. This is what removes the need to ever rewind and replay,
//! - **total**: a well-formed commit is never rejected. A patch addressing a deleted row is a no-op,
//!   not an error; `Error` is reserved for genuine corruption.

use crate::collab::hlc::Hlc;
use crate::collab::patch::Patch;
use crate::collab::presence::PresenceUpdate;
use bitcode::{Decode, Encode};

/// Identifies a replica.
///
/// The hosting framework derives this from whatever it uses for session identity — a device id, a
/// public key — but it must derive it **deterministically**, so that every replica arrives at the
/// same `SessionId` for the same peer. A locally assigned number would make [`Timestamp`]
/// comparisons resolve differently on different replicas, which is divergence.
///
/// It doubles as the session suffix of a
/// [`FractionalKey`](crate::collab::fractional_index::FractionalKey), so one identity orders both
/// concurrent register writes and concurrent inserts.
pub type SessionId = u32;

/// Arbitrates between writes to the same register.
///
/// `hlc` is the stamp the originating commit was minted with, so a causally later write always has a
/// strictly greater one than its ancestors and wins. Concurrent writes can land on equal stamps, and
/// `session` breaks the tie deterministically — arbitrarily, but identically on every replica. The
/// [`Hlc`] carries no node component, so it is the only tiebreak there is.
///
/// Field order is significant: the derived [`Ord`] compares `hlc` first.
#[repr(C, packed(4))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Encode, Decode)]
pub struct Timestamp {
    pub hlc: Hlc,
    pub session: SessionId,
}

// One per cell register, so the layout matters: `Hlc` is two `u32` halves to keep this at 12 bytes.
const _: () = assert!(std::mem::size_of::<Timestamp>() == 12);

impl Timestamp {
    /// No write at all: below every stamp a replica mints, since sessions are non-zero.
    pub const ZERO: Timestamp = Timestamp::new(Hlc::new(0), 0);

    pub const fn new(hlc: Hlc, session: SessionId) -> Self {
        Timestamp { hlc, session }
    }
}

impl Default for Timestamp {
    fn default() -> Self {
        Timestamp::ZERO
    }
}

/// A last-write-wins register: a value tagged with the [`Timestamp`] of the write that produced it.
#[derive(Clone, PartialEq, Eq, Debug, Default, Encode, Decode)]
pub struct Lww<T> {
    pub timestamp: Timestamp,
    pub value: T,
}

impl<T> Lww<T> {
    pub fn new(value: T, timestamp: Timestamp) -> Self {
        Lww { timestamp, value }
    }

    /// Merge an incoming write, keeping it if it beats the one already stored. Returns whether the
    /// stored value changed, so callers can drive recalculation and repaint.
    ///
    /// The comparison is `>=` rather than `>` so that two patches of the *same* commit — which share
    /// a timestamp — resolve to the last one applied. This stays idempotent on redelivery: replaying
    /// a commit writes the same values again.
    pub fn merge(&mut self, value: T, timestamp: &Timestamp) -> bool {
        if *timestamp >= self.timestamp {
            self.timestamp = *timestamp;
            self.value = value;
            true
        } else {
            false
        }
    }
}

/// A unit of work in the log: one or more [`Patch`]es committed together, applied atomically.
/// `(session, hlc)` identifies a commit globally: an author mints one strictly increasing stamp per
/// commit, so the pair can never collide.
#[derive(Debug, Encode, Decode)]
pub struct Commit {
    /// Replica that authored it.
    pub session: SessionId,
    /// The stamp its author minted for it, above every stamp that author had seen.
    pub hlc: Hlc,
    /// Patches to apply, in order.
    pub patches: Vec<Patch>,
}

impl Commit {
    pub fn new(session: SessionId, hlc: Hlc, patches: Vec<Patch>) -> Self {
        Commit {
            session,
            hlc,
            patches,
        }
    }

    /// The [`Timestamp`] every register written by this commit is tagged with.
    pub fn timestamp(&self) -> Timestamp {
        Timestamp::new(self.hlc, self.session)
    }
}

/// State driven by a partially ordered log. Implemented by us, called by the hosting framework.
pub trait Consumer {
    type Error;

    /// Apply a single commit. See the module documentation for the guarantees this must uphold.
    fn apply(&mut self, commit: &Commit) -> Result<(), Self::Error>;
}

/// Implemented by consumers whose materialized state can be persisted, so that a framework can
/// resume from it instead of replaying the log from the beginning. The framework tracks its own
/// resume position.
pub trait Snapshot: Consumer + Sized {
    fn encode(&self) -> Vec<u8>;

    fn decode(bytes: &[u8], session: SessionId) -> Result<Self, Self::Error>;
}

/// Who is connected and what they look at: a second channel next to the log, never committed.
/// Updates may be dropped, duplicated or reordered; per session the newest stamp wins.
pub trait Presence {
    type Error;
    /// Deliver peers' presence. Idempotent; stale stamps are ignored. `now_ms` is local time.
    fn apply_presence(
        &mut self,
        updates: &[PresenceUpdate],
        now_ms: u64,
    ) -> Result<(), Self::Error>;
    /// Our own state to ship: when it changed since the last call, or `force` (heartbeat).
    fn flush_presence(&mut self, force: bool) -> Option<PresenceUpdate>;
    /// A leave message to send before closing the connection.
    fn leave_presence(&mut self) -> PresenceUpdate;
    /// Forget peers whose `seen_ms` is older than `now_ms - timeout_ms`. Returns who was dropped.
    fn expire_presence(&mut self, now_ms: u64, timeout_ms: u64) -> Vec<SessionId>;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(hlc: u64, session: SessionId) -> Timestamp {
        Timestamp::new(Hlc::new(hlc), session)
    }

    #[test]
    fn causally_later_write_wins_regardless_of_session() {
        // A high session id must not let an older write survive a causally later one.
        let mut reg = Lww::new("foo", ts(1, 999));
        assert!(reg.merge("bar", &ts(2, 1)));
        assert_eq!(reg.value, "bar");
    }

    #[test]
    fn concurrent_writes_break_the_tie_on_session() {
        let mut reg = Lww::new("foo", ts(7, 2));
        assert!(!reg.merge("bar", &ts(7, 1)));
        assert_eq!(reg.value, "foo");
        assert!(reg.merge("baz", &ts(7, 3)));
        assert_eq!(reg.value, "baz");
    }

    #[test]
    fn merge_is_commutative_for_concurrent_writes() {
        let mut a = Lww::new("init", ts(0, 0));
        a.merge("x", &ts(3, 1));
        a.merge("y", &ts(3, 2));

        let mut b = Lww::new("init", ts(0, 0));
        b.merge("y", &ts(3, 2));
        b.merge("x", &ts(3, 1));

        assert_eq!(a.value, b.value);
    }

    #[test]
    fn merge_is_idempotent_on_redelivery() {
        let mut reg = Lww::new("foo", ts(1, 1));
        reg.merge("bar", &ts(2, 2));
        let once = reg.value;
        reg.merge("bar", &ts(2, 2));
        assert_eq!(reg.value, once);
    }

    #[test]
    fn patches_of_the_same_commit_resolve_to_the_last_one() {
        let t = ts(4, 1);
        let mut reg = Lww::new("first", t);
        assert!(reg.merge("second", &t));
        assert_eq!(reg.value, "second");
    }
}
