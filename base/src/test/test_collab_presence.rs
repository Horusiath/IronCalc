#![allow(clippy::unwrap_used)]

use crate::collab::log::Presence;
use crate::collab::model::Stable;
use crate::collab::presence::{decode, encode, PresenceView, UserInfo};
use crate::constants::{LAST_COLUMN, LAST_ROW};
use crate::UserModel;

type Replica = UserModel<'static, Stable>;

/// Two synced replicas with rows 1..=10 materialized; `a` is Alice.
fn replicas() -> (Replica, Replica) {
    let mut a = UserModel::new_empty_with_session("book", "en", "UTC", "en", 1).unwrap();
    let mut b = UserModel::new_empty_with_session("book", "en", "UTC", "en", 2).unwrap();
    a.set_user_input(0, 10, 1, "x").unwrap();
    sync(&mut a, &mut b);
    a.set_presence_user(UserInfo {
        user_id: "alice".to_string(),
        name: "Alice".to_string(),
        ..Default::default()
    });
    (a, b)
}

fn select(model: &mut Replica, r1: i32, c1: i32, r2: i32, c2: i32) {
    model.set_selected_cell(r1, c1).unwrap();
    model.set_selected_range(r1, c1, r2, c2).unwrap();
}

fn sync(from: &mut Replica, to: &mut Replica) {
    to.apply_external_diffs(&from.flush_send_queue()).unwrap();
}

/// Ships `from`'s presence to `to` through the wire format, if there is anything to ship.
fn ship(from: &mut Replica, to: &mut Replica) -> bool {
    let Some(update) = from.flush_presence(false) else {
        return false;
    };
    let updates = decode(&encode(&[update])).unwrap();
    to.apply_presence(&updates, 0).unwrap();
    true
}

fn presence_view(model: &Replica) -> PresenceView {
    let mut views = model.presence();
    assert_eq!(views.len(), 1);
    views.pop().unwrap()
}

fn range(model: &Replica) -> Option<[i32; 4]> {
    presence_view(model).focus.map(|f| f.range)
}

#[test]
fn rows_inserted_above_shift_the_selection() {
    let (mut a, mut b) = replicas();
    select(&mut a, 5, 2, 6, 3);
    assert!(ship(&mut a, &mut b));
    let view = presence_view(&b);
    assert_eq!(view.user.name, "Alice");
    assert!(view.user.color.is_some());
    assert_eq!(view.focus.unwrap().sheet, 0);
    assert_eq!(range(&b), Some([5, 2, 6, 3]));
    // Unchanged selection: nothing to send.
    assert!(!ship(&mut a, &mut b));

    b.insert_rows(0, 1, 2).unwrap();
    assert_eq!(range(&b), Some([7, 2, 8, 3]));
}

#[test]
fn deleted_rows_shrink_or_drop_the_focus() {
    let (mut a, mut b) = replicas();
    select(&mut a, 5, 1, 8, 1);
    ship(&mut a, &mut b);

    b.delete_rows(0, 8, 1).unwrap();
    assert_eq!(range(&b), Some([5, 1, 7, 1]));

    b.delete_rows(0, 5, 3).unwrap();
    let view = presence_view(&b);
    assert_eq!(view.user.name, "Alice");
    assert_eq!(view.focus, None);
}

#[test]
fn deleted_sheet_drops_the_focus() {
    let (mut a, mut b) = replicas();
    a.new_sheet().unwrap();
    sync(&mut a, &mut b);
    a.set_selected_sheet(1).unwrap();
    a.set_selected_cell(3, 3).unwrap();
    ship(&mut a, &mut b);
    assert_eq!(presence_view(&b).focus.unwrap().sheet, 1);

    b.delete_sheet(1).unwrap();
    assert_eq!(presence_view(&b).focus, None);
}

#[test]
fn unmaterialized_selection_survives_appends() {
    let (mut a, mut b) = replicas();
    select(&mut a, 20, 1, 21, 1);
    ship(&mut a, &mut b);
    assert_eq!(range(&b), Some([20, 1, 21, 1]));

    // B materializes rows past the tail, up to and past the selection.
    b.set_user_input(0, 15, 1, "y").unwrap();
    assert_eq!(range(&b), Some([20, 1, 21, 1]));
    b.set_user_input(0, 30, 1, "z").unwrap();
    assert_eq!(range(&b), Some([20, 1, 21, 1]));
    // A's later edit on the selected row names the row B sees selected.
    a.set_user_input(0, 20, 1, "here").unwrap();
    sync(&mut a, &mut b);
    assert_eq!(b.get_formatted_cell_value(0, 20, 1).unwrap(), "here");
}

#[test]
fn whole_column_round_trips_unbounded() {
    let (mut a, mut b) = replicas();
    select(&mut a, 1, 3, LAST_ROW, 3);
    let update = a.flush_presence(false).unwrap();
    let focus = update.state.as_ref().unwrap().focus.as_ref().unwrap();
    assert_eq!(focus.range.rows, None);
    assert!(focus.range.cols.is_some());
    b.apply_presence(&[update], 0).unwrap();
    assert_eq!(range(&b), Some([1, 3, LAST_ROW, 3]));
    b.insert_rows(0, 1, 2).unwrap();
    assert_eq!(range(&b), Some([1, 3, LAST_ROW, 3]));

    select(&mut a, 2, 1, 2, LAST_COLUMN);
    ship(&mut a, &mut b);
    // A's row 2 sits below the two rows B inserted.
    assert_eq!(range(&b), Some([4, 1, 4, LAST_COLUMN]));
}

#[test]
fn presence_is_not_document_state() {
    let (mut a, mut b) = replicas();
    a.flush_send_queue();
    b.flush_send_queue();
    let (a_bytes, b_bytes) = (a.to_bytes(), b.to_bytes());
    let (a_undo, b_undo) = (a.can_undo(), b.can_undo());

    select(&mut a, 2, 2, 4, 4);
    ship(&mut a, &mut b);
    let leave = a.leave_presence();
    b.apply_presence(&[leave], 0).unwrap();
    assert!(b.presence().is_empty());
    // Our own updates echoed back by a relay are not peers.
    let echo = a.flush_presence(true).unwrap();
    a.apply_presence(&[echo], 0).unwrap();
    assert!(a.presence().is_empty());

    for (model, bytes, undo) in [(&a, a_bytes, a_undo), (&b, b_bytes, b_undo)] {
        assert!(model.get_model().local.pending.is_empty());
        assert_eq!(model.to_bytes(), bytes);
        assert_eq!(model.can_undo(), undo);
        assert!(!model.can_redo());
    }
}

#[test]
fn heartbeat_keeps_a_peer_alive() {
    let (mut a, mut b) = replicas();
    let first = a.flush_presence(false).unwrap();
    b.apply_presence(&[first], 1_000).unwrap();
    assert!(a.flush_presence(false).is_none());
    let beat = a.flush_presence(true).unwrap();
    b.apply_presence(&[beat], 4_000).unwrap();
    assert!(b.expire_presence(5_000, 3_000).is_empty());
    assert_eq!(b.expire_presence(8_000, 3_000), vec![1]);
    assert!(b.presence().is_empty());
}
