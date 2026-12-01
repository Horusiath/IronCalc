import type { Model, PresenceView } from "@ironcalc/wasm";

export type PresenceUser = PresenceView["user"];

// Presence exists only in the collab wasm build.
type PresenceModel = { getPresence?: () => PresenceView[] };

/** Peers of a collaborative model, sorted by session; empty for any other model. */
export function getPresence(model: Model): PresenceView[] {
  return (model as unknown as PresenceModel).getPresence?.() ?? [];
}

/** Users focused on each sheet tab index, one entry per `user_id`, in session order. */
export function presenceBySheet(
  views: PresenceView[],
): Map<number, PresenceUser[]> {
  const bySheet = new Map<number, Map<string, PresenceUser>>();
  for (const { user, focus } of views) {
    if (!focus) {
      continue;
    }
    let users = bySheet.get(focus.sheet);
    if (!users) {
      users = new Map();
      bySheet.set(focus.sheet, users);
    }
    if (!users.has(user.user_id)) {
      users.set(user.user_id, user);
    }
  }
  const result = new Map<number, PresenceUser[]>();
  for (const [sheet, users] of bySheet) {
    result.set(sheet, [...users.values()]);
  }
  return result;
}

/** Up to two initials of `name`, upper-cased. */
export function initials(name: string): string {
  return name
    .split(/\s+/)
    .filter((word) => word !== "")
    .slice(0, 2)
    .map((word) => word.charAt(0).toUpperCase())
    .join("");
}
