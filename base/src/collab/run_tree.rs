use bitcode::__private::{Buffer, Decoder, Encoder, View};
use bitcode::{Decode, Encode};
use std::fmt;
use std::num::NonZeroUsize;

use crate::collab::log::Timestamp;

/// Most runs a leaf holds.
const LEAF_CAP: usize = 32;
/// Most children an internal node holds.
const FANOUT: usize = 32;

/// `len` consecutive cells stamped `ts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Encode, Decode)]
pub struct Run {
    pub len: u32,
    pub ts: Timestamp,
}

const _: () = assert!(std::mem::size_of::<Run>() == 16);

/// Stamps of one column property by row ordinal (0-based). Rows at or past [`RunTree::len`] hold
/// the zero stamp.
///
/// Adjacent runs never share a stamp, no run is empty and the last run is never the zero stamp, so
/// `len` is one past the last row ever stamped.
#[derive(Clone)]
pub struct RunTree {
    root: Node,
    len: u32,
}

#[derive(Clone)]
enum Node {
    /// At most [`LEAF_CAP`] runs.
    Leaf(Vec<Run>),
    /// `(cells under child, child)`, at most [`FANOUT`] of them.
    Internal(Vec<(u32, Node)>),
}

impl Node {
    /// The run holding `row` (relative to this node) and its first row.
    fn locate(&self, mut row: u32) -> Option<(u32, Run)> {
        let mut node = self;
        let mut base = 0;
        loop {
            match node {
                Node::Leaf(runs) => {
                    let mut pos = 0;
                    for run in runs {
                        if row < pos + run.len {
                            return Some((base + pos, *run));
                        }
                        pos += run.len;
                    }
                    return None;
                }
                Node::Internal(children) => {
                    let mut pos = 0;
                    let mut next = None;
                    for (count, child) in children {
                        if row < pos + count {
                            next = Some(child);
                            break;
                        }
                        pos += count;
                    }
                    node = next?;
                    base += pos;
                    row -= pos;
                }
            }
        }
    }

    /// Drops cells `[start, start + count)`, which must lie within this node.
    fn remove_range(&mut self, start: u32, count: u32) {
        let end = start + count;
        match self {
            Node::Leaf(runs) => {
                let mut pos = 0;
                for run in runs.iter_mut() {
                    let (lo, hi) = (pos, pos + run.len);
                    pos = hi;
                    if hi <= start {
                        continue;
                    }
                    if lo >= end {
                        break;
                    }
                    run.len -= hi.min(end) - lo.max(start);
                }
                runs.retain(|run| run.len > 0);
            }
            Node::Internal(children) => {
                let mut pos = 0;
                for (size, child) in children.iter_mut() {
                    let (lo, hi) = (pos, pos + *size);
                    pos = hi;
                    if hi <= start {
                        continue;
                    }
                    if lo >= end {
                        break;
                    }
                    let (s, e) = (lo.max(start), hi.min(end));
                    if e - s < *size {
                        child.remove_range(s - lo, e - s);
                    }
                    *size -= e - s;
                }
                children.retain(|(size, _)| *size > 0);
            }
        }
    }

    /// Inserts `run` so that it starts at `row` (at most this node's size), splitting the run it
    /// lands in. Returns the right half of this node, with its size, if it overflowed.
    fn insert_run(&mut self, row: u32, run: Run) -> Option<(u32, Node)> {
        match self {
            Node::Leaf(runs) => {
                let mut pos = 0;
                let mut idx = runs.len();
                for (i, r) in runs.iter().enumerate() {
                    if row < pos + r.len {
                        idx = i;
                        break;
                    }
                    pos += r.len;
                }
                if idx < runs.len() && row > pos {
                    let head = row - pos;
                    let tail = Run {
                        len: runs[idx].len - head,
                        ts: runs[idx].ts,
                    };
                    runs[idx].len = head;
                    runs.splice(idx + 1..idx + 1, [run, tail]);
                } else {
                    runs.insert(idx, run);
                }
                if runs.len() > LEAF_CAP {
                    let right = runs.split_off(runs.len() / 2);
                    let size = right.iter().map(|r| r.len).sum();
                    return Some((size, Node::Leaf(right)));
                }
                None
            }
            Node::Internal(children) => {
                let mut idx = 0;
                let mut pos = 0;
                while idx + 1 < children.len() && row >= pos + children[idx].0 {
                    pos += children[idx].0;
                    idx += 1;
                }
                let (size, child) = &mut children[idx];
                *size += run.len;
                if let Some(sibling) = child.insert_run(row - pos, run) {
                    *size -= sibling.0;
                    children.insert(idx + 1, sibling);
                }
                if children.len() > FANOUT {
                    let right = children.split_off(children.len() / 2);
                    let size = right.iter().map(|(size, _)| size).sum();
                    return Some((size, Node::Internal(right)));
                }
                None
            }
        }
    }

    /// Lengthens the run holding `row` by `by` cells.
    fn grow(&mut self, row: u32, by: u32) {
        let mut pos = 0;
        match self {
            Node::Leaf(runs) => {
                for run in runs {
                    if row < pos + run.len {
                        run.len += by;
                        return;
                    }
                    pos += run.len;
                }
            }
            Node::Internal(children) => {
                for (size, child) in children {
                    if row < pos + *size {
                        *size += by;
                        child.grow(row - pos, by);
                        return;
                    }
                    pos += *size;
                }
            }
        }
    }
}

impl RunTree {
    pub fn new() -> Self {
        RunTree {
            root: Node::Leaf(Vec::new()),
            len: 0,
        }
    }

    /// One past the last row holding a non-zero stamp.
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The stamp of `row`; zero past the end.
    pub fn get(&self, row: u32) -> Timestamp {
        if row >= self.len {
            return Timestamp::ZERO;
        }
        self.root
            .locate(row)
            .map_or(Timestamp::ZERO, |(_, run)| run.ts)
    }

    pub fn set(&mut self, row: u32, ts: Timestamp) {
        self.set_range(row, 1, ts);
    }

    /// Stamps cells `[row, row + count)` with `ts`.
    pub fn set_range(&mut self, row: u32, count: u32, ts: Timestamp) {
        let count = count.min(u32::MAX - row);
        if count == 0 || (row >= self.len && ts == Timestamp::ZERO) {
            return;
        }
        if row > self.len {
            self.insert_run(
                self.len,
                Run {
                    len: row - self.len,
                    ts: Timestamp::ZERO,
                },
            );
        }
        let covered = self.len.min(row + count) - row;
        if covered > 0 {
            self.remove_range(row, covered);
        }
        self.insert_run(row, Run { len: count, ts });
        self.merge_at(row + count);
        self.merge_at(row);
        self.truncate();
    }

    /// Inserts `count` zero-stamped cells before `row`, shifting the rest down. A no-op at or past
    /// the end, where cells are zero already.
    pub fn insert(&mut self, row: u32, count: u32) {
        let count = count.min(u32::MAX - self.len);
        if row >= self.len || count == 0 {
            return;
        }
        self.insert_run(
            row,
            Run {
                len: count,
                ts: Timestamp::ZERO,
            },
        );
        self.merge_at(row + count);
        self.merge_at(row);
    }

    /// Removes cells `[row, row + count)`, shifting the rest up.
    pub fn remove(&mut self, row: u32, count: u32) {
        if row >= self.len {
            return;
        }
        let count = count.min(self.len - row);
        if count == 0 {
            return;
        }
        self.remove_range(row, count);
        self.merge_at(row);
        self.truncate();
    }

    /// `(first row, run)` in row order.
    pub fn runs(&self) -> impl Iterator<Item = (u32, Run)> + '_ {
        self.runs_from(0)
    }

    /// `(first row, run)` in row order from the run holding `row` on; nothing past the end.
    pub fn runs_from(&self, mut row: u32) -> impl Iterator<Item = (u32, Run)> + '_ {
        let mut stack = Vec::new();
        let mut node = &self.root;
        let mut base = 0;
        loop {
            match node {
                Node::Leaf(runs) => {
                    let mut pos = 0;
                    let mut i = 0;
                    while i < runs.len() && pos + runs[i].len <= row {
                        pos += runs[i].len;
                        i += 1;
                    }
                    return RunsIter {
                        stack,
                        leaf: runs[i..].iter(),
                        row: base + pos,
                    };
                }
                Node::Internal(children) => {
                    let mut pos = 0;
                    let mut i = 0;
                    while i < children.len() && pos + children[i].0 <= row {
                        pos += children[i].0;
                        i += 1;
                    }
                    let Some((_, child)) = children.get(i) else {
                        return RunsIter {
                            stack: Vec::new(),
                            leaf: [].iter(),
                            row: 0,
                        };
                    };
                    stack.push(children[i + 1..].iter());
                    base += pos;
                    row -= pos;
                    node = child;
                }
            }
        }
    }

    /// Builds a tree from runs in row order, normalising them.
    pub fn from_runs(runs: impl IntoIterator<Item = Run>) -> Self {
        let mut flat: Vec<Run> = Vec::new();
        let mut len: u32 = 0;
        for mut run in runs {
            run.len = run.len.min(u32::MAX - len);
            if run.len == 0 {
                continue;
            }
            len += run.len;
            match flat.last_mut() {
                Some(last) if last.ts == run.ts => last.len += run.len,
                _ => flat.push(run),
            }
        }
        if let Some(last) = flat.last() {
            if last.ts == Timestamp::ZERO {
                len -= last.len;
                flat.pop();
            }
        }
        let mut level: Vec<(u32, Node)> = flat
            .chunks(LEAF_CAP)
            .map(|chunk| {
                let size = chunk.iter().map(|r| r.len).sum();
                (size, Node::Leaf(chunk.to_vec()))
            })
            .collect();
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(FANOUT));
            let mut nodes = level.into_iter().peekable();
            while nodes.peek().is_some() {
                let chunk: Vec<_> = nodes.by_ref().take(FANOUT).collect();
                let size = chunk.iter().map(|(size, _)| size).sum();
                next.push((size, Node::Internal(chunk)));
            }
            level = next;
        }
        let root = match level.pop() {
            Some((_, node)) => node,
            None => Node::Leaf(Vec::new()),
        };
        RunTree { root, len }
    }

    fn insert_run(&mut self, row: u32, run: Run) {
        if let Some(sibling) = self.root.insert_run(row, run) {
            let left = std::mem::replace(&mut self.root, Node::Leaf(Vec::new()));
            let left_size = self.len + run.len - sibling.0;
            self.root = Node::Internal(vec![(left_size, left), sibling]);
        }
        self.len += run.len;
    }

    fn remove_range(&mut self, row: u32, count: u32) {
        self.root.remove_range(row, count);
        self.len -= count;
        while let Node::Internal(children) = &mut self.root {
            if children.len() > 1 {
                break;
            }
            self.root = match children.pop() {
                Some((_, child)) => child,
                None => Node::Leaf(Vec::new()),
            };
        }
    }

    /// Joins the runs either side of `row` if they share a stamp.
    fn merge_at(&mut self, row: u32) {
        if row == 0 || row >= self.len {
            return;
        }
        let Some((start, next)) = self.root.locate(row) else {
            return;
        };
        if start != row {
            return;
        }
        let Some((_, prev)) = self.root.locate(row - 1) else {
            return;
        };
        if prev.ts != next.ts {
            return;
        }
        self.remove_range(row, next.len);
        self.root.grow(row - 1, next.len);
        self.len += next.len;
    }

    /// Drops a trailing zero run.
    fn truncate(&mut self) {
        if self.len == 0 {
            return;
        }
        if let Some((start, last)) = self.root.locate(self.len - 1) {
            if last.ts == Timestamp::ZERO {
                self.remove_range(start, last.len);
            }
        }
    }

    #[cfg(test)]
    fn check_invariants(&self) {
        fn walk(node: &Node, is_root: bool) -> u32 {
            match node {
                Node::Leaf(runs) => {
                    assert!(runs.len() <= LEAF_CAP);
                    assert!(is_root || !runs.is_empty());
                    assert!(runs.iter().all(|r| r.len > 0));
                    runs.iter().map(|r| r.len).sum()
                }
                Node::Internal(children) => {
                    assert!(children.len() <= FANOUT);
                    assert!(children.len() >= if is_root { 2 } else { 1 });
                    for (size, child) in children {
                        assert_eq!(*size, walk(child, false));
                    }
                    children.iter().map(|(size, _)| size).sum()
                }
            }
        }
        assert_eq!(walk(&self.root, true), self.len);
        let runs: Vec<_> = self.runs().collect();
        let mut row = 0;
        for (i, (start, run)) in runs.iter().enumerate() {
            assert_eq!(*start, row);
            assert!(run.len > 0);
            if i > 0 {
                assert_ne!(runs[i - 1].1.ts, run.ts);
            }
            row += run.len;
        }
        assert_eq!(row, self.len);
        if let Some((_, last)) = runs.last() {
            assert_ne!(last.ts, Timestamp::ZERO);
        }
    }
}

impl Default for RunTree {
    fn default() -> Self {
        RunTree::new()
    }
}

impl PartialEq for RunTree {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.runs().eq(other.runs())
    }
}

impl Eq for RunTree {}

impl fmt::Debug for RunTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RunTree")
            .field("len", &self.len)
            .field("runs", &self.runs().map(|(_, r)| r).collect::<Vec<_>>())
            .finish()
    }
}

struct RunsIter<'a> {
    stack: Vec<std::slice::Iter<'a, (u32, Node)>>,
    leaf: std::slice::Iter<'a, Run>,
    row: u32,
}

impl Iterator for RunsIter<'_> {
    type Item = (u32, Run);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(run) = self.leaf.next() {
                let start = self.row;
                self.row += run.len;
                return Some((start, *run));
            }
            match self.stack.last_mut()?.next() {
                None => {
                    self.stack.pop();
                }
                Some((_, child)) => match child {
                    Node::Leaf(runs) => self.leaf = runs.iter(),
                    Node::Internal(children) => self.stack.push(children.iter()),
                },
            }
        }
    }
}

/// bitcode coders carrying the flat run list.
#[derive(Default)]
pub struct RunTreeEncoder(<Vec<Run> as Encode>::Encoder);

impl Buffer for RunTreeEncoder {
    fn collect_into(&mut self, out: &mut Vec<u8>) {
        self.0.collect_into(out);
    }

    fn reserve(&mut self, additional: NonZeroUsize) {
        self.0.reserve(additional);
    }
}

impl Encoder<RunTree> for RunTreeEncoder {
    #[inline]
    fn encode(&mut self, t: &RunTree) {
        let runs: Vec<Run> = t.runs().map(|(_, r)| r).collect();
        Encoder::<Vec<Run>>::encode(&mut self.0, &runs);
    }
}

impl Encode for RunTree {
    type Encoder = RunTreeEncoder;
}

#[derive(Default)]
pub struct RunTreeDecoder<'a>(<Vec<Run> as Decode<'a>>::Decoder);

impl<'a> View<'a> for RunTreeDecoder<'a> {
    fn populate(&mut self, input: &mut &'a [u8], length: usize) -> bitcode::__private::Result<()> {
        self.0.populate(input, length)
    }
}

impl<'a> Decoder<'a, RunTree> for RunTreeDecoder<'a> {
    #[inline]
    fn decode(&mut self) -> RunTree {
        let runs: Vec<Run> = self.0.decode();
        RunTree::from_runs(runs)
    }
}

impl<'a> Decode<'a> for RunTree {
    type Decoder = RunTreeDecoder<'a>;
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;
    use crate::collab::hlc::Hlc;

    fn ts(n: u64) -> Timestamp {
        Timestamp::new(Hlc::new(n), 1)
    }

    fn run(len: u32, ts: Timestamp) -> Run {
        Run { len, ts }
    }

    fn flat(tree: &RunTree) -> Vec<Run> {
        tree.runs().map(|(_, r)| r).collect()
    }

    #[test]
    fn empty_tree() {
        let tree = RunTree::new();
        assert_eq!(tree.len(), 0);
        assert!(tree.is_empty());
        assert_eq!(tree.get(0), Timestamp::ZERO);
        assert_eq!(tree.get(1_000), Timestamp::ZERO);
        assert_eq!(tree.runs().count(), 0);
        tree.check_invariants();
    }

    #[test]
    fn set_range_one_run() {
        let a = ts(1);
        let mut tree = RunTree::new();
        tree.set_range(0, 1_000_000, a);
        assert_eq!(flat(&tree), vec![run(1_000_000, a)]);
        assert_eq!(tree.len(), 1_000_000);
        assert_eq!(tree.get(0), a);
        assert_eq!(tree.get(999_999), a);
        assert_eq!(tree.get(1_000_000), Timestamp::ZERO);
        tree.check_invariants();
    }

    #[test]
    fn set_splits_and_rejoins() {
        let (a, b) = (ts(1), ts(2));
        let mut tree = RunTree::new();
        tree.set_range(0, 1_000_000, a);
        tree.set(500, b);
        assert_eq!(flat(&tree), vec![run(500, a), run(1, b), run(999_499, a)]);
        assert_eq!(tree.get(499), a);
        assert_eq!(tree.get(500), b);
        assert_eq!(tree.get(501), a);
        tree.check_invariants();
        tree.set(500, a);
        assert_eq!(flat(&tree), vec![run(1_000_000, a)]);
        tree.check_invariants();
    }

    #[test]
    fn set_zero_truncates_at_tail_only() {
        let a = ts(1);
        let mut tree = RunTree::new();
        tree.set_range(0, 10, a);
        tree.set(9, Timestamp::ZERO);
        assert_eq!(tree.len(), 9);
        tree.set_range(5, 4, Timestamp::ZERO);
        assert_eq!(tree.len(), 5);
        tree.set(2, Timestamp::ZERO);
        assert_eq!(tree.len(), 5);
        assert_eq!(
            flat(&tree),
            vec![run(2, a), run(1, Timestamp::ZERO), run(2, a)]
        );
        tree.check_invariants();
    }

    #[test]
    fn set_past_end_pads() {
        let a = ts(1);
        let mut tree = RunTree::new();
        tree.set(10, a);
        assert_eq!(flat(&tree), vec![run(10, Timestamp::ZERO), run(1, a)]);
        assert_eq!(tree.len(), 11);
        tree.set(20, Timestamp::ZERO);
        assert_eq!(tree.len(), 11);
        tree.check_invariants();
    }

    #[test]
    fn insert_splits_run() {
        let a = ts(1);
        let mut tree = RunTree::new();
        tree.set_range(0, 10, a);
        tree.insert(4, 3);
        assert_eq!(
            flat(&tree),
            vec![run(4, a), run(3, Timestamp::ZERO), run(6, a)]
        );
        assert_eq!(tree.len(), 13);
        assert_eq!(tree.get(3), a);
        assert_eq!(tree.get(4), Timestamp::ZERO);
        assert_eq!(tree.get(6), Timestamp::ZERO);
        assert_eq!(tree.get(7), a);
        assert_eq!(tree.get(12), a);
        tree.check_invariants();
        let before = tree.clone();
        tree.insert(13, 5);
        tree.insert(100, 5);
        assert_eq!(tree, before);
        // next to an existing zero run, the zeros join it
        tree.insert(5, 2);
        assert_eq!(
            flat(&tree),
            vec![run(4, a), run(5, Timestamp::ZERO), run(6, a)]
        );
        tree.check_invariants();
    }

    #[test]
    fn remove_merges_and_clips() {
        let (a, b) = (ts(1), ts(2));
        let mut tree = RunTree::from_runs([run(5, a), run(3, b), run(5, a)]);
        tree.remove(5, 3);
        assert_eq!(flat(&tree), vec![run(10, a)]);
        tree.check_invariants();

        let mut tree = RunTree::from_runs([run(5, a), run(3, Timestamp::ZERO), run(5, b)]);
        tree.remove(8, 100);
        assert_eq!(flat(&tree), vec![run(5, a)]);
        assert_eq!(tree.len(), 5);
        tree.check_invariants();

        tree.remove(0, 5);
        assert!(tree.is_empty());
        assert_eq!(tree.runs().count(), 0);
        tree.check_invariants();
    }

    #[test]
    fn from_runs_normalises_and_round_trips() {
        let (a, b) = (ts(1), ts(2));
        let tree = RunTree::from_runs([
            run(0, b),
            run(2, a),
            run(3, a),
            run(0, b),
            run(1, Timestamp::ZERO),
            run(4, b),
            run(2, Timestamp::ZERO),
            run(0, a),
        ]);
        let runs = vec![run(5, a), run(1, Timestamp::ZERO), run(4, b)];
        assert_eq!(flat(&tree), runs);
        assert_eq!(tree.len(), 10);
        assert_eq!(RunTree::from_runs(runs.clone()), tree);
        tree.check_invariants();

        let decoded: RunTree = bitcode::decode(&bitcode::encode(&tree)).unwrap();
        assert_eq!(decoded, tree);
        let empty: RunTree = bitcode::decode(&bitcode::encode(&RunTree::new())).unwrap();
        assert!(empty.is_empty());
    }

    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self, bound: u32) -> u32 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((self.0 >> 33) as u32) % bound
        }
    }

    fn strip(oracle: &mut Vec<Timestamp>) {
        while oracle.last() == Some(&Timestamp::ZERO) {
            oracle.pop();
        }
    }

    #[test]
    fn matches_vec_model() {
        let pool = [Timestamp::ZERO, ts(1), ts(2), ts(3), ts(4)];
        let mut rng = Lcg(42);
        let mut tree = RunTree::new();
        let mut oracle: Vec<Timestamp> = Vec::new();
        let mut saw_internal = false;
        for _ in 0..4_000 {
            let row = rng.next(300);
            let count = if rng.next(10) == 0 {
                rng.next(200)
            } else {
                rng.next(8)
            };
            match rng.next(4) {
                0 | 1 => {
                    let stamp = pool[rng.next(pool.len() as u32) as usize];
                    tree.set_range(row, count, stamp);
                    let end = (row + count) as usize;
                    if oracle.len() < end {
                        oracle.resize(end, Timestamp::ZERO);
                    }
                    oracle[row as usize..end].fill(stamp);
                }
                2 => {
                    tree.insert(row, count);
                    if (row as usize) < oracle.len() {
                        let at = row as usize;
                        oracle.splice(at..at, std::iter::repeat_n(Timestamp::ZERO, count as usize));
                    }
                }
                _ => {
                    tree.remove(row, count);
                    let at = (row as usize).min(oracle.len());
                    let end = (at + count as usize).min(oracle.len());
                    oracle.drain(at..end);
                }
            }
            strip(&mut oracle);
            assert_eq!(tree.len() as usize, oracle.len());
            for (i, expected) in oracle.iter().enumerate() {
                assert_eq!(tree.get(i as u32), *expected, "row {i}");
            }
            for i in oracle.len()..oracle.len() + 5 {
                assert_eq!(tree.get(i as u32), Timestamp::ZERO);
            }
            tree.check_invariants();
            saw_internal |= matches!(tree.root, Node::Internal(_));
        }
        assert!(saw_internal);
    }

    #[test]
    fn runs_from_resumes_mid_tree() {
        let runs: Vec<Run> = (0..3_000u32)
            .map(|i| run(1 + i % 4, ts(u64::from(i) + 1)))
            .collect();
        let tree = RunTree::from_runs(runs);
        for row in [0, 1, 2, 3, 100, 2_501, tree.len() - 1] {
            let expected: Vec<_> = tree
                .runs()
                .skip_while(|(start, run)| start + run.len <= row)
                .collect();
            assert_eq!(
                tree.runs_from(row).collect::<Vec<_>>(),
                expected,
                "row {row}"
            );
            assert!(expected
                .first()
                .is_some_and(|(start, run)| *start <= row && row < start + run.len));
        }
        assert_eq!(tree.runs_from(tree.len()).count(), 0);
        assert_eq!(tree.runs_from(u32::MAX).count(), 0);
        assert_eq!(RunTree::new().runs_from(0).count(), 0);
    }

    #[test]
    fn deep_tree() {
        let runs: Vec<Run> = (0..5_000u32)
            .map(|i| run(1 + i % 3, ts(u64::from(i) + 1)))
            .collect();
        let mut tree = RunTree::from_runs(runs.clone());
        tree.check_invariants();
        let mut oracle: Vec<Timestamp> = runs
            .iter()
            .flat_map(|r| std::iter::repeat_n(r.ts, r.len as usize))
            .collect();
        assert_eq!(tree.len() as usize, oracle.len());
        for row in (0..tree.len()).step_by(2) {
            let stamp = ts(100_000 + u64::from(row));
            tree.set(row, stamp);
            oracle[row as usize] = stamp;
        }
        tree.check_invariants();
        assert!(matches!(&tree.root, Node::Internal(children)
            if children.iter().any(|(_, c)| matches!(c, Node::Internal(_)))));
        for row in [0, 1, 2, 777, 5_001, tree.len() - 1] {
            assert_eq!(tree.get(row), oracle[row as usize]);
        }
        for (row, expected) in oracle.iter().enumerate() {
            assert_eq!(tree.get(row as u32), *expected);
        }
    }
}
