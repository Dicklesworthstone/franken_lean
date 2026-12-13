//! Structurally shared live proof handles, persistent 32-way goal trie with
//! bounded tag-delta overlays, persistent ordered AVL metavariable map,
//! measured work counters, and streaming canonical `FLNSNP01` export.
//!
//! Separates three distinct concepts (bead `fln-live-fork-d5ii`):
//! 1. **Immutable shared payload** (`SharedProofPayload`): `Arc`-backed
//!    `PersistentGoalTree` (each `SharedGoal` shares `target: Expr` and
//!    `hypotheses: Arc<[Hypothesis]>`), bounded `TagDeltaNode` overlay,
//!    persistent ordered `PersistentOrdMap<Name, Expr>`, and `Arc<KVMap>`.
//! 2. **Live proof handle** (`LiveSnapshotHandle`): lightweight per-branch
//!    metadata (`snapshot_id`, `parent_snapshot_id`, `epoch`, `env_root`,
//!    `journal_position`, optional `expires_at_epoch`) pointing at a shared
//!    `Arc<SharedProofPayload>`. Forking performs zero full-state cloning,
//!    zero `FLNSNP01` encoding, and zero SHA-256 hashing.
//! 3. **Portable encoded snapshot** (`ExportedSnapshot` / `SnapshotEnvelope`):
//!    explicitly materialized on demand via [`SnapshotStore::export_snapshot`]
//!    or [`SnapshotStore::materialize_envelope`] with separately measured work.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use fln_core::expr::Expr;
use fln_core::name::Name;
use fln_core::options::KVMap;

use crate::snapshot::{
    McpError, McpInconclusive, McpLimits, SNAPSHOT_WIRE_MAGIC, SnapshotEnvelope, sha256,
    write_expr, write_kvmap, write_name, write_str,
};
use crate::{Goal, Hypothesis, ProofStateSnapshot};

/// Default upper bound on chained single-goal tag deltas before folding the
/// touched indices into the persistent 32-way goal trie.
pub const MAX_TAG_DELTA_DEPTH: u8 = 8;

const GOAL_BRANCH: usize = 32;
const GOAL_SHIFT: u32 = 5;
const GOAL_MASK: usize = GOAL_BRANCH - 1;

// ---------------------------------------------------------------------------
// Limits, work counters, and retention metrics
// ---------------------------------------------------------------------------

/// Explicit resource ceilings governing [`SnapshotStore`] handles, lineage
/// depth, bounded delta chains, and payload sizes (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SnapshotStoreLimits {
    pub max_snapshots: usize,
    pub max_lineage_depth: usize,
    pub max_tag_delta_depth: u8,
    pub max_goals: usize,
    pub max_mvar_assignments: usize,
}

impl Default for SnapshotStoreLimits {
    fn default() -> Self {
        Self {
            max_snapshots: 65_536,
            max_lineage_depth: 4_096,
            max_tag_delta_depth: MAX_TAG_DELTA_DEPTH,
            max_goals: 16_384,
            max_mvar_assignments: 65_536,
        }
    }
}

/// Measured work performed by a live snapshot operation or explicit export.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SnapshotWork {
    /// Internal trie / AVL / delta nodes visited during the operation.
    pub nodes_visited: usize,
    /// Goal headers or full goals copied.
    pub goals_copied: usize,
    /// Hypothesis entries copied (0 whenever `Arc<[Hypothesis]>` is shared).
    pub hypotheses_copied: usize,
    /// Metavariable entries copied along an edited AVL path.
    pub mvars_copied: usize,
    /// New delta or persistent tree nodes allocated.
    pub nodes_allocated: usize,
    /// Number of bounded tag-delta compactions triggered.
    pub compactions: usize,
    /// Canonical `FLNSNP01` wire bytes encoded (0 for live forks; >0 on export).
    pub encoded_bytes: usize,
    /// SHA-256 computations performed (0 for live forks; >0 on export).
    pub hash_calls: usize,
    /// Store-level handle/children index operations (recorded separately from payload work).
    pub index_ops: usize,
}

impl SnapshotWork {
    /// Total payload-touching work (excludes store handle-map index operations).
    #[must_use]
    pub fn payload_work_total(&self) -> usize {
        self.nodes_visited
            .saturating_add(self.goals_copied)
            .saturating_add(self.hypotheses_copied)
            .saturating_add(self.mvars_copied)
            .saturating_add(self.nodes_allocated)
            .saturating_add(self.encoded_bytes)
            .saturating_add(self.hash_calls)
    }

    pub fn merge(&mut self, other: Self) {
        self.nodes_visited = self.nodes_visited.saturating_add(other.nodes_visited);
        self.goals_copied = self.goals_copied.saturating_add(other.goals_copied);
        self.hypotheses_copied = self
            .hypotheses_copied
            .saturating_add(other.hypotheses_copied);
        self.mvars_copied = self.mvars_copied.saturating_add(other.mvars_copied);
        self.nodes_allocated = self.nodes_allocated.saturating_add(other.nodes_allocated);
        self.compactions = self.compactions.saturating_add(other.compactions);
        self.encoded_bytes = self.encoded_bytes.saturating_add(other.encoded_bytes);
        self.hash_calls = self.hash_calls.saturating_add(other.hash_calls);
        self.index_ops = self.index_ops.saturating_add(other.index_ops);
    }
}

/// Structural sharing and retention report for [`SnapshotStore`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SnapshotRetentionStats {
    pub live_snapshots: usize,
    pub unique_payloads: usize,
    pub unique_goal_trees: usize,
    pub unique_mvar_trees: usize,
    pub active_tag_delta_nodes: usize,
    pub live_children_edges: usize,
}

/// Receipt returned by measured live fork operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForkReceipt {
    pub parent_snapshot_id: u64,
    pub snapshot_id: u64,
    pub journal_position: u64,
    pub goal_count: usize,
    pub work: SnapshotWork,
}

/// Canonical portable `FLNSNP01` export produced on explicit request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedSnapshot {
    pub snapshot_id: u64,
    pub bytes: Vec<u8>,
    pub content_hash: [u8; 32],
    pub work: SnapshotWork,
}

// ---------------------------------------------------------------------------
// Immutable shared goals + persistent 32-way goal radix tree + tag deltas
// ---------------------------------------------------------------------------

/// Immutable goal payload sharing both `target` (`Expr` is `Arc`-backed) and
/// `hypotheses` (`Arc<[Hypothesis]>`) across forks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedGoal {
    pub index: u32,
    pub target: Expr,
    pub hypotheses: Arc<[Hypothesis]>,
    pub tag: Option<Arc<str>>,
}

impl SharedGoal {
    pub fn from_goal(goal: Goal) -> Self {
        Self {
            index: goal.index,
            target: goal.target,
            hypotheses: Arc::from(goal.hypotheses),
            tag: goal.tag.map(Arc::from),
        }
    }

    /// Materialize an owned [`Goal`] (explicit export/materialization path only).
    pub fn to_goal(&self, tag_override: Option<Option<&str>>, work: &mut SnapshotWork) -> Goal {
        work.goals_copied += 1;
        work.hypotheses_copied += self.hypotheses.len();
        let tag = match tag_override {
            Some(ov) => ov.map(str::to_owned),
            None => self.tag.as_deref().map(str::to_owned),
        };
        Goal {
            index: self.index,
            target: self.target.clone(),
            hypotheses: self.hypotheses.to_vec(),
            tag,
        }
    }
}

/// Zero-copy borrowed view of one goal inside a live snapshot handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GoalRef<'a> {
    pub index: u32,
    pub target: &'a Expr,
    pub hypotheses: &'a [Hypothesis],
    pub tag: Option<&'a str>,
}

#[derive(Debug, Clone)]
enum GoalTreeNode {
    Leaf(Arc<[Arc<SharedGoal>]>),
    Branch(Arc<[Arc<GoalTreeNode>]>),
}

/// Persistent 32-way radix vector of `Arc<SharedGoal>`.
///
/// Height is at most 3 at 4,096 goals ($32^3 = 32,768$) and at most 4 up to
/// 1,048,576 goals. Untouched subtrees are shared by `Arc` with zero copying.
#[derive(Debug, Clone, Default)]
struct PersistentGoalTree {
    len: usize,
    shift: u32,
    root: Option<Arc<GoalTreeNode>>,
}

impl PersistentGoalTree {
    fn from_goals(goals: Vec<Goal>, work: &mut SnapshotWork) -> Self {
        let len = goals.len();
        if len == 0 {
            return Self::default();
        }
        let shared: Vec<Arc<SharedGoal>> = goals
            .into_iter()
            .map(|g| {
                work.nodes_allocated += 1;
                Arc::new(SharedGoal::from_goal(g))
            })
            .collect();
        let mut nodes: Vec<Arc<GoalTreeNode>> = shared
            .chunks(GOAL_BRANCH)
            .map(|chunk| {
                work.nodes_allocated += 1;
                Arc::new(GoalTreeNode::Leaf(Arc::from(chunk)))
            })
            .collect();
        let mut shift = 0u32;
        while nodes.len() > 1 {
            shift += GOAL_SHIFT;
            nodes = nodes
                .chunks(GOAL_BRANCH)
                .map(|chunk| {
                    work.nodes_allocated += 1;
                    Arc::new(GoalTreeNode::Branch(Arc::from(chunk)))
                })
                .collect();
        }
        Self {
            len,
            shift,
            root: nodes.pop(),
        }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn root_ptr(&self) -> usize {
        self.root.as_ref().map_or(0, |r| Arc::as_ptr(r) as usize)
    }

    fn get(&self, idx: usize, work: &mut SnapshotWork) -> Option<&Arc<SharedGoal>> {
        if idx >= self.len {
            return None;
        }
        let mut cur = self.root.as_ref()?;
        let mut level_shift = self.shift;
        loop {
            work.nodes_visited += 1;
            let slot = (idx >> level_shift) & GOAL_MASK;
            match cur.as_ref() {
                GoalTreeNode::Leaf(items) => return items.get(slot),
                GoalTreeNode::Branch(children) => {
                    cur = children.get(slot)?;
                    level_shift -= GOAL_SHIFT;
                }
            }
        }
    }

    fn set(&self, idx: usize, goal: Arc<SharedGoal>, work: &mut SnapshotWork) -> Self {
        debug_assert!(idx < self.len);
        let Some(root) = self.root.as_ref() else {
            return self.clone();
        };
        let mut path: Vec<(usize, &Arc<[Arc<GoalTreeNode>]>)> = Vec::with_capacity(5);
        let mut cur = root;
        let mut level_shift = self.shift;
        let mut updated = loop {
            work.nodes_visited += 1;
            let slot = (idx >> level_shift) & GOAL_MASK;
            match cur.as_ref() {
                GoalTreeNode::Leaf(items) => {
                    let mut next = items.to_vec();
                    next[slot] = goal;
                    work.nodes_allocated += 1;
                    break Arc::new(GoalTreeNode::Leaf(Arc::from(next)));
                }
                GoalTreeNode::Branch(children) => {
                    path.push((slot, children));
                    cur = &children[slot];
                    level_shift -= GOAL_SHIFT;
                }
            }
        };
        while let Some((slot, children)) = path.pop() {
            let mut next = children.to_vec();
            next[slot] = updated;
            work.nodes_allocated += 1;
            updated = Arc::new(GoalTreeNode::Branch(Arc::from(next)));
        }
        Self {
            len: self.len,
            shift: self.shift,
            root: Some(updated),
        }
    }

    fn build_spine(
        shift: u32,
        goal: Arc<SharedGoal>,
        work: &mut SnapshotWork,
    ) -> Arc<GoalTreeNode> {
        work.nodes_allocated += 1;
        let mut node = Arc::new(GoalTreeNode::Leaf(Arc::from([goal])));
        let mut cur_shift = 0u32;
        while cur_shift < shift {
            cur_shift += GOAL_SHIFT;
            work.nodes_allocated += 1;
            node = Arc::new(GoalTreeNode::Branch(Arc::from([node])));
        }
        node
    }

    fn push(&self, goal: Arc<SharedGoal>, work: &mut SnapshotWork) -> Self {
        if self.len == 0 {
            work.nodes_allocated += 1;
            return Self {
                len: 1,
                shift: 0,
                root: Some(Arc::new(GoalTreeNode::Leaf(Arc::from([goal])))),
            };
        }
        let cap = 1usize.checked_shl(self.shift + GOAL_SHIFT);
        if cap == Some(self.len) {
            let old_root = self.root.clone().expect("non-empty tree has root");
            let new_spine = Self::build_spine(self.shift, goal, work);
            work.nodes_allocated += 1;
            return Self {
                len: self.len + 1,
                shift: self.shift + GOAL_SHIFT,
                root: Some(Arc::new(GoalTreeNode::Branch(Arc::from([
                    old_root, new_spine,
                ])))),
            };
        }
        let idx = self.len;
        let root = self.root.as_ref().expect("non-empty tree has root");
        let mut path: Vec<(usize, &Arc<[Arc<GoalTreeNode>]>)> = Vec::with_capacity(5);
        let mut cur = root;
        let mut level_shift = self.shift;
        let mut updated = loop {
            work.nodes_visited += 1;
            let slot = (idx >> level_shift) & GOAL_MASK;
            match cur.as_ref() {
                GoalTreeNode::Leaf(items) => {
                    let mut next = Vec::with_capacity(items.len() + 1);
                    next.extend_from_slice(items);
                    next.push(goal);
                    work.nodes_allocated += 1;
                    break Arc::new(GoalTreeNode::Leaf(Arc::from(next)));
                }
                GoalTreeNode::Branch(children) => {
                    if slot == children.len() {
                        let spine = Self::build_spine(level_shift - GOAL_SHIFT, goal, work);
                        let mut next = Vec::with_capacity(children.len() + 1);
                        next.extend_from_slice(children);
                        next.push(spine);
                        work.nodes_allocated += 1;
                        break Arc::new(GoalTreeNode::Branch(Arc::from(next)));
                    }
                    path.push((slot, children));
                    cur = &children[slot];
                    level_shift -= GOAL_SHIFT;
                }
            }
        };
        while let Some((slot, children)) = path.pop() {
            let mut next = children.to_vec();
            next[slot] = updated;
            work.nodes_allocated += 1;
            updated = Arc::new(GoalTreeNode::Branch(Arc::from(next)));
        }
        Self {
            len: self.len + 1,
            shift: self.shift,
            root: Some(updated),
        }
    }

    fn pop(&self, work: &mut SnapshotWork) -> Option<(Self, Arc<SharedGoal>)> {
        if self.len == 0 {
            return None;
        }
        if self.len == 1 {
            let item = self.get(0, work)?.clone();
            return Some((Self::default(), item));
        }
        let last_idx = self.len - 1;
        let root = self.root.as_ref()?;
        let mut path: Vec<(usize, &Arc<[Arc<GoalTreeNode>]>)> = Vec::with_capacity(5);
        let mut cur = root;
        let mut level_shift = self.shift;
        let (mut maybe_child, popped) = loop {
            work.nodes_visited += 1;
            let slot = (last_idx >> level_shift) & GOAL_MASK;
            match cur.as_ref() {
                GoalTreeNode::Leaf(items) => {
                    let popped = items[slot].clone();
                    let next_node = if items.len() == 1 {
                        None
                    } else {
                        work.nodes_allocated += 1;
                        Some(Arc::new(GoalTreeNode::Leaf(Arc::from(
                            &items[..items.len() - 1],
                        ))))
                    };
                    break (next_node, popped);
                }
                GoalTreeNode::Branch(children) => {
                    path.push((slot, children));
                    cur = &children[slot];
                    level_shift -= GOAL_SHIFT;
                }
            }
        };
        while let Some((slot, children)) = path.pop() {
            maybe_child = match maybe_child {
                Some(child) => {
                    let mut next = children.to_vec();
                    next[slot] = child;
                    work.nodes_allocated += 1;
                    Some(Arc::new(GoalTreeNode::Branch(Arc::from(next))))
                }
                None => {
                    if children.len() == 1 {
                        None
                    } else {
                        work.nodes_allocated += 1;
                        Some(Arc::new(GoalTreeNode::Branch(Arc::from(
                            &children[..children.len() - 1],
                        ))))
                    }
                }
            };
        }
        let mut new_shift = self.shift;
        let mut new_root = maybe_child;
        while new_shift > 0 {
            if let Some(ref r) = new_root
                && let GoalTreeNode::Branch(children) = r.as_ref()
                && children.len() == 1
            {
                new_root = Some(children[0].clone());
                new_shift -= GOAL_SHIFT;
                continue;
            }
            break;
        }
        Some((
            Self {
                len: self.len - 1,
                shift: new_shift,
                root: new_root,
            },
            popped,
        ))
    }

    fn iter(&self) -> GoalTreeIter<'_> {
        let mut stack = Vec::with_capacity(5);
        if let Some(ref root) = self.root {
            stack.push((root.as_ref(), 0usize));
        }
        GoalTreeIter { stack }
    }
}

struct GoalTreeIter<'a> {
    stack: Vec<(&'a GoalTreeNode, usize)>,
}

impl<'a> Iterator for GoalTreeIter<'a> {
    type Item = &'a Arc<SharedGoal>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some((node, idx)) = self.stack.last_mut() {
            match node {
                GoalTreeNode::Leaf(items) => {
                    if *idx < items.len() {
                        let out = &items[*idx];
                        *idx += 1;
                        return Some(out);
                    }
                    self.stack.pop();
                }
                GoalTreeNode::Branch(children) => {
                    if *idx < children.len() {
                        let child = children[*idx].as_ref();
                        *idx += 1;
                        self.stack.push((child, 0));
                    } else {
                        self.stack.pop();
                    }
                }
            }
        }
        None
    }
}

/// Bounded O(1) single-goal tag overlay node.
#[derive(Debug, Clone)]
struct TagDeltaNode {
    goal_index: usize,
    tag: Option<Arc<str>>,
    depth: u8,
    parent: Option<Arc<TagDeltaNode>>,
}

#[derive(Debug, Clone, Default)]
struct LiveGoals {
    tree: PersistentGoalTree,
    tag_deltas: Option<Arc<TagDeltaNode>>,
}

impl LiveGoals {
    fn from_goals(goals: Vec<Goal>, work: &mut SnapshotWork) -> Self {
        Self {
            tree: PersistentGoalTree::from_goals(goals, work),
            tag_deltas: None,
        }
    }

    fn len(&self) -> usize {
        self.tree.len()
    }

    fn delta_depth(&self) -> u8 {
        self.tag_deltas.as_ref().map_or(0, |d| d.depth)
    }

    fn goal_view(&self, idx: usize, work: &mut SnapshotWork) -> Option<GoalRef<'_>> {
        let shared = self.tree.get(idx, work)?;
        let mut cur = self.tag_deltas.as_deref();
        let mut resolved_tag = shared.tag.as_deref();
        while let Some(delta) = cur {
            work.nodes_visited += 1;
            if delta.goal_index == idx {
                resolved_tag = delta.tag.as_deref();
                break;
            }
            cur = delta.parent.as_deref();
        }
        Some(GoalRef {
            index: shared.index,
            target: &shared.target,
            hypotheses: &shared.hypotheses,
            tag: resolved_tag,
        })
    }

    fn collect_tag_overrides<'a>(
        &'a self,
        work: &mut SnapshotWork,
    ) -> BTreeMap<usize, Option<&'a str>> {
        let mut overrides: BTreeMap<usize, Option<&'a str>> = BTreeMap::new();
        let mut cur = self.tag_deltas.as_deref();
        while let Some(delta) = cur {
            work.nodes_visited += 1;
            overrides
                .entry(delta.goal_index)
                .or_insert(delta.tag.as_deref());
            cur = delta.parent.as_deref();
        }
        overrides
    }

    /// Fold all active tag deltas (at most `max_tag_delta_depth`) into the
    /// persistent 32-way goal trie, sharing every goal's `target` and
    /// `Arc<[Hypothesis]>` without copying any hypothesis or untouched goal.
    fn compact_deltas(&mut self, work: &mut SnapshotWork) {
        let Some(head) = self.tag_deltas.take() else {
            return;
        };
        let mut overrides: BTreeMap<usize, Option<Arc<str>>> = BTreeMap::new();
        let mut cur = Some(head.as_ref());
        while let Some(delta) = cur {
            work.nodes_visited += 1;
            overrides
                .entry(delta.goal_index)
                .or_insert_with(|| delta.tag.clone());
            cur = delta.parent.as_deref();
        }
        work.compactions += 1;
        for (goal_idx, new_tag) in overrides {
            if let Some(existing) = self.tree.get(goal_idx, work) {
                work.goals_copied += 1;
                work.nodes_allocated += 1;
                let updated = Arc::new(SharedGoal {
                    index: existing.index,
                    target: existing.target.clone(),
                    hypotheses: Arc::clone(&existing.hypotheses),
                    tag: new_tag,
                });
                self.tree = self.tree.set(goal_idx, updated, work);
            }
        }
    }

    fn set_goal_tag(
        &mut self,
        goal_index: usize,
        tag: Option<String>,
        max_delta_depth: u8,
        work: &mut SnapshotWork,
    ) -> Result<(), McpError> {
        if goal_index >= self.tree.len() {
            return Err(McpError::PreconditionFailed(format!(
                "goal index {goal_index} out of range (len={})",
                self.tree.len()
            )));
        }
        let new_tag: Option<Arc<str>> = tag.map(Arc::from);
        if max_delta_depth == 0 {
            self.compact_deltas(work);
            let existing = self
                .tree
                .get(goal_index, work)
                .expect("bounds checked")
                .clone();
            work.goals_copied += 1;
            work.nodes_allocated += 1;
            let updated = Arc::new(SharedGoal {
                index: existing.index,
                target: existing.target.clone(),
                hypotheses: Arc::clone(&existing.hypotheses),
                tag: new_tag,
            });
            self.tree = self.tree.set(goal_index, updated, work);
            return Ok(());
        }
        let next_depth = self.delta_depth().saturating_add(1);
        work.nodes_visited += 1;
        work.nodes_allocated += 1;
        self.tag_deltas = Some(Arc::new(TagDeltaNode {
            goal_index,
            tag: new_tag,
            depth: next_depth,
            parent: self.tag_deltas.clone(),
        }));
        if next_depth >= max_delta_depth {
            self.compact_deltas(work);
        }
        Ok(())
    }

    fn replace_goal(
        &mut self,
        goal_index: usize,
        goal: Goal,
        work: &mut SnapshotWork,
    ) -> Result<(), McpError> {
        if goal_index >= self.tree.len() {
            return Err(McpError::PreconditionFailed(format!(
                "goal index {goal_index} out of range (len={})",
                self.tree.len()
            )));
        }
        // Compact any active tag deltas first so an older tag delta on
        // `goal_index` can never shadow the newly replaced goal.
        self.compact_deltas(work);
        work.goals_copied += 1;
        work.nodes_allocated += 1;
        let shared = Arc::new(SharedGoal::from_goal(goal));
        self.tree = self.tree.set(goal_index, shared, work);
        Ok(())
    }

    fn push_goal(
        &mut self,
        goal: Goal,
        max_goals: usize,
        work: &mut SnapshotWork,
    ) -> Result<(), McpError> {
        if self.tree.len() >= max_goals {
            return Err(McpInconclusive::GoalLimit.into());
        }
        work.goals_copied += 1;
        work.nodes_allocated += 1;
        let shared = Arc::new(SharedGoal::from_goal(goal));
        self.tree = self.tree.push(shared, work);
        Ok(())
    }

    fn pop_goal(&mut self, work: &mut SnapshotWork) -> Option<Arc<SharedGoal>> {
        // Compact first so a tag delta on the popped index cannot linger and
        // shadow a subsequent `push_goal` at the same index.
        self.compact_deltas(work);
        let (next_tree, popped) = self.tree.pop(work)?;
        self.tree = next_tree;
        Some(popped)
    }
}

// ---------------------------------------------------------------------------
// Persistent ordered AVL map for `metavar_assignments: Name -> Expr`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct AvlNode<K, V> {
    key: K,
    val: V,
    height: u8,
    left: Option<Arc<AvlNode<K, V>>>,
    right: Option<Arc<AvlNode<K, V>>>,
}

#[derive(Debug, Clone)]
struct PersistentOrdMap<K, V> {
    len: usize,
    root: Option<Arc<AvlNode<K, V>>>,
}

impl<K, V> Default for PersistentOrdMap<K, V> {
    fn default() -> Self {
        Self { len: 0, root: None }
    }
}

impl<K: Ord + Clone, V: Clone> PersistentOrdMap<K, V> {
    fn from_btree(map: BTreeMap<K, V>, work: &mut SnapshotWork) -> Self {
        let entries: Vec<(K, V)> = map.into_iter().collect();
        let len = entries.len();
        let root = Self::build_balanced(&entries, work);
        Self { len, root }
    }

    fn build_balanced(entries: &[(K, V)], work: &mut SnapshotWork) -> Option<Arc<AvlNode<K, V>>> {
        if entries.is_empty() {
            return None;
        }
        let mid = entries.len() / 2;
        let left = Self::build_balanced(&entries[..mid], work);
        let right = Self::build_balanced(&entries[mid + 1..], work);
        let (key, val) = &entries[mid];
        Some(Self::make_node(key.clone(), val.clone(), left, right, work))
    }

    fn len(&self) -> usize {
        self.len
    }

    fn root_ptr(&self) -> usize {
        self.root.as_ref().map_or(0, |r| Arc::as_ptr(r) as usize)
    }

    fn node_height(node: &Option<Arc<AvlNode<K, V>>>) -> u8 {
        node.as_ref().map_or(0, |n| n.height)
    }

    fn make_node(
        key: K,
        val: V,
        left: Option<Arc<AvlNode<K, V>>>,
        right: Option<Arc<AvlNode<K, V>>>,
        work: &mut SnapshotWork,
    ) -> Arc<AvlNode<K, V>> {
        let height = 1 + Self::node_height(&left).max(Self::node_height(&right));
        work.nodes_allocated += 1;
        Arc::new(AvlNode {
            key,
            val,
            height,
            left,
            right,
        })
    }

    fn balance_factor(
        left: &Option<Arc<AvlNode<K, V>>>,
        right: &Option<Arc<AvlNode<K, V>>>,
    ) -> i16 {
        i16::from(Self::node_height(left)) - i16::from(Self::node_height(right))
    }

    fn rotate_right(node: &AvlNode<K, V>, work: &mut SnapshotWork) -> Arc<AvlNode<K, V>> {
        let l = node.left.as_ref().expect("rotate_right requires left");
        let new_right = Self::make_node(
            node.key.clone(),
            node.val.clone(),
            l.right.clone(),
            node.right.clone(),
            work,
        );
        Self::make_node(
            l.key.clone(),
            l.val.clone(),
            l.left.clone(),
            Some(new_right),
            work,
        )
    }

    fn rotate_left(node: &AvlNode<K, V>, work: &mut SnapshotWork) -> Arc<AvlNode<K, V>> {
        let r = node.right.as_ref().expect("rotate_left requires right");
        let new_left = Self::make_node(
            node.key.clone(),
            node.val.clone(),
            node.left.clone(),
            r.left.clone(),
            work,
        );
        Self::make_node(
            r.key.clone(),
            r.val.clone(),
            Some(new_left),
            r.right.clone(),
            work,
        )
    }

    fn rebalance(
        key: K,
        val: V,
        left: Option<Arc<AvlNode<K, V>>>,
        right: Option<Arc<AvlNode<K, V>>>,
        work: &mut SnapshotWork,
    ) -> Arc<AvlNode<K, V>> {
        let bf = Self::balance_factor(&left, &right);
        if bf > 1 {
            let l = left.as_ref().expect("left-heavy has left");
            if Self::balance_factor(&l.left, &l.right) < 0 {
                let rotated_left = Self::rotate_left(l, work);
                let tmp = Self::make_node(key, val, Some(rotated_left), right, work);
                Self::rotate_right(&tmp, work)
            } else {
                let tmp = Self::make_node(key, val, left, right, work);
                Self::rotate_right(&tmp, work)
            }
        } else if bf < -1 {
            let r = right.as_ref().expect("right-heavy has right");
            if Self::balance_factor(&r.left, &r.right) > 0 {
                let rotated_right = Self::rotate_right(r, work);
                let tmp = Self::make_node(key, val, left, Some(rotated_right), work);
                Self::rotate_left(&tmp, work)
            } else {
                let tmp = Self::make_node(key, val, left, right, work);
                Self::rotate_left(&tmp, work)
            }
        } else {
            Self::make_node(key, val, left, right, work)
        }
    }

    fn get(&self, key: &K, work: &mut SnapshotWork) -> Option<&V> {
        let mut cur = self.root.as_deref();
        while let Some(node) = cur {
            work.nodes_visited += 1;
            match key.cmp(&node.key) {
                Ordering::Equal => return Some(&node.val),
                Ordering::Less => cur = node.left.as_deref(),
                Ordering::Greater => cur = node.right.as_deref(),
            }
        }
        None
    }

    fn insert_rec(
        node: &Option<Arc<AvlNode<K, V>>>,
        key: K,
        val: V,
        work: &mut SnapshotWork,
    ) -> (Arc<AvlNode<K, V>>, bool) {
        let Some(cur) = node else {
            work.mvars_copied += 1;
            return (Self::make_node(key, val, None, None, work), true);
        };
        work.nodes_visited += 1;
        work.mvars_copied += 1;
        match key.cmp(&cur.key) {
            Ordering::Equal => (
                Self::make_node(key, val, cur.left.clone(), cur.right.clone(), work),
                false,
            ),
            Ordering::Less => {
                let (new_left, inserted) = Self::insert_rec(&cur.left, key, val, work);
                (
                    Self::rebalance(
                        cur.key.clone(),
                        cur.val.clone(),
                        Some(new_left),
                        cur.right.clone(),
                        work,
                    ),
                    inserted,
                )
            }
            Ordering::Greater => {
                let (new_right, inserted) = Self::insert_rec(&cur.right, key, val, work);
                (
                    Self::rebalance(
                        cur.key.clone(),
                        cur.val.clone(),
                        cur.left.clone(),
                        Some(new_right),
                        work,
                    ),
                    inserted,
                )
            }
        }
    }

    fn insert(&self, key: K, val: V, work: &mut SnapshotWork) -> (Self, bool) {
        let (new_root, inserted) = Self::insert_rec(&self.root, key, val, work);
        (
            Self {
                len: self.len + usize::from(inserted),
                root: Some(new_root),
            },
            inserted,
        )
    }

    fn pop_min(
        node: &Arc<AvlNode<K, V>>,
        work: &mut SnapshotWork,
    ) -> (K, V, Option<Arc<AvlNode<K, V>>>) {
        work.nodes_visited += 1;
        match &node.left {
            None => (node.key.clone(), node.val.clone(), node.right.clone()),
            Some(left) => {
                let (min_k, min_v, new_left) = Self::pop_min(left, work);
                work.mvars_copied += 1;
                let rebuilt = Self::rebalance(
                    node.key.clone(),
                    node.val.clone(),
                    new_left,
                    node.right.clone(),
                    work,
                );
                (min_k, min_v, Some(rebuilt))
            }
        }
    }

    fn remove_rec(
        node: &Option<Arc<AvlNode<K, V>>>,
        key: &K,
        work: &mut SnapshotWork,
    ) -> (Option<Arc<AvlNode<K, V>>>, bool) {
        let Some(cur) = node else {
            return (None, false);
        };
        work.nodes_visited += 1;
        match key.cmp(&cur.key) {
            Ordering::Less => {
                let (new_left, removed) = Self::remove_rec(&cur.left, key, work);
                if !removed {
                    return (Some(cur.clone()), false);
                }
                work.mvars_copied += 1;
                (
                    Some(Self::rebalance(
                        cur.key.clone(),
                        cur.val.clone(),
                        new_left,
                        cur.right.clone(),
                        work,
                    )),
                    true,
                )
            }
            Ordering::Greater => {
                let (new_right, removed) = Self::remove_rec(&cur.right, key, work);
                if !removed {
                    return (Some(cur.clone()), false);
                }
                work.mvars_copied += 1;
                (
                    Some(Self::rebalance(
                        cur.key.clone(),
                        cur.val.clone(),
                        cur.left.clone(),
                        new_right,
                        work,
                    )),
                    true,
                )
            }
            Ordering::Equal => match (&cur.left, &cur.right) {
                (None, r) => (r.clone(), true),
                (l, None) => (l.clone(), true),
                (Some(_), Some(right)) => {
                    let (succ_k, succ_v, new_right) = Self::pop_min(right, work);
                    work.mvars_copied += 1;
                    (
                        Some(Self::rebalance(
                            succ_k,
                            succ_v,
                            cur.left.clone(),
                            new_right,
                            work,
                        )),
                        true,
                    )
                }
            },
        }
    }

    fn remove(&self, key: &K, work: &mut SnapshotWork) -> (Self, bool) {
        let (new_root, removed) = Self::remove_rec(&self.root, key, work);
        (
            Self {
                len: self.len - usize::from(removed),
                root: new_root,
            },
            removed,
        )
    }

    fn iter(&self) -> AvlIter<'_, K, V> {
        let mut iter = AvlIter {
            stack: Vec::with_capacity(32),
        };
        iter.push_left(self.root.as_deref());
        iter
    }
}

struct AvlIter<'a, K, V> {
    stack: Vec<&'a AvlNode<K, V>>,
}

impl<'a, K, V> AvlIter<'a, K, V> {
    fn push_left(&mut self, mut node: Option<&'a AvlNode<K, V>>) {
        while let Some(n) = node {
            self.stack.push(n);
            node = n.left.as_deref();
        }
    }
}

impl<'a, K, V> Iterator for AvlIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let node = self.stack.pop()?;
        self.push_left(node.right.as_deref());
        Some((&node.key, &node.val))
    }
}

// ---------------------------------------------------------------------------
// Immutable shared proof payload + LiveSnapshotHandle + Delta / Editor API
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
struct SharedProofPayload {
    goals: LiveGoals,
    metavar_assignments: PersistentOrdMap<Name, Expr>,
    options: Arc<KVMap>,
}

/// Live structurally shared handle inside [`SnapshotStore`].
///
/// Cloning or forking shares `payload` by `Arc` with zero full-state clone and
/// zero `FLNSNP01` serialization. Canonical bytes and SHA-256 are produced
/// exclusively by [`SnapshotStore::export_snapshot`] (and cached strictly on
/// this exact immutable handle, never inherited by children).
#[derive(Debug, Clone)]
pub struct LiveSnapshotHandle {
    snapshot_id: u64,
    parent_snapshot_id: Option<u64>,
    schema_version: u32,
    epoch: u64,
    env_root: [u8; 32],
    journal_position: u64,
    expires_at_epoch: Option<u64>,
    payload: Arc<SharedProofPayload>,
    cached_export_digest: Option<[u8; 32]>,
}

/// Compatibility alias for live snapshot entries returned by [`SnapshotStore::get`].
pub type StoredSnapshot = LiveSnapshotHandle;

impl LiveSnapshotHandle {
    #[must_use]
    pub fn snapshot_id(&self) -> u64 {
        self.snapshot_id
    }

    #[must_use]
    pub fn parent_snapshot_id(&self) -> Option<u64> {
        self.parent_snapshot_id
    }

    #[must_use]
    pub fn schema_version(&self) -> u32 {
        self.schema_version
    }

    #[must_use]
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    #[must_use]
    pub fn env_root(&self) -> [u8; 32] {
        self.env_root
    }

    #[must_use]
    pub fn journal_position(&self) -> u64 {
        self.journal_position
    }

    #[must_use]
    pub fn expires_at_epoch(&self) -> Option<u64> {
        self.expires_at_epoch
    }

    #[must_use]
    pub fn is_expired_at(&self, current_epoch: u64) -> bool {
        self.expires_at_epoch
            .is_some_and(|max_ep| current_epoch > max_ep)
    }

    #[must_use]
    pub fn goal_count(&self) -> usize {
        self.payload.goals.len()
    }

    #[must_use]
    pub fn metavar_count(&self) -> usize {
        self.payload.metavar_assignments.len()
    }

    #[must_use]
    pub fn options(&self) -> &KVMap {
        &self.payload.options
    }

    #[must_use]
    pub fn tag_delta_depth(&self) -> u8 {
        self.payload.goals.delta_depth()
    }

    /// Cached canonical `FLNSNP01` SHA-256 iff [`SnapshotStore::export_snapshot`]
    /// has been explicitly run on this exact handle. Always `None` on fresh forks.
    #[must_use]
    pub fn cached_content_hash(&self) -> Option<[u8; 32]> {
        self.cached_export_digest
    }

    /// Bounded lookup of goal `idx` without cloning any goal or hypothesis.
    pub fn goal_view(&self, idx: usize) -> Option<(GoalRef<'_>, SnapshotWork)> {
        let mut work = SnapshotWork::default();
        let view = self.payload.goals.goal_view(idx, &mut work)?;
        Some((view, work))
    }

    /// Bounded O(log M) lookup of a metavariable assignment without cloning.
    pub fn metavar(&self, name: &Name) -> (Option<&Expr>, SnapshotWork) {
        let mut work = SnapshotWork::default();
        let expr = self.payload.metavar_assignments.get(name, &mut work);
        (expr, work)
    }

    #[must_use]
    pub fn shares_payload_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.payload, &other.payload)
    }

    #[must_use]
    pub fn shares_goal_tree_with(&self, other: &Self) -> bool {
        match (
            &self.payload.goals.tree.root,
            &other.payload.goals.tree.root,
        ) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    #[must_use]
    pub fn shares_mvar_tree_with(&self, other: &Self) -> bool {
        match (
            &self.payload.metavar_assignments.root,
            &other.payload.metavar_assignments.root,
        ) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    #[must_use]
    pub fn shares_options_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.payload.options, &other.payload.options)
    }

    /// Pointer identity of goal `idx`'s shared `Arc<[Hypothesis]>` slice.
    #[must_use]
    pub fn goal_hypotheses_ptr(&self, idx: usize) -> Option<usize> {
        let mut work = SnapshotWork::default();
        let g = self.payload.goals.tree.get(idx, &mut work)?;
        Some(Arc::as_ptr(&g.hypotheses) as *const Hypothesis as usize)
    }

    /// Explicitly materialize a portable owned [`SnapshotEnvelope`] under `limits`.
    pub fn materialize_envelope(
        &self,
        limits: McpLimits,
    ) -> Result<(SnapshotEnvelope, SnapshotWork), McpError> {
        let mut work = SnapshotWork::default();
        if self.payload.goals.len() > limits.max_goals {
            return Err(McpInconclusive::GoalLimit.into());
        }
        if self.payload.metavar_assignments.len() > limits.max_mvar_assignments {
            return Err(McpInconclusive::MVarLimit.into());
        }
        if self.payload.options.entries().len() > limits.max_options {
            return Err(McpInconclusive::OptionLimit.into());
        }
        let overrides = self.payload.goals.collect_tag_overrides(&mut work);
        let mut goals = Vec::with_capacity(self.payload.goals.len());
        for (idx, shared) in self.payload.goals.tree.iter().enumerate() {
            work.nodes_visited += 1;
            if shared.hypotheses.len() > limits.max_hypotheses_per_goal {
                return Err(McpInconclusive::HypothesisLimit.into());
            }
            let tag_override = overrides.get(&idx).copied();
            goals.push(shared.to_goal(tag_override, &mut work));
        }
        let mut metavar_assignments = BTreeMap::new();
        for (name, expr) in self.payload.metavar_assignments.iter() {
            work.nodes_visited += 1;
            work.mvars_copied += 1;
            metavar_assignments.insert(name.clone(), expr.clone());
        }
        let envelope = SnapshotEnvelope {
            schema_version: self.schema_version,
            epoch: self.epoch,
            parent_snapshot_id: self.parent_snapshot_id,
            snapshot: ProofStateSnapshot {
                snapshot_id: self.snapshot_id,
                goals,
                env_root: self.env_root,
                journal_position: self.journal_position,
            },
            metavar_assignments,
            options: (*self.payload.options).clone(),
        };
        Ok((envelope, work))
    }

    /// Stream canonical `FLNSNP01` bytes directly from the shared payload
    /// without allocating an intermediate `Vec<Goal>` or `BTreeMap`.
    fn encode_canonical_stream(&self, limits: McpLimits) -> Result<ExportedSnapshot, McpError> {
        let mut work = SnapshotWork::default();
        if self.payload.goals.len() > limits.max_goals {
            return Err(McpInconclusive::GoalLimit.into());
        }
        if self.payload.metavar_assignments.len() > limits.max_mvar_assignments {
            return Err(McpInconclusive::MVarLimit.into());
        }
        if self.payload.options.entries().len() > limits.max_options {
            return Err(McpInconclusive::OptionLimit.into());
        }

        let overrides = self.payload.goals.collect_tag_overrides(&mut work);
        let mut out = Vec::new();
        out.extend_from_slice(SNAPSHOT_WIRE_MAGIC);
        out.extend_from_slice(&self.schema_version.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        match self.parent_snapshot_id {
            Some(pid) => {
                out.push(1);
                out.extend_from_slice(&pid.to_le_bytes());
            }
            None => out.push(0),
        }

        out.extend_from_slice(&self.snapshot_id.to_le_bytes());
        out.extend_from_slice(&self.env_root);
        out.extend_from_slice(&self.journal_position.to_le_bytes());
        out.extend_from_slice(&(self.payload.goals.len() as u64).to_le_bytes());

        for (idx, goal) in self.payload.goals.tree.iter().enumerate() {
            work.nodes_visited += 1;
            if goal.hypotheses.len() > limits.max_hypotheses_per_goal {
                return Err(McpInconclusive::HypothesisLimit.into());
            }
            out.extend_from_slice(&goal.index.to_le_bytes());
            write_expr(&mut out, &goal.target);
            out.extend_from_slice(&(goal.hypotheses.len() as u64).to_le_bytes());
            for hyp in goal.hypotheses.iter() {
                write_name(&mut out, &hyp.name);
                write_expr(&mut out, &hyp.ty);
                match &hyp.value {
                    Some(val) => {
                        out.push(1);
                        write_expr(&mut out, val);
                    }
                    None => out.push(0),
                }
            }
            let effective_tag = overrides.get(&idx).copied().unwrap_or(goal.tag.as_deref());
            match effective_tag {
                Some(tag) => {
                    out.push(1);
                    write_str(&mut out, tag);
                }
                None => out.push(0),
            }
            if out.len().saturating_add(32) > limits.max_bytes {
                return Err(McpInconclusive::ByteLimit.into());
            }
        }

        out.extend_from_slice(&(self.payload.metavar_assignments.len() as u64).to_le_bytes());
        for (name, expr) in self.payload.metavar_assignments.iter() {
            work.nodes_visited += 1;
            write_name(&mut out, name);
            write_expr(&mut out, expr);
            if out.len().saturating_add(32) > limits.max_bytes {
                return Err(McpInconclusive::ByteLimit.into());
            }
        }

        write_kvmap(&mut out, &self.payload.options);
        if out.len().saturating_add(32) > limits.max_bytes {
            return Err(McpInconclusive::ByteLimit.into());
        }

        // Trailing SHA-256 integrity seal (matches `encode_snapshot_envelope`).
        let seal = sha256(&out);
        out.extend_from_slice(&seal);
        // Content hash over the complete `FLNSNP01` wire frame (matches `SnapshotEnvelope::content_hash`).
        let content_hash = sha256(&out);
        work.encoded_bytes = out.len();
        work.hash_calls = 2;

        Ok(ExportedSnapshot {
            snapshot_id: self.snapshot_id,
            bytes: out,
            content_hash,
            work,
        })
    }
}

/// Fast bounded delta for common proof-search fork transitions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnapshotDelta {
    /// Untouched child sharing the parent payload with zero payload work.
    None,
    /// Pure journal-position increment (`journal_position.saturating_add(delta)`).
    AdvanceJournal(u64),
    /// Explicit journal-position replacement with zero payload work.
    SetJournalPosition(u64),
    /// Header-only update of `env_root` and `journal_position` (e.g. mission commit).
    SetEnvRootAndJournal {
        env_root: [u8; 32],
        journal_position: u64,
    },
    /// Bounded single-goal tag update (O(1) delta node; auto-compacts at `max_tag_delta_depth`).
    SetGoalTag {
        goal_index: usize,
        tag: Option<String>,
    },
    /// Advance `journal_position` by `delta` and optionally set goal 0's tag
    /// (if at least one goal exists) — the exact live `fln_fork_snapshot` path.
    AdvanceJournalAndTagFirst { delta: u64, tag: Option<String> },
}

/// Scoped editor passed to [`SnapshotStore::fork`] / [`SnapshotStore::fork_measured`].
///
/// Charges strictly for the fields actually mutated: header updates touch zero
/// payload nodes, single-goal tags push a bounded O(1) delta, goal/metavar edits
/// path-copy only O(log N) persistent nodes, and store lineage fields
/// (`snapshot_id`, `parent_snapshot_id`) are structurally immutable.
#[derive(Debug)]
pub struct LiveSnapshotEditor {
    schema_version: u32,
    epoch: u64,
    env_root: [u8; 32],
    journal_position: u64,
    expires_at_epoch: Option<u64>,
    payload: Arc<SharedProofPayload>,
    limits: SnapshotStoreLimits,
    work: SnapshotWork,
}

impl LiveSnapshotEditor {
    fn from_parent(parent: &LiveSnapshotHandle, limits: SnapshotStoreLimits) -> Self {
        Self {
            schema_version: parent.schema_version,
            epoch: parent.epoch,
            env_root: parent.env_root,
            journal_position: parent.journal_position,
            expires_at_epoch: parent.expires_at_epoch,
            payload: Arc::clone(&parent.payload),
            limits,
            work: SnapshotWork::default(),
        }
    }

    #[must_use]
    pub fn journal_position(&self) -> u64 {
        self.journal_position
    }

    pub fn set_journal_position(&mut self, pos: u64) {
        self.journal_position = pos;
    }

    pub fn advance_journal(&mut self, delta: u64) {
        self.journal_position = self.journal_position.saturating_add(delta);
    }

    #[must_use]
    pub fn env_root(&self) -> [u8; 32] {
        self.env_root
    }

    pub fn set_env_root(&mut self, root: [u8; 32]) {
        self.env_root = root;
    }

    #[must_use]
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn set_epoch(&mut self, epoch: u64) {
        self.epoch = epoch;
    }

    #[must_use]
    pub fn expires_at_epoch(&self) -> Option<u64> {
        self.expires_at_epoch
    }

    pub fn set_expires_at_epoch(&mut self, expires_at_epoch: Option<u64>) {
        self.expires_at_epoch = expires_at_epoch;
    }

    #[must_use]
    pub fn goal_count(&self) -> usize {
        self.payload.goals.len()
    }

    #[must_use]
    pub fn metavar_count(&self) -> usize {
        self.payload.metavar_assignments.len()
    }

    #[must_use]
    pub fn work(&self) -> SnapshotWork {
        self.work
    }

    pub fn set_goal_tag(&mut self, goal_index: usize, tag: Option<String>) -> Result<(), McpError> {
        let payload = Arc::make_mut(&mut self.payload);
        payload.goals.set_goal_tag(
            goal_index,
            tag,
            self.limits.max_tag_delta_depth,
            &mut self.work,
        )
    }

    pub fn replace_goal(&mut self, goal_index: usize, goal: Goal) -> Result<(), McpError> {
        let payload = Arc::make_mut(&mut self.payload);
        payload.goals.replace_goal(goal_index, goal, &mut self.work)
    }

    pub fn push_goal(&mut self, goal: Goal) -> Result<(), McpError> {
        let payload = Arc::make_mut(&mut self.payload);
        payload
            .goals
            .push_goal(goal, self.limits.max_goals, &mut self.work)
    }

    pub fn pop_goal(&mut self) -> Option<Arc<SharedGoal>> {
        let payload = Arc::make_mut(&mut self.payload);
        payload.goals.pop_goal(&mut self.work)
    }

    pub fn set_metavar(&mut self, name: Name, expr: Expr) -> Result<(), McpError> {
        if self.payload.metavar_assignments.len() >= self.limits.max_mvar_assignments {
            let already_present = self
                .payload
                .metavar_assignments
                .get(&name, &mut self.work)
                .is_some();
            if !already_present {
                return Err(McpInconclusive::MVarLimit.into());
            }
        }
        let payload = Arc::make_mut(&mut self.payload);
        let (next, _) = payload
            .metavar_assignments
            .insert(name, expr, &mut self.work);
        payload.metavar_assignments = next;
        Ok(())
    }

    pub fn remove_metavar(&mut self, name: &Name) -> bool {
        let payload = Arc::make_mut(&mut self.payload);
        let (next, removed) = payload.metavar_assignments.remove(name, &mut self.work);
        payload.metavar_assignments = next;
        removed
    }

    pub fn set_options(&mut self, options: KVMap) {
        let payload = Arc::make_mut(&mut self.payload);
        payload.options = Arc::new(options);
    }

    fn apply_delta(&mut self, delta: SnapshotDelta) -> Result<(), McpError> {
        match delta {
            SnapshotDelta::None => Ok(()),
            SnapshotDelta::AdvanceJournal(d) => {
                self.advance_journal(d);
                Ok(())
            }
            SnapshotDelta::SetJournalPosition(pos) => {
                self.set_journal_position(pos);
                Ok(())
            }
            SnapshotDelta::SetEnvRootAndJournal {
                env_root,
                journal_position,
            } => {
                self.set_env_root(env_root);
                self.set_journal_position(journal_position);
                Ok(())
            }
            SnapshotDelta::SetGoalTag { goal_index, tag } => self.set_goal_tag(goal_index, tag),
            SnapshotDelta::AdvanceJournalAndTagFirst { delta, tag } => {
                self.advance_journal(delta);
                if let Some(t) = tag
                    && self.goal_count() > 0
                {
                    self.set_goal_tag(0, Some(t))?;
                }
                Ok(())
            }
        }
    }

    fn into_handle(
        self,
        snapshot_id: u64,
        parent_snapshot_id: u64,
    ) -> (LiveSnapshotHandle, SnapshotWork) {
        (
            LiveSnapshotHandle {
                snapshot_id,
                parent_snapshot_id: Some(parent_snapshot_id),
                schema_version: self.schema_version,
                epoch: self.epoch,
                env_root: self.env_root,
                journal_position: self.journal_position,
                expires_at_epoch: self.expires_at_epoch,
                payload: self.payload,
                // Fresh child handles NEVER inherit a parent's export digest.
                cached_export_digest: None,
            },
            self.work,
        )
    }
}

// ---------------------------------------------------------------------------
// Persistent O(1)-fork SnapshotStore with O(|pruned|) subtree rollback
// ---------------------------------------------------------------------------

/// Structurally shared, O(1)-fork persistent snapshot store backing Envoy
/// search trees and transactional multi-agent orchestration (§16.3).
///
/// - Untouched and position-only forks clone only one `Arc<SharedProofPayload>`
///   (zero goal/hypothesis/metavar copies, zero `FLNSNP01` encoding, zero SHA-256).
/// - Single-goal tag forks push one bounded `TagDeltaNode` (compacting into the
///   32-way persistent goal trie every `max_tag_delta_depth` steps).
/// - General mutations charge strictly for edited paths (O(log_32 G) for goals,
///   O(log_2 M) for metavariable assignments).
/// - Subtree rollback and pruning walk only the pruned subtree via a maintained
///   parent->children adjacency index.
#[derive(Debug, Clone)]
pub struct SnapshotStore {
    next_id: u64,
    current_epoch: u64,
    limits: SnapshotStoreLimits,
    entries: BTreeMap<u64, LiveSnapshotHandle>,
    children: BTreeMap<u64, Vec<u64>>,
    depths: BTreeMap<u64, usize>,
}

impl Default for SnapshotStore {
    fn default() -> Self {
        Self::new()
    }
}

impl SnapshotStore {
    pub fn new() -> Self {
        Self::with_limits(SnapshotStoreLimits::default())
    }

    pub fn with_limits(limits: SnapshotStoreLimits) -> Self {
        Self {
            next_id: 1,
            current_epoch: 0,
            limits,
            entries: BTreeMap::new(),
            children: BTreeMap::new(),
            depths: BTreeMap::new(),
        }
    }

    #[must_use]
    pub fn limits(&self) -> SnapshotStoreLimits {
        self.limits
    }

    #[must_use]
    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    pub fn set_current_epoch(&mut self, epoch: u64) {
        self.current_epoch = epoch;
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: u64) -> Option<&LiveSnapshotHandle> {
        self.entries.get(&id)
    }

    /// Fetch `id`, refusing both absent and expired handles.
    pub fn get_live(&self, id: u64) -> Result<&LiveSnapshotHandle, McpError> {
        let handle = self.entries.get(&id).ok_or(McpError::UnknownSnapshot(id))?;
        if handle.is_expired_at(self.current_epoch) {
            return Err(McpError::PreconditionFailed(format!(
                "snapshot {id} expired at epoch {} (current epoch {})",
                handle.expires_at_epoch.unwrap_or(0),
                self.current_epoch
            )));
        }
        Ok(handle)
    }

    #[must_use]
    pub fn children_of(&self, id: u64) -> &[u64] {
        self.children.get(&id).map_or(&[], Vec::as_slice)
    }

    /// Insert a root snapshot envelope without eager `FLNSNP01` serialization.
    pub fn insert_root(&mut self, envelope: SnapshotEnvelope) -> Result<u64, McpError> {
        self.insert_root_with_expiry(envelope, None)
            .map(|(id, _)| id)
    }

    /// Insert a root snapshot envelope and return both assigned ID and measured work.
    pub fn insert_root_measured(
        &mut self,
        envelope: SnapshotEnvelope,
    ) -> Result<(u64, SnapshotWork), McpError> {
        self.insert_root_with_expiry(envelope, None)
    }

    /// Insert a root snapshot envelope with an optional expiration epoch.
    pub fn insert_root_with_expiry(
        &mut self,
        envelope: SnapshotEnvelope,
        expires_at_epoch: Option<u64>,
    ) -> Result<(u64, SnapshotWork), McpError> {
        if self.entries.len() >= self.limits.max_snapshots {
            return Err(McpInconclusive::BudgetExceeded.into());
        }
        if envelope.snapshot.goals.len() > self.limits.max_goals {
            return Err(McpInconclusive::GoalLimit.into());
        }
        if envelope.metavar_assignments.len() > self.limits.max_mvar_assignments {
            return Err(McpInconclusive::MVarLimit.into());
        }
        let mut work = SnapshotWork::default();
        let (id, next_after) = if envelope.snapshot.snapshot_id == 0 {
            let assigned = self.next_id;
            work.index_ops += 1;
            if self.entries.contains_key(&assigned) {
                return Err(McpError::PreconditionFailed(
                    "snapshot id space exhausted".to_owned(),
                ));
            }
            (assigned, assigned.saturating_add(1))
        } else {
            let requested = envelope.snapshot.snapshot_id;
            work.index_ops += 1;
            if self.entries.contains_key(&requested) {
                return Err(McpError::PreconditionFailed(format!(
                    "snapshot id {requested} already exists"
                )));
            }
            (requested, self.next_id.max(requested.saturating_add(1)))
        };

        let depth = if let Some(pid) = envelope.parent_snapshot_id {
            work.index_ops += 1;
            if pid == id || !self.entries.contains_key(&pid) {
                return Err(McpError::PreconditionFailed(format!(
                    "invalid parent_snapshot_id {pid} for snapshot {id}"
                )));
            }
            let _ = self.get_live(pid)?;
            let parent_depth = self.depths.get(&pid).copied().unwrap_or(1);
            let child_depth = parent_depth.saturating_add(1);
            if child_depth > self.limits.max_lineage_depth {
                return Err(McpInconclusive::StepLimit.into());
            }
            child_depth
        } else {
            1
        };

        let payload = Arc::new(SharedProofPayload {
            goals: LiveGoals::from_goals(envelope.snapshot.goals, &mut work),
            metavar_assignments: PersistentOrdMap::from_btree(
                envelope.metavar_assignments,
                &mut work,
            ),
            options: Arc::new(envelope.options),
        });
        let handle = LiveSnapshotHandle {
            snapshot_id: id,
            parent_snapshot_id: envelope.parent_snapshot_id,
            schema_version: envelope.schema_version,
            epoch: envelope.epoch,
            env_root: envelope.snapshot.env_root,
            journal_position: envelope.snapshot.journal_position,
            expires_at_epoch,
            payload,
            cached_export_digest: None,
        };
        self.next_id = next_after;
        self.entries.insert(id, handle);
        self.depths.insert(id, depth);
        work.index_ops += 2;
        if let Some(pid) = envelope.parent_snapshot_id {
            self.children.entry(pid).or_default().push(id);
            work.index_ops += 1;
        }
        Ok((id, work))
    }

    /// Fast bounded-delta live fork (O(1) for untouched, position-only, and
    /// single-goal tag transitions; zero full-state clone or serialization).
    pub fn fork_delta(
        &mut self,
        parent_id: u64,
        delta: SnapshotDelta,
    ) -> Result<ForkReceipt, McpError> {
        self.fork_measured(parent_id, move |editor| editor.apply_delta(delta))
    }

    /// Live fork accepting a general [`LiveSnapshotEditor`] mutation closure.
    /// Charges strictly for edited paths; store lineage fields are pinned.
    pub fn fork<F>(&mut self, parent_id: u64, mutate: F) -> Result<u64, McpError>
    where
        F: FnOnce(&mut LiveSnapshotEditor),
    {
        self.fork_measured(parent_id, move |editor| {
            mutate(editor);
            Ok(())
        })
        .map(|receipt| receipt.snapshot_id)
    }

    /// Measured live fork accepting a fallible [`LiveSnapshotEditor`] closure.
    /// If `mutate` returns `Err`, no child ID is spent and store state is unchanged.
    pub fn fork_measured<F>(&mut self, parent_id: u64, mutate: F) -> Result<ForkReceipt, McpError>
    where
        F: FnOnce(&mut LiveSnapshotEditor) -> Result<(), McpError>,
    {
        if self.entries.len() >= self.limits.max_snapshots {
            return Err(McpInconclusive::BudgetExceeded.into());
        }
        let mut index_ops = 1usize;
        let parent = self.get_live(parent_id)?;
        let parent_depth = self.depths.get(&parent_id).copied().unwrap_or(1);
        index_ops += 1;
        let child_depth = parent_depth.saturating_add(1);
        if child_depth > self.limits.max_lineage_depth {
            return Err(McpInconclusive::StepLimit.into());
        }
        let child_id = self.next_id;
        index_ops += 1;
        if self.entries.contains_key(&child_id) {
            return Err(McpError::PreconditionFailed(
                "snapshot id space exhausted".to_owned(),
            ));
        }

        let mut editor = LiveSnapshotEditor::from_parent(parent, self.limits);
        mutate(&mut editor)?;
        let (handle, mut work) = editor.into_handle(child_id, parent_id);
        let journal_position = handle.journal_position;
        let goal_count = handle.goal_count();

        // Commit handle atomically only after `mutate` succeeds.
        self.next_id = child_id.saturating_add(1);
        self.entries.insert(child_id, handle);
        self.depths.insert(child_id, child_depth);
        self.children.entry(parent_id).or_default().push(child_id);
        work.index_ops = work.index_ops.saturating_add(index_ops + 3);

        Ok(ForkReceipt {
            parent_snapshot_id: parent_id,
            snapshot_id: child_id,
            journal_position,
            goal_count,
            work,
        })
    }

    /// Explicitly export canonical `FLNSNP01` wire bytes and SHA-256 for `id`
    /// under `limits`. Caches the computed digest on `id`'s immutable handle.
    pub fn export_snapshot(
        &mut self,
        id: u64,
        limits: McpLimits,
    ) -> Result<ExportedSnapshot, McpError> {
        let exported = {
            let handle = self.get_live(id)?;
            handle.encode_canonical_stream(limits)?
        };
        if let Some(handle) = self.entries.get_mut(&id) {
            handle.cached_export_digest = Some(exported.content_hash);
        }
        Ok(exported)
    }

    /// Explicitly materialize a portable owned [`SnapshotEnvelope`] for `id`.
    pub fn materialize_envelope(
        &self,
        id: u64,
        limits: McpLimits,
    ) -> Result<(SnapshotEnvelope, SnapshotWork), McpError> {
        let handle = self.get_live(id)?;
        handle.materialize_envelope(limits)
    }

    /// Return the ancestor lineage from the root down to `snapshot_id`.
    pub fn lineage(&self, snapshot_id: u64) -> Result<Vec<u64>, McpError> {
        if !self.entries.contains_key(&snapshot_id) {
            return Err(McpError::UnknownSnapshot(snapshot_id));
        }
        let mut chain = Vec::new();
        let mut cur = Some(snapshot_id);
        let mut guard = 0usize;
        while let Some(id) = cur {
            guard += 1;
            if guard > self.entries.len().saturating_add(1) {
                return Err(McpError::Encoding("cycle in snapshot lineage"));
            }
            chain.push(id);
            cur = self.entries.get(&id).and_then(|e| e.parent_snapshot_id);
        }
        chain.reverse();
        Ok(chain)
    }

    /// Remove all strict descendants of `target_id` in O(|pruned|) time,
    /// restoring `target_id` as a leaf rollback point.
    pub fn rollback_descendants(&mut self, target_id: u64) -> Result<usize, McpError> {
        if !self.entries.contains_key(&target_id) {
            return Err(McpError::UnknownSnapshot(target_id));
        }
        let mut stack = self.children.remove(&target_id).unwrap_or_default();
        let mut removed = 0usize;
        while let Some(id) = stack.pop() {
            if let Some(grand_children) = self.children.remove(&id) {
                stack.extend(grand_children);
            }
            self.depths.remove(&id);
            if self.entries.remove(&id).is_some() {
                removed += 1;
            }
        }
        Ok(removed)
    }

    /// Remove `root_id` and all of its descendants in O(|pruned|) time without
    /// disturbing sibling branches sharing an ancestor with `root_id`.
    pub fn prune_subtree(&mut self, root_id: u64) -> Result<usize, McpError> {
        let parent_id = self
            .entries
            .get(&root_id)
            .ok_or(McpError::UnknownSnapshot(root_id))?
            .parent_snapshot_id;
        let mut removed = self.rollback_descendants(root_id)?;
        if let Some(pid) = parent_id
            && let Some(siblings) = self.children.get_mut(&pid)
        {
            siblings.retain(|&cid| cid != root_id);
            if siblings.is_empty() {
                self.children.remove(&pid);
            }
        }
        self.depths.remove(&root_id);
        if self.entries.remove(&root_id).is_some() {
            removed += 1;
        }
        Ok(removed)
    }

    /// Advance `current_epoch` and prune all expired snapshots (and their
    /// descendants), returning the total number of removed snapshots.
    pub fn prune_expired(&mut self, current_epoch: u64) -> usize {
        self.current_epoch = current_epoch;
        let expired_ids: Vec<u64> = self
            .entries
            .iter()
            .filter_map(|(&id, h)| h.is_expired_at(current_epoch).then_some(id))
            .collect();
        let mut removed = 0usize;
        for id in expired_ids {
            if self.entries.contains_key(&id)
                && let Ok(n) = self.prune_subtree(id)
            {
                removed += n;
            }
        }
        removed
    }

    /// Report live sharing and post-pruning retention statistics.
    #[must_use]
    pub fn retention_stats(&self) -> SnapshotRetentionStats {
        let mut payloads = BTreeSet::new();
        let mut goal_trees = BTreeSet::new();
        let mut mvar_trees = BTreeSet::new();
        let mut delta_nodes = BTreeSet::new();
        for handle in self.entries.values() {
            payloads.insert(Arc::as_ptr(&handle.payload) as usize);
            let gt = handle.payload.goals.tree.root_ptr();
            if gt != 0 {
                goal_trees.insert(gt);
            }
            let mt = handle.payload.metavar_assignments.root_ptr();
            if mt != 0 {
                mvar_trees.insert(mt);
            }
            let mut cur = handle.payload.goals.tag_deltas.as_ref();
            while let Some(node) = cur {
                if !delta_nodes.insert(Arc::as_ptr(node) as usize) {
                    break;
                }
                cur = node.parent.as_ref();
            }
        }
        let live_children_edges: usize = self.children.values().map(Vec::len).sum();
        SnapshotRetentionStats {
            live_snapshots: self.entries.len(),
            unique_payloads: payloads.len(),
            unique_goal_trees: goal_trees.len(),
            unique_mvar_trees: mvar_trees.len(),
            active_tag_delta_nodes: delta_nodes.len(),
            live_children_edges,
        }
    }
}
