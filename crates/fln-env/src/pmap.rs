//! Persistent hash array mapped trie — the O(1)-snapshot map primitive under
//! Grimoire environments (plan §7.1).
//!
//! Structure: a HAMT over the key's 64-bit hash with 5-bit fanout. Branches
//! are bitmap-compressed 32-way nodes; the hash chunks are consumed
//! least-significant-first at shifts `0, 5, …, 60` (13 branch levels cover
//! all 64 bits), after which distinct keys can only share a leaf. Collision
//! buckets are canonically sorted inline arrays up to eight entries and
//! persistent AVL trees above that threshold.
//!
//! Persistence: every node sits behind an [`Arc`]; `clone` copies the root
//! pointer only, and [`PMap::insert`] / [`PMap::remove`] rebuild exactly the
//! path from the root to the affected leaf, sharing every other subtree with
//! the source map. A snapshot therefore costs O(1) and is immune to later
//! mutation of any other handle.
//!
//! Iteration order is trie order — ascending hash chunks, least-significant
//! chunk first — with full-hash collision buckets ordered by [`PKey`]'s
//! canonical total order. It therefore depends only on the keys present,
//! never on the insertion or scheduling history that built the map.

use std::sync::Arc;

use fln_core::diag::{ResourceReason, StructuralUnit};
use fln_core::outcome::{Inconclusive, Outcome, ResourceUsage};

/// Keys carry their own 64-bit hash and a canonical total order.
///
/// The hash must be a pure function of the key's `Eq` identity: equal keys
/// must return equal hashes. `Ord` must be consistent with `Eq`; it is the CGSE
/// tie-break for distinct keys with the same complete hash. Distinct keys may
/// collide; small collision families stay inline while larger families use a
/// structurally shared balanced tree keyed by this exact order.
///
/// `Name` uses its pinned Reference `Name.cmp` order through its `Ord`
/// implementation, never allocation address, insertion order, or randomized
/// hashing.
pub trait PKey: Clone + Eq + Ord {
    fn key_hash(&self) -> u64;
}

/// Resource envelope for one persistent insertion.
///
/// `max_collision_entries` and `max_expanded_weight` govern the target
/// full-hash family. Entry weight is supplied by the owning decoder/admission
/// boundary because a generic map cannot infer the expanded semantic weight of
/// an opaque key/value pair. `max_fresh_nodes` is checked against a
/// schedule-independent upper bound, not the history-dependent number of AVL
/// rotations an individual insertion happened to need.
///
/// The measured family total is `u128` while the limit is `u64`: the candidate total is
/// aggregated without wrapping so a refusal is REACHED, and the limit is widened for the
/// comparison so a refusal's numbers fit the shared authority type without conversion.
/// [`CollisionBudget::UNBOUNDED`] is therefore the widest REPRESENTABLE envelope, not the
/// absence of a bound — a family heavier than `u64::MAX` is refused under it, typed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CollisionBudget {
    pub max_collision_entries: usize,
    /// Denoted expanded weight allowed for one collision family.
    ///
    /// `u64`, matching [`WeightBudget`](crate::terms::WeightBudget), so a refusal's reported
    /// numbers fit the shared authority type by CONSTRUCTION rather than by conversion. The
    /// measured total stays `u128` — two entries near `u64::MAX` overflow a `u64` — and the
    /// limit is widened for the comparison. A `u128` limit above `u64::MAX` was only ever
    /// decorative: it can still be exceeded, so it never meant unbounded
    /// (bead `franken_lean-pmap-refusal-outcome-taxonomy-i1z9`).
    pub max_expanded_weight: u64,
    pub max_fresh_nodes: usize,
}

impl CollisionBudget {
    pub const UNBOUNDED: CollisionBudget = CollisionBudget {
        max_collision_entries: usize::MAX,
        max_expanded_weight: u64::MAX,
        max_fresh_nodes: usize::MAX,
    };
}

impl Default for CollisionBudget {
    fn default() -> Self {
        Self::UNBOUNDED
    }
}

/// The independently accounted dimension that refused a budgeted insertion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollisionResource {
    Entries,
    ExpandedWeight,
    FreshNodes,
}

impl CollisionResource {
    /// The D8 unit a refusal on this resource reports.
    ///
    /// Non-uniform on purpose. Entries and FreshNodes are both `ProducedNodes` — a caller
    /// reacts to either by storing fewer things — so the finer distinction stays on the
    /// report rather than growing the closed taxonomy, which is the convention
    /// `franken_lean-j8h` and `fln-extension-history-checkpoint-identity-41s` established.
    /// ExpandedWeight has its own existing unit because it is reacted to differently: a
    /// denoted-size bound is reduced by removing sharing-amplifying structure, not by
    /// storing fewer entries.
    const fn unit(self) -> StructuralUnit {
        match self {
            CollisionResource::Entries | CollisionResource::FreshNodes => {
                StructuralUnit::ProducedNodes
            }
            CollisionResource::ExpandedWeight => StructuralUnit::ExpandedWeight,
        }
    }

    /// The label a refusal carries in `progress`. Public to the crate's tests so an
    /// assertion is written in terms of the typed value rather than a duplicated string.
    #[cfg(test)]
    pub(crate) const fn as_str_for_test(self) -> &'static str {
        self.as_str()
    }

    const fn as_str(self) -> &'static str {
        match self {
            CollisionResource::Entries => "collision_entries",
            CollisionResource::ExpandedWeight => "collision_expanded_weight",
            CollisionResource::FreshNodes => "collision_fresh_nodes",
        }
    }
}

/// A collision-budget stop, in the shared FL-INV-07 vocabulary
/// (bead `franken_lean-pmap-refusal-outcome-taxonomy-i1z9`).
///
/// This replaced a bespoke `CollisionExhausted` error type. The old shape was a
/// `std::error::Error`, which meant an INCONCLUSIVE could be `?`-propagated into an
/// ordinary error path and reported as a failure — the FL-INV-07 collapse, one refactor
/// away at all times. It also carried its own `u128` numbers, which no shared consumer
/// could read without a lossy conversion.
///
/// Now: `allowed` and `observed` fit `u64` by construction, because
/// [`CollisionBudget::max_expanded_weight`] is a `u64` limit even though the measured
/// total is `u128`. The `observed` figure is a witnessed floor rather than an exact total,
/// which is what the shared type documents and what every other bounded path in this crate
/// already reports.
///
/// The finer facts — which resource, and which collision family — live on `progress`
/// rather than in new [`StructuralUnit`] variants, because a caller reacts to an entry
/// bound and a fresh-node bound the same way. `ExpandedWeight` is the exception and maps to
/// its own existing unit, because a denoted-size bound is reduced by removing
/// sharing-amplifying structure while a stored-count bound is reduced by storing fewer
/// things — genuinely different reactions.
fn collision_stop(
    resource: CollisionResource,
    allowed: u128,
    attempted: u128,
    collision_hash: u64,
) -> Inconclusive {
    let allowed_u64 = u64::try_from(allowed).unwrap_or(u64::MAX);
    Inconclusive::resource(ResourceUsage {
        reason: ResourceReason::StructuralBudget {
            unit: resource.unit(),
        },
        allowed: allowed_u64,
        // A stop must report spending past its allowance or it is not a stop;
        // `is_genuine_exhaustion` depends on it. The floor is exact whenever the attempt
        // fits `u64`, and a witnessed lower bound otherwise — never a clamp that could
        // equal `allowed`.
        observed: u64::try_from(attempted)
            .unwrap_or(u64::MAX)
            .max(allowed_u64.saturating_add(1)),
    })
    .with_progress(format!(
        "{}@collision-family/{collision_hash:016x}",
        resource.as_str()
    ))
}

/// Bits of hash consumed per branch level.
const BITS: u32 = 5;
/// Mask selecting one `BITS`-wide chunk.
const CHUNK_MASK: u64 = (1 << BITS) - 1;
/// Largest shift at which a branch may exist: chunks at shifts
/// `0, 5, …, 60` cover all 64 hash bits, so two distinct hashes always
/// diverge at some shift `<= MAX_SHIFT`.
const MAX_SHIFT: u32 = 60;
/// Maximum node-path length root→leaf: 13 branch levels plus the leaf.
const MAX_DEPTH: usize = (MAX_SHIFT / BITS) as usize + 2;
/// Inline collision families are deliberately tiny. The ninth entry promotes
/// to the persistent tree; removal back to eight entries demotes. Using the
/// same boundary in both directions makes the tier a function of cardinality,
/// never construction history.
const INLINE_COLLISION_MAX: usize = 8;

/// The `BITS`-wide hash chunk at `shift`. Total (never shifts past the word),
/// though callers only pass `shift <= MAX_SHIFT`.
fn chunk(hash: u64, shift: u32) -> u32 {
    (hash.checked_shr(shift).unwrap_or(0) & CHUNK_MASK) as u32
}

#[derive(Clone)]
struct CollisionEntry<K, V> {
    key: K,
    value: V,
    expanded_weight: u64,
}

struct CollisionNode<K, V> {
    entry: CollisionEntry<K, V>,
    left: Option<Arc<CollisionNode<K, V>>>,
    right: Option<Arc<CollisionNode<K, V>>>,
    height: u16,
    len: usize,
    expanded_weight: u128,
}

type CollisionLink<K, V> = Option<Arc<CollisionNode<K, V>>>;
type CollisionRemoval<K, V> = Option<(CollisionLink<K, V>, CollisionEntry<K, V>)>;

/// Optional Merkle subtree-digest policy parameterized on [`PMap`] (`U5`, Alien §7.10 + §11.13).
///
/// The default [`NoDigest`] policy sets `Digest = ()`, `LeafSlot = ()`, `BranchSlot = ()`, and
/// `ENABLED = false`, so every non-digest `PMap<K, V>` caller (`constants`, `extensions`,
/// `attributes`) compiles unchanged with zero extra bytes per node and zero runtime overhead.
///
/// Digest-enabled policies use lazy `OnceLock` slots inside each immutable `Node` so persistent
/// mutations (`insert`/`remove`) perform zero eager hashing and pull zero hash functions into
/// `fln_kernel::check`'s TCB call graph, while [`PMap::root_digest`] computes ONLY the
/// modified path in $O(\log_{32} N)$ (< 5 us on 50,000 declarations).
pub trait DigestPolicy<K, V> {
    type Digest: Copy + Eq + std::fmt::Debug + Send + Sync;
    type LeafSlot: Default + Send + Sync;
    type BranchSlot: Default + Send + Sync;

    /// Compile-time guard letting `NoDigest` dead-code-eliminate all hashing loops.
    const ENABLED: bool = true;

    /// Construct a fresh uncomputed leaf slot (zero work on `insert`/`remove`).
    fn new_leaf_slot() -> Self::LeafSlot {
        Self::LeafSlot::default()
    }

    /// Construct a fresh uncomputed branch slot (zero work on `insert`/`remove`).
    fn new_branch_slot() -> Self::BranchSlot {
        Self::BranchSlot::default()
    }

    /// Construct a branch slot carrying a POD copy of the previous branch's already-cached
    /// internal mini-tree (if initialized) plus the single 5-bit slot `changed_chunk` that
    /// changed — ZERO hashing happens here!
    fn updated_branch_slot(prev: &Self::BranchSlot, changed_chunk: u8) -> Self::BranchSlot {
        let _ = (prev, changed_chunk);
        Self::BranchSlot::default()
    }

    /// Construct a pre-populated leaf slot (used only for negative stale-digest mutant tests).
    fn populated_leaf_slot(digest: Self::Digest) -> Self::LeafSlot;

    /// Construct a pre-populated branch slot (used only for negative stale-digest mutant tests).
    fn populated_branch_slot(digest: Self::Digest) -> Self::BranchSlot;

    /// Read or lazily initialize a leaf slot.
    fn get_or_init_leaf(
        slot: &Self::LeafSlot,
        compute: impl FnOnce() -> Self::Digest,
    ) -> Self::Digest;

    /// Read or lazily initialize a branch slot using the optional single-slot delta hint.
    fn get_or_init_branch(
        slot: &Self::BranchSlot,
        bitmap: u32,
        get_child: impl Fn(usize) -> Self::Digest,
        child_count: usize,
    ) -> Self::Digest;

    /// Canonical digest of an empty map (distinct from any non-empty leaf or branch).
    fn empty_digest() -> Self::Digest;

    /// Canonical digest of a [`Node::Leaf`] over its `hash` and its entries visited in
    /// strictly ascending `PKey::Ord` order (independent of `CollisionBucket::Tree` AVL shape!).
    fn leaf_digest_entries<'a, I>(hash: u64, entries: I) -> Self::Digest
    where
        K: 'a,
        V: 'a,
        I: Iterator<Item = (&'a K, &'a V)>;

    /// Canonical digest of a [`Node::Branch`] computed from scratch over its occupied `bitmap`
    /// and child digests (ordered by ascending 5-bit chunk index).
    fn branch_digest(bitmap: u32, children: &[Self::Digest]) -> Self::Digest;
}

/// Zero-sized default [`DigestPolicy`] that performs no hashing and adds 0 bytes per node.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoDigest;

impl<K, V> DigestPolicy<K, V> for NoDigest {
    type Digest = ();
    type LeafSlot = ();
    type BranchSlot = ();
    const ENABLED: bool = false;

    #[inline(always)]
    fn populated_leaf_slot(_digest: ()) {}

    #[inline(always)]
    fn populated_branch_slot(_digest: ()) {}

    #[inline(always)]
    fn get_or_init_leaf(_slot: &(), _compute: impl FnOnce()) {}

    #[inline(always)]
    fn get_or_init_branch(
        _slot: &(),
        _bitmap: u32,
        _get_child: impl Fn(usize),
        _child_count: usize,
    ) {
    }

    #[inline(always)]
    fn empty_digest() {}

    #[inline(always)]
    fn leaf_digest_entries<'a, I>(_hash: u64, _entries: I)
    where
        K: 'a,
        V: 'a,
        I: Iterator<Item = (&'a K, &'a V)>,
    {
    }

    #[inline(always)]
    fn branch_digest(_bitmap: u32, _children: &[()]) {}
}

enum CollisionBucket<K, V> {
    Inline(Vec<CollisionEntry<K, V>>),
    Tree {
        root: Arc<CollisionNode<K, V>>,
        len: usize,
        expanded_weight: u128,
    },
}

struct BucketInOrderIter<'a, K, V> {
    inline: std::slice::Iter<'a, CollisionEntry<K, V>>,
    stack: Vec<&'a CollisionNode<K, V>>,
}

impl<'a, K, V> Iterator for BucketInOrderIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if let Some(entry) = self.inline.next() {
            return Some((&entry.key, &entry.value));
        }
        let node = self.stack.pop()?;
        let mut cursor = node.right.as_deref();
        while let Some(next) = cursor {
            self.stack.push(next);
            cursor = next.left.as_deref();
        }
        Some((&node.entry.key, &node.entry.value))
    }
}

impl<K, V> CollisionBucket<K, V> {
    /// Iterate entries in strictly ascending `PKey::Ord` order regardless of whether the
    /// bucket is `Inline` or an insertion-order-shaped `Tree` (AVL).
    fn iter_in_order(&self) -> BucketInOrderIter<'_, K, V> {
        match self {
            CollisionBucket::Inline(entries) => BucketInOrderIter {
                inline: entries.iter(),
                stack: Vec::new(),
            },
            CollisionBucket::Tree { root, .. } => {
                let mut stack = Vec::new();
                let mut cursor = Some(root.as_ref());
                while let Some(next) = cursor {
                    stack.push(next);
                    cursor = next.left.as_deref();
                }
                BucketInOrderIter {
                    inline: [].iter(),
                    stack,
                }
            }
        }
    }
}

impl<K: Clone, V: Clone> CollisionBucket<K, V> {
    fn clone_bucket(&self) -> Self {
        match self {
            CollisionBucket::Inline(entries) => CollisionBucket::Inline(entries.clone()),
            CollisionBucket::Tree {
                root,
                len,
                expanded_weight,
            } => CollisionBucket::Tree {
                root: Arc::clone(root),
                len: *len,
                expanded_weight: *expanded_weight,
            },
        }
    }
}

enum Node<K, V, D: DigestPolicy<K, V> = NoDigest> {
    /// Bitmap-compressed branch: bit `i` of `bitmap` is set iff chunk value
    /// `i` is occupied, and `children[popcount(bitmap below bit i)]` is that
    /// child. Invariant: `children.len() == bitmap.count_ones()`, and a
    /// branch reached at shift `s` was built at shift `<= MAX_SHIFT`.
    Branch {
        bitmap: u32,
        children: Vec<Arc<Node<K, V, D>>>,
        digest: D::BranchSlot,
    },
    /// All entries whose key hashes to exactly `hash`. Invariant: non-empty,
    /// keys pairwise distinct and canonically ordered by exact `PKey::Ord`.
    /// The representation tier is a pure function of cardinality.
    Leaf {
        hash: u64,
        bucket: CollisionBucket<K, V>,
        digest: D::LeafSlot,
    },
}

impl<K, V, D: DigestPolicy<K, V>> Node<K, V, D> {
    #[inline]
    fn digest(&self) -> D::Digest {
        if !D::ENABLED {
            return D::empty_digest();
        }
        match self {
            Node::Leaf {
                hash,
                bucket,
                digest,
            } => D::get_or_init_leaf(digest, || {
                D::leaf_digest_entries(*hash, bucket.iter_in_order())
            }),
            Node::Branch {
                bitmap,
                children,
                digest,
            } => D::get_or_init_branch(digest, *bitmap, |i| children[i].digest(), children.len()),
        }
    }

    #[inline]
    fn leaf(hash: u64, bucket: CollisionBucket<K, V>) -> Arc<Self> {
        Arc::new(Node::Leaf {
            hash,
            bucket,
            digest: D::new_leaf_slot(),
        })
    }

    #[inline]
    fn branch(bitmap: u32, children: Vec<Arc<Self>>) -> Arc<Self> {
        Arc::new(Node::Branch {
            bitmap,
            children,
            digest: D::new_branch_slot(),
        })
    }

    #[inline]
    fn branch_updated(
        bitmap: u32,
        children: Vec<Arc<Self>>,
        prev: &D::BranchSlot,
        changed_chunk: u8,
    ) -> Arc<Self> {
        Arc::new(Node::Branch {
            bitmap,
            children,
            digest: D::updated_branch_slot(prev, changed_chunk),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CollisionTier {
    Inline,
    Tree,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct MutationFacts {
    comparisons: usize,
    fresh_map_nodes: usize,
    fresh_collision_nodes: usize,
    cloned_inline_entries: usize,
    collision_entries: usize,
    expanded_weight: u128,
    tier: Option<CollisionTier>,
}

impl MutationFacts {
    #[cfg(test)]
    fn actual_fresh_nodes(self) -> usize {
        self.fresh_map_nodes
            .saturating_add(self.fresh_collision_nodes)
    }
}

fn usize_as_u128(value: usize) -> u128 {
    value as u128
}

#[cfg(test)]
fn ceil_log2(value: usize) -> usize {
    if value <= 1 {
        0
    } else {
        (usize::BITS - (value - 1).leading_zeros()) as usize
    }
}

/// Maximum possible AVL height for `cardinality` nodes.
///
/// The minimum node counts at successive heights are
/// `N(0) = 0`, `N(1) = 1`, `N(h) = 1 + N(h - 1) + N(h - 2)`. Walking that
/// recurrence avoids floating-point approximations and produces an upper bound
/// that is valid at every `usize` width. Overflow means the next height
/// requires more nodes than the platform can represent, so the current height
/// is already the platform maximum.
fn collision_tree_max_height(cardinality: usize) -> usize {
    let mut height = 0usize;
    let mut previous_minimum = 0usize;
    let mut current_minimum = 1usize;
    while current_minimum <= cardinality {
        height = height.saturating_add(1);
        let Some(next_minimum) = current_minimum
            .checked_add(previous_minimum)
            .and_then(|sum| sum.checked_add(1))
        else {
            break;
        };
        previous_minimum = current_minimum;
        current_minimum = next_minimum;
    }
    height
}

/// A persistent AVL insertion allocates once for every node on its search path
/// and at most two additional nodes for its single rebalancing site. The
/// extra one covers insertion into a missing child. This bound depends only on
/// cardinality, so a resource verdict cannot change with the insertion
/// schedule that produced the current balanced shape.
fn collision_tree_fresh_node_bound(cardinality: usize) -> usize {
    collision_tree_max_height(cardinality).saturating_add(3)
}

fn collision_height<K, V>(node: Option<&Arc<CollisionNode<K, V>>>) -> u16 {
    node.map_or(0, |node| node.height)
}

fn collision_len<K, V>(node: Option<&Arc<CollisionNode<K, V>>>) -> usize {
    node.map_or(0, |node| node.len)
}

fn collision_weight<K, V>(node: Option<&Arc<CollisionNode<K, V>>>) -> u128 {
    node.map_or(0, |node| node.expanded_weight)
}

fn collision_node<K: Clone, V: Clone>(
    entry: CollisionEntry<K, V>,
    left: Option<Arc<CollisionNode<K, V>>>,
    right: Option<Arc<CollisionNode<K, V>>>,
    facts: &mut MutationFacts,
) -> Arc<CollisionNode<K, V>> {
    facts.fresh_collision_nodes = facts.fresh_collision_nodes.saturating_add(1);
    Arc::new(CollisionNode {
        expanded_weight: u128::from(entry.expanded_weight)
            + collision_weight(left.as_ref())
            + collision_weight(right.as_ref()),
        height: 1 + collision_height(left.as_ref()).max(collision_height(right.as_ref())),
        len: 1usize
            .saturating_add(collision_len(left.as_ref()))
            .saturating_add(collision_len(right.as_ref())),
        entry,
        left,
        right,
    })
}

fn collision_balance<K: Clone, V: Clone>(
    entry: CollisionEntry<K, V>,
    left: Option<Arc<CollisionNode<K, V>>>,
    right: Option<Arc<CollisionNode<K, V>>>,
    facts: &mut MutationFacts,
) -> Arc<CollisionNode<K, V>> {
    let left_height = collision_height(left.as_ref());
    let right_height = collision_height(right.as_ref());
    if left_height > right_height.saturating_add(1) {
        let Some(left_root) = left else {
            return collision_node(entry, None, right, facts);
        };
        if collision_height(left_root.left.as_ref()) >= collision_height(left_root.right.as_ref()) {
            let new_right = collision_node(entry, left_root.right.clone(), right, facts);
            return collision_node(
                left_root.entry.clone(),
                left_root.left.clone(),
                Some(new_right),
                facts,
            );
        }
        let Some(pivot) = left_root.right.as_ref() else {
            return collision_node(entry, Some(left_root), right, facts);
        };
        let new_left = collision_node(
            left_root.entry.clone(),
            left_root.left.clone(),
            pivot.left.clone(),
            facts,
        );
        let new_right = collision_node(entry, pivot.right.clone(), right, facts);
        return collision_node(pivot.entry.clone(), Some(new_left), Some(new_right), facts);
    }
    if right_height > left_height.saturating_add(1) {
        let Some(right_root) = right else {
            return collision_node(entry, left, None, facts);
        };
        if collision_height(right_root.right.as_ref()) >= collision_height(right_root.left.as_ref())
        {
            let new_left = collision_node(entry, left, right_root.left.clone(), facts);
            return collision_node(
                right_root.entry.clone(),
                Some(new_left),
                right_root.right.clone(),
                facts,
            );
        }
        let Some(pivot) = right_root.left.as_ref() else {
            return collision_node(entry, left, Some(right_root), facts);
        };
        let new_left = collision_node(entry, left, pivot.left.clone(), facts);
        let new_right = collision_node(
            right_root.entry.clone(),
            pivot.right.clone(),
            right_root.right.clone(),
            facts,
        );
        return collision_node(pivot.entry.clone(), Some(new_left), Some(new_right), facts);
    }
    collision_node(entry, left, right, facts)
}

fn collision_find<'a, K: Ord, V>(
    root: &'a Arc<CollisionNode<K, V>>,
    key: &K,
    facts: &mut MutationFacts,
) -> Option<&'a CollisionEntry<K, V>> {
    let mut node = Some(root);
    while let Some(current) = node {
        facts.comparisons = facts.comparisons.saturating_add(1);
        match key.cmp(&current.entry.key) {
            std::cmp::Ordering::Less => node = current.left.as_ref(),
            std::cmp::Ordering::Greater => node = current.right.as_ref(),
            std::cmp::Ordering::Equal => return Some(&current.entry),
        }
    }
    None
}

fn collision_find_unprofiled<'a, K: Ord, V>(
    root: &'a Arc<CollisionNode<K, V>>,
    key: &K,
) -> Option<&'a CollisionEntry<K, V>> {
    let mut node = Some(root);
    while let Some(current) = node {
        match key.cmp(&current.entry.key) {
            std::cmp::Ordering::Less => node = current.left.as_ref(),
            std::cmp::Ordering::Greater => node = current.right.as_ref(),
            std::cmp::Ordering::Equal => return Some(&current.entry),
        }
    }
    None
}

fn collision_insert_node<K: Clone + Eq + Ord, V: Clone>(
    node: &Arc<CollisionNode<K, V>>,
    entry: CollisionEntry<K, V>,
    facts: &mut MutationFacts,
) -> (Arc<CollisionNode<K, V>>, bool) {
    facts.comparisons = facts.comparisons.saturating_add(1);
    match entry.key.cmp(&node.entry.key) {
        std::cmp::Ordering::Less => {
            let (new_left, added) = match node.left.as_ref() {
                Some(left) => collision_insert_node(left, entry, facts),
                None => (collision_node(entry, None, None, facts), true),
            };
            (
                collision_balance(
                    node.entry.clone(),
                    Some(new_left),
                    node.right.clone(),
                    facts,
                ),
                added,
            )
        }
        std::cmp::Ordering::Greater => {
            let (new_right, added) = match node.right.as_ref() {
                Some(right) => collision_insert_node(right, entry, facts),
                None => (collision_node(entry, None, None, facts), true),
            };
            (
                collision_balance(
                    node.entry.clone(),
                    node.left.clone(),
                    Some(new_right),
                    facts,
                ),
                added,
            )
        }
        std::cmp::Ordering::Equal => {
            debug_assert!(entry.key == node.entry.key);
            (
                collision_node(entry, node.left.clone(), node.right.clone(), facts),
                false,
            )
        }
    }
}

fn collision_remove_min<K: Clone, V: Clone>(
    node: &Arc<CollisionNode<K, V>>,
    facts: &mut MutationFacts,
) -> (CollisionEntry<K, V>, CollisionLink<K, V>) {
    let Some(left) = node.left.as_ref() else {
        return (node.entry.clone(), node.right.clone());
    };
    let (entry, new_left) = collision_remove_min(left, facts);
    (
        entry,
        Some(collision_balance(
            node.entry.clone(),
            new_left,
            node.right.clone(),
            facts,
        )),
    )
}

fn collision_remove_node<K: Clone + Ord, V: Clone>(
    node: &Arc<CollisionNode<K, V>>,
    key: &K,
    facts: &mut MutationFacts,
) -> CollisionRemoval<K, V> {
    facts.comparisons = facts.comparisons.saturating_add(1);
    match key.cmp(&node.entry.key) {
        std::cmp::Ordering::Less => {
            let (new_left, removed) = collision_remove_node(node.left.as_ref()?, key, facts)?;
            Some((
                Some(collision_balance(
                    node.entry.clone(),
                    new_left,
                    node.right.clone(),
                    facts,
                )),
                removed,
            ))
        }
        std::cmp::Ordering::Greater => {
            let (new_right, removed) = collision_remove_node(node.right.as_ref()?, key, facts)?;
            Some((
                Some(collision_balance(
                    node.entry.clone(),
                    node.left.clone(),
                    new_right,
                    facts,
                )),
                removed,
            ))
        }
        std::cmp::Ordering::Equal => match (&node.left, &node.right) {
            (None, None) => Some((None, node.entry.clone())),
            (Some(left), None) => Some((Some(Arc::clone(left)), node.entry.clone())),
            (None, Some(right)) => Some((Some(Arc::clone(right)), node.entry.clone())),
            (Some(left), Some(right)) => {
                let (successor, new_right) = collision_remove_min(right, facts);
                Some((
                    Some(collision_balance(
                        successor,
                        Some(Arc::clone(left)),
                        new_right,
                        facts,
                    )),
                    node.entry.clone(),
                ))
            }
        },
    }
}

fn collision_tree_from_sorted<K: Clone, V: Clone>(
    entries: &[CollisionEntry<K, V>],
    facts: &mut MutationFacts,
) -> Option<Arc<CollisionNode<K, V>>> {
    if entries.is_empty() {
        return None;
    }
    let pivot = entries.len() / 2;
    let (left_entries, right_with_pivot) = entries.split_at(pivot);
    let (pivot_entry, right_entries) = right_with_pivot.split_first()?;
    Some(collision_node(
        pivot_entry.clone(),
        collision_tree_from_sorted(left_entries, facts),
        collision_tree_from_sorted(right_entries, facts),
        facts,
    ))
}

fn collision_collect<K: Clone, V: Clone>(
    root: &Arc<CollisionNode<K, V>>,
) -> Vec<CollisionEntry<K, V>> {
    let mut entries = Vec::with_capacity(root.len);
    let mut stack = Vec::new();
    let mut cursor = Some(root.as_ref());
    while cursor.is_some() || !stack.is_empty() {
        while let Some(node) = cursor {
            stack.push(node);
            cursor = node.left.as_deref();
        }
        let Some(node) = stack.pop() else {
            break;
        };
        entries.push(node.entry.clone());
        cursor = node.right.as_deref();
    }
    entries
}

impl<K: Clone + Eq + Ord, V: Clone> CollisionBucket<K, V> {
    fn singleton(key: K, value: V, expanded_weight: u64) -> Self {
        CollisionBucket::Inline(vec![CollisionEntry {
            key,
            value,
            expanded_weight,
        }])
    }

    fn len(&self) -> usize {
        match self {
            CollisionBucket::Inline(entries) => entries.len(),
            CollisionBucket::Tree { len, .. } => *len,
        }
    }

    fn expanded_weight(&self) -> u128 {
        match self {
            CollisionBucket::Inline(entries) => entries
                .iter()
                .map(|entry| u128::from(entry.expanded_weight))
                .sum(),
            CollisionBucket::Tree {
                expanded_weight, ..
            } => *expanded_weight,
        }
    }

    fn tier(&self) -> CollisionTier {
        match self {
            CollisionBucket::Inline(_) => CollisionTier::Inline,
            CollisionBucket::Tree { .. } => CollisionTier::Tree,
        }
    }

    fn get(&self, key: &K) -> Option<&V> {
        match self {
            CollisionBucket::Inline(entries) => {
                if let [entry] = entries.as_slice() {
                    return (entry.key == *key).then_some(&entry.value);
                }
                entries
                    .binary_search_by(|entry| entry.key.cmp(key))
                    .ok()
                    .and_then(|index| entries.get(index))
                    .map(|entry| &entry.value)
            }
            CollisionBucket::Tree { root, .. } => {
                collision_find_unprofiled(root, key).map(|entry| &entry.value)
            }
        }
    }

    fn insertion_shape(
        &self,
        key: &K,
        expanded_weight: u64,
        facts: &mut MutationFacts,
    ) -> Result<(bool, usize, u128), Inconclusive> {
        let previous_weight = match self {
            CollisionBucket::Inline(entries) => {
                let result = entries.binary_search_by(|entry| {
                    facts.comparisons = facts.comparisons.saturating_add(1);
                    entry.key.cmp(key)
                });
                result
                    .ok()
                    .and_then(|index| entries.get(index))
                    .map(|entry| entry.expanded_weight)
            }
            CollisionBucket::Tree { root, .. } => {
                collision_find(root, key, facts).map(|entry| entry.expanded_weight)
            }
        };
        let added = previous_weight.is_none();
        let new_len = match self.len().checked_add(usize::from(added)) {
            Some(len) => len,
            None => {
                return Err(collision_stop(
                    CollisionResource::Entries,
                    usize_as_u128(usize::MAX),
                    usize_as_u128(usize::MAX).saturating_add(1),
                    0,
                ));
            }
        };
        let new_weight = self.expanded_weight() - u128::from(previous_weight.unwrap_or(0))
            + u128::from(expanded_weight);
        Ok((added, new_len, new_weight))
    }

    fn insert(
        &self,
        key: K,
        value: V,
        expanded_weight: u64,
        facts: &mut MutationFacts,
    ) -> (CollisionBucket<K, V>, bool) {
        let entry = CollisionEntry {
            key,
            value,
            expanded_weight,
        };
        let (bucket, added) = match self {
            CollisionBucket::Inline(entries) => {
                let mut new_entries = entries.clone();
                facts.cloned_inline_entries =
                    facts.cloned_inline_entries.saturating_add(entries.len());
                let added = match new_entries.binary_search_by(|stored| {
                    facts.comparisons = facts.comparisons.saturating_add(1);
                    stored.key.cmp(&entry.key)
                }) {
                    Ok(index) => {
                        if let Some(slot) = new_entries.get_mut(index) {
                            debug_assert!(slot.key == entry.key);
                            *slot = entry;
                            false
                        } else {
                            // Binary search only returns an in-bounds index.
                            // If that library invariant is ever violated, keep
                            // the incoming binding instead of indexing.
                            new_entries.push(entry);
                            new_entries.sort_by(|left, right| left.key.cmp(&right.key));
                            true
                        }
                    }
                    Err(index) => {
                        new_entries.insert(index, entry);
                        true
                    }
                };
                if new_entries.len() <= INLINE_COLLISION_MAX {
                    (CollisionBucket::Inline(new_entries), added)
                } else {
                    let Some(root) = collision_tree_from_sorted(&new_entries, facts) else {
                        // `new_entries` is known non-empty here. Preserve the
                        // complete family if that internal invariant is ever
                        // broken rather than indexing or dropping an entry.
                        facts.collision_entries = new_entries.len();
                        facts.expanded_weight = new_entries
                            .iter()
                            .map(|entry| u128::from(entry.expanded_weight))
                            .sum();
                        facts.tier = Some(CollisionTier::Inline);
                        return (CollisionBucket::Inline(new_entries), added);
                    };
                    (
                        CollisionBucket::Tree {
                            len: root.len,
                            expanded_weight: root.expanded_weight,
                            root,
                        },
                        added,
                    )
                }
            }
            CollisionBucket::Tree { root, .. } => {
                let (root, added) = collision_insert_node(root, entry, facts);
                (
                    CollisionBucket::Tree {
                        len: root.len,
                        expanded_weight: root.expanded_weight,
                        root,
                    },
                    added,
                )
            }
        };
        facts.collision_entries = bucket.len();
        facts.expanded_weight = bucket.expanded_weight();
        facts.tier = Some(bucket.tier());
        (bucket, added)
    }

    fn remove(&self, key: &K, facts: &mut MutationFacts) -> Option<Option<CollisionBucket<K, V>>> {
        match self {
            CollisionBucket::Inline(entries) => {
                let index = entries
                    .binary_search_by(|entry| {
                        facts.comparisons = facts.comparisons.saturating_add(1);
                        entry.key.cmp(key)
                    })
                    .ok()?;
                if entries.len() == 1 {
                    return Some(None);
                }
                facts.cloned_inline_entries = facts
                    .cloned_inline_entries
                    .saturating_add(entries.len().saturating_sub(1));
                let mut kept = Vec::with_capacity(entries.len() - 1);
                kept.extend(
                    entries
                        .iter()
                        .enumerate()
                        .filter(|(position, _)| *position != index)
                        .map(|(_, entry)| entry.clone()),
                );
                facts.collision_entries = kept.len();
                facts.expanded_weight = kept
                    .iter()
                    .map(|entry| u128::from(entry.expanded_weight))
                    .sum();
                facts.tier = Some(CollisionTier::Inline);
                Some(Some(CollisionBucket::Inline(kept)))
            }
            CollisionBucket::Tree { root, .. } => {
                let (new_root, _removed) = collision_remove_node(root, key, facts)?;
                let Some(new_root) = new_root else {
                    return Some(None);
                };
                if new_root.len <= INLINE_COLLISION_MAX {
                    let entries = collision_collect(&new_root);
                    facts.cloned_inline_entries =
                        facts.cloned_inline_entries.saturating_add(entries.len());
                    facts.collision_entries = entries.len();
                    facts.expanded_weight = entries
                        .iter()
                        .map(|entry| u128::from(entry.expanded_weight))
                        .sum();
                    facts.tier = Some(CollisionTier::Inline);
                    Some(Some(CollisionBucket::Inline(entries)))
                } else {
                    facts.collision_entries = new_root.len;
                    facts.expanded_weight = new_root.expanded_weight;
                    facts.tier = Some(CollisionTier::Tree);
                    Some(Some(CollisionBucket::Tree {
                        len: new_root.len,
                        expanded_weight: new_root.expanded_weight,
                        root: new_root,
                    }))
                }
            }
        }
    }
}

/// Persistent (immutable, structurally shared) hash map.
///
/// `clone` is O(1) (an `Arc` bump of the root); `insert` and `remove` return
/// new maps sharing all but the rebuilt root-to-leaf path with the receiver.
pub struct PMap<K: PKey, V: Clone, D: DigestPolicy<K, V> = NoDigest> {
    root: Option<Arc<Node<K, V, D>>>,
    len: usize,
}

impl<K: PKey, V: Clone> PMap<K, V, NoDigest> {
    pub fn new() -> Self {
        PMap { root: None, len: 0 }
    }
}

impl<K: PKey, V: Clone, D: DigestPolicy<K, V>> PMap<K, V, D> {
    pub fn new_with_digest() -> Self {
        PMap { root: None, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The map that has the entries of all these, whose hashes differ in the last five bits
    /// from those of every other one (`None` if they do not). What they share with it, digests
    /// among it, is not made again.
    pub fn join(parts: impl IntoIterator<Item = Self>) -> Option<Self> {
        let mut children: [Option<Arc<Node<K, V, D>>>; 32] = [const { None }; 32];
        let mut len = 0;
        for part in parts {
            len += part.len;
            let Some(root) = part.root else { continue };
            let mut put = |chunk: u32, child: Arc<Node<K, V, D>>| {
                children[chunk as usize].replace(child).is_none()
            };
            let alone = match &*root {
                Node::Leaf { hash, .. } => put(chunk(*hash, 0), Arc::clone(&root)),
                Node::Branch {
                    bitmap, children, ..
                } => (0..32)
                    .filter(|chunk| bitmap & (1 << chunk) != 0)
                    .zip(children)
                    .all(|(chunk, child)| put(chunk, Arc::clone(child))),
            };
            if !alone {
                return None;
            }
        }
        let bitmap = (children.iter().zip(0..32))
            .filter(|(child, _)| child.is_some())
            .fold(0_u32, |bitmap, (_, chunk)| bitmap | 1 << chunk);
        let mut children: Vec<_> = children.into_iter().flatten().collect();
        let root = match &children[..] {
            [] => None,
            // One leaf is a map by itself, not below a branch.
            [only] if matches!(**only, Node::Leaf { .. }) => children.pop(),
            _ => Some(Node::branch(bitmap, children)),
        };
        Some(Self { root, len })
    }

    /// Cached Merkle root digest maintained incrementally in $O(\log_{32} N)$ per
    /// persistent mutation and read here in $O(1)$.
    #[inline]
    pub fn root_digest(&self) -> D::Digest {
        match &self.root {
            None => D::empty_digest(),
            Some(node) => node.digest(),
        }
    }

    /// Independent from-scratch canonical Merkle digest recomputation (verification oracle
    /// proving cached subtree digests never drift across arbitrary insert/remove histories).
    pub fn recompute_root_digest_from_scratch(&self) -> D::Digest {
        fn walk<K: PKey, V: Clone, D: DigestPolicy<K, V>>(node: &Node<K, V, D>) -> D::Digest {
            match node {
                Node::Leaf { hash, bucket, .. } => {
                    D::leaf_digest_entries(*hash, bucket.iter_in_order())
                }
                Node::Branch {
                    bitmap, children, ..
                } => {
                    let mut child_digests = [D::empty_digest(); 32];
                    let count = children.len().min(32);
                    for (slot, child) in child_digests[..count].iter_mut().zip(children.iter()) {
                        *slot = walk(child);
                    }
                    D::branch_digest(*bitmap, &child_digests[..count])
                }
            }
        }
        match &self.root {
            None => D::empty_digest(),
            Some(node) => walk(node),
        }
    }

    /// Serialize this Merkle-augmented `PMap` into a compact binary stream
    /// preserving every precomputed branch/leaf digest so a sealed base image
    /// can restore the exact `pmap-merkle/2` trie structure without re-hashing
    /// any base constant.
    ///
    /// Nodes use length-prefixed tags `3` (branch) and `4` (leaf) so
    /// [`Self::merkle_root_merged_over_blob`] can skip untouched 32-ary
    /// subtrees in `O(1)` without hydrating the base trie.
    pub fn encode_merkle_tree(
        &self,
        out: &mut Vec<u8>,
        write_digest: &mut impl FnMut(D::Digest, &mut Vec<u8>),
        write_entry: &mut impl FnMut(&K, &V, &mut Vec<u8>),
    ) {
        fn write_node<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
            node: &Node<K, V, D>,
            out: &mut Vec<u8>,
            write_digest: &mut impl FnMut(D::Digest, &mut Vec<u8>),
            write_entry: &mut impl FnMut(&K, &V, &mut Vec<u8>),
        ) {
            match node {
                Node::Branch {
                    bitmap, children, ..
                } => {
                    out.push(3u8);
                    let len_pos = out.len();
                    out.extend_from_slice(&0u64.to_le_bytes());
                    let body_start = out.len();
                    out.extend_from_slice(&bitmap.to_le_bytes());
                    write_digest(node.digest(), out);
                    for child in children {
                        write_node(child, out, write_digest, write_entry);
                    }
                    let body_len = (out.len() - body_start) as u64;
                    out[len_pos..len_pos + 8].copy_from_slice(&body_len.to_le_bytes());
                }
                Node::Leaf { hash, bucket, .. } => {
                    out.push(4u8);
                    let len_pos = out.len();
                    out.extend_from_slice(&0u64.to_le_bytes());
                    let body_start = out.len();
                    out.extend_from_slice(&hash.to_le_bytes());
                    write_digest(node.digest(), out);
                    let count = u32::try_from(bucket.len()).unwrap_or(u32::MAX);
                    out.extend_from_slice(&count.to_le_bytes());
                    for (k, v) in bucket.iter_in_order() {
                        write_entry(k, v, out);
                    }
                    let body_len = (out.len() - body_start) as u64;
                    out[len_pos..len_pos + 8].copy_from_slice(&body_len.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.len as u64).to_le_bytes());
        match &self.root {
            None => out.push(0u8),
            Some(root) => write_node(root, out, write_digest, write_entry),
        }
    }

    /// Reconstruct a Merkle-augmented `PMap` from bytes emitted by
    /// [`Self::encode_merkle_tree`] (both legacy tags `1`/`2` and length-prefixed
    /// tags `3`/`4`), pre-populating every node's cached digest slot without
    /// re-hashing leaves or branches. Fails closed on any truncation, bad tag,
    /// framing mismatch, count mismatch, or excessive trie depth.
    pub fn decode_merkle_tree(
        bytes: &[u8],
        read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
        read_entry: &mut impl FnMut(&[u8], &mut usize) -> Result<(K, V), String>,
    ) -> Result<Self, String> {
        const MAX_TRIE_DEPTH: usize = 16;
        fn read_u8(bytes: &[u8], pos: &mut usize) -> Result<u8, String> {
            let b = *bytes
                .get(*pos)
                .ok_or_else(|| "pmap merkle blob truncated (u8)".to_owned())?;
            *pos += 1;
            Ok(b)
        }
        fn read_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, String> {
            let slice = bytes
                .get(*pos..(*pos + 4))
                .ok_or_else(|| "pmap merkle blob truncated (u32)".to_owned())?;
            *pos += 4;
            Ok(u32::from_le_bytes(slice.try_into().expect("4 bytes")))
        }
        fn read_u64(bytes: &[u8], pos: &mut usize) -> Result<u64, String> {
            let slice = bytes
                .get(*pos..(*pos + 8))
                .ok_or_else(|| "pmap merkle blob truncated (u64)".to_owned())?;
            *pos += 8;
            Ok(u64::from_le_bytes(slice.try_into().expect("8 bytes")))
        }
        fn read_node<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
            bytes: &[u8],
            pos: &mut usize,
            limit: usize,
            depth: usize,
            counted: &mut usize,
            read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
            read_entry: &mut impl FnMut(&[u8], &mut usize) -> Result<(K, V), String>,
        ) -> Result<Arc<Node<K, V, D>>, String> {
            if depth > MAX_TRIE_DEPTH {
                return Err("pmap merkle blob exceeded maximum HAMT depth".to_owned());
            }
            if *pos >= limit {
                return Err("pmap merkle blob truncated at node header".to_owned());
            }
            let tag = read_u8(bytes, pos)?;
            match tag {
                1 | 3 => {
                    let expected_end = if tag == 3 {
                        let body_len = usize::try_from(read_u64(bytes, pos)?)
                            .map_err(|_| "pmap merkle branch body_len overflow".to_owned())?;
                        let end = pos
                            .checked_add(body_len)
                            .filter(|end| *end <= limit)
                            .ok_or_else(|| {
                                "pmap merkle branch body_len out of bounds".to_owned()
                            })?;
                        Some(end)
                    } else {
                        None
                    };
                    let child_limit = expected_end.unwrap_or(limit);
                    let bitmap = read_u32(bytes, pos)?;
                    let digest = read_digest(bytes, pos)?;
                    let child_count = bitmap.count_ones() as usize;
                    let mut children = Vec::with_capacity(child_count);
                    for _ in 0..child_count {
                        children.push(read_node(
                            bytes,
                            pos,
                            child_limit,
                            depth + 1,
                            counted,
                            read_digest,
                            read_entry,
                        )?);
                    }
                    if let Some(end) = expected_end
                        && *pos != end
                    {
                        return Err("pmap merkle branch body_len mismatch".to_owned());
                    }
                    Ok(Arc::new(Node::Branch {
                        bitmap,
                        children,
                        digest: D::populated_branch_slot(digest),
                    }))
                }
                2 | 4 => {
                    let expected_end = if tag == 4 {
                        let body_len = usize::try_from(read_u64(bytes, pos)?)
                            .map_err(|_| "pmap merkle leaf body_len overflow".to_owned())?;
                        let end = pos
                            .checked_add(body_len)
                            .filter(|end| *end <= limit)
                            .ok_or_else(|| "pmap merkle leaf body_len out of bounds".to_owned())?;
                        Some(end)
                    } else {
                        None
                    };
                    let hash = read_u64(bytes, pos)?;
                    let digest = read_digest(bytes, pos)?;
                    let count = read_u32(bytes, pos)? as usize;
                    if count == 0 {
                        return Err("pmap merkle leaf has zero entries".to_owned());
                    }
                    let mut entries = Vec::with_capacity(count.min(16));
                    for _ in 0..count {
                        let (k, v) = read_entry(bytes, pos)?;
                        entries.push(CollisionEntry {
                            key: k,
                            value: v,
                            expanded_weight: 1,
                        });
                    }
                    if let Some(end) = expected_end
                        && *pos != end
                    {
                        return Err("pmap merkle leaf body_len mismatch".to_owned());
                    }
                    *counted = counted
                        .checked_add(entries.len())
                        .ok_or_else(|| "pmap merkle entry count overflow".to_owned())?;
                    let bucket = if entries.len() <= INLINE_COLLISION_MAX {
                        CollisionBucket::Inline(entries)
                    } else {
                        let mut root: CollisionLink<K, V> = None;
                        let mut dummy = MutationFacts::default();
                        for entry in entries {
                            let next = match root.as_ref() {
                                None => collision_node(entry, None, None, &mut dummy),
                                Some(node) => collision_insert_node(node, entry, &mut dummy).0,
                            };
                            root = Some(next);
                        }
                        let root = root.ok_or_else(|| "empty collision tree".to_owned())?;
                        CollisionBucket::Tree {
                            len: root.len,
                            expanded_weight: root.expanded_weight,
                            root,
                        }
                    };
                    Ok(Arc::new(Node::Leaf {
                        hash,
                        bucket,
                        digest: D::populated_leaf_slot(digest),
                    }))
                }
                _ => Err(format!("pmap merkle blob invalid node tag {tag}")),
            }
        }

        let mut pos = 0usize;
        let expected_len = usize::try_from(read_u64(bytes, &mut pos)?)
            .map_err(|_| "pmap merkle length overflow".to_owned())?;
        if expected_len == 0 {
            let tag = read_u8(bytes, &mut pos)?;
            if tag != 0 || pos != bytes.len() {
                return Err("pmap merkle empty blob malformed".to_owned());
            }
            return Ok(PMap { root: None, len: 0 });
        }
        let mut counted = 0usize;
        let root = read_node(
            bytes,
            &mut pos,
            bytes.len(),
            0,
            &mut counted,
            read_digest,
            read_entry,
        )?;
        if pos != bytes.len() || counted != expected_len {
            return Err(format!(
                "pmap merkle blob count/length mismatch: counted={counted} expected={expected_len} pos={pos}/{}",
                bytes.len()
            ));
        }
        Ok(PMap {
            root: Some(root),
            len: counted,
        })
    }

    /// Compute the exact `(merged_len, merged_root_digest)` of inserting every
    /// entry in `delta` over a length-prefixed (`tag 3/4`) Merkle blob emitted
    /// by [`Self::encode_merkle_tree`] in `O(|delta| * log_32 N)` without
    /// hydrating untouched subtrees.
    ///
    /// Fails closed on legacy unframed blobs (`tag 1/2`), truncation, bad
    /// `body_len` framing, or depth overflow so callers can cleanly fall back.
    pub fn merkle_root_merged_over_blob(
        bytes: &[u8],
        delta: &Self,
        read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
        read_entry: &mut impl FnMut(&[u8], &mut usize) -> Result<(K, V), String>,
    ) -> Result<(usize, D::Digest), String> {
        fn read_u8(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u8, String> {
            if *pos >= limit {
                return Err("pmap merkle blob truncated (u8)".to_owned());
            }
            let b = bytes[*pos];
            *pos += 1;
            Ok(b)
        }
        fn read_u32(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u32, String> {
            let end = pos
                .checked_add(4)
                .filter(|end| *end <= limit)
                .ok_or_else(|| "pmap merkle blob truncated (u32)".to_owned())?;
            let val = u32::from_le_bytes(bytes[*pos..end].try_into().expect("4 bytes"));
            *pos = end;
            Ok(val)
        }
        fn read_u64(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u64, String> {
            let end = pos
                .checked_add(8)
                .filter(|end| *end <= limit)
                .ok_or_else(|| "pmap merkle blob truncated (u64)".to_owned())?;
            let val = u64::from_le_bytes(bytes[*pos..end].try_into().expect("8 bytes"));
            *pos = end;
            Ok(val)
        }
        fn skip_and_read_digest<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
            bytes: &[u8],
            pos: &mut usize,
            limit: usize,
            read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
        ) -> Result<D::Digest, String> {
            let tag = read_u8(bytes, pos, limit)?;
            match tag {
                3 => {
                    let body_len = usize::try_from(read_u64(bytes, pos, limit)?)
                        .map_err(|_| "pmap merkle branch body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle branch body_len out of bounds".to_owned())?;
                    let _bitmap = read_u32(bytes, pos, body_end)?;
                    let digest = read_digest(bytes, pos)?;
                    if *pos > body_end {
                        return Err("pmap merkle branch digest exceeds body_len".to_owned());
                    }
                    *pos = body_end;
                    Ok(digest)
                }
                4 => {
                    let body_len = usize::try_from(read_u64(bytes, pos, limit)?)
                        .map_err(|_| "pmap merkle leaf body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle leaf body_len out of bounds".to_owned())?;
                    let _hash = read_u64(bytes, pos, body_end)?;
                    let digest = read_digest(bytes, pos)?;
                    if *pos > body_end {
                        return Err("pmap merkle leaf digest exceeds body_len".to_owned());
                    }
                    *pos = body_end;
                    Ok(digest)
                }
                1 | 2 => Err("pmap merkle blob uses legacy unframed tags".to_owned()),
                _ => Err(format!("pmap merkle blob invalid node tag {tag}")),
            }
        }
        fn build_subtree_from_overlay<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
            shift: u32,
            overlay: &[(u64, &K, &V)],
        ) -> (D::Digest, usize) {
            let (h0, k0, v0) = overlay[0];
            let mut node =
                Node::<K, V, D>::leaf(h0, CollisionBucket::singleton(k0.clone(), v0.clone(), 1));
            let mut facts = MutationFacts::default();
            let mut added = 1usize;
            for &(h, k, v) in &overlay[1..] {
                let (next, is_new) =
                    insert_rec(&node, shift, h, k.clone(), v.clone(), 1, &mut facts);
                node = next;
                added += usize::from(is_new);
            }
            (node.digest(), added)
        }
        fn merge_node<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
            bytes: &[u8],
            pos: &mut usize,
            limit: usize,
            shift: u32,
            overlay: &[(u64, &K, &V)],
            read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
            read_entry: &mut impl FnMut(&[u8], &mut usize) -> Result<(K, V), String>,
        ) -> Result<(D::Digest, usize), String> {
            if shift > MAX_SHIFT + BITS {
                return Err("pmap merkle blob exceeded maximum HAMT depth".to_owned());
            }
            if overlay.is_empty() {
                return Ok((
                    skip_and_read_digest::<K, V, D>(bytes, pos, limit, read_digest)?,
                    0,
                ));
            }
            let tag = read_u8(bytes, pos, limit)?;
            match tag {
                3 => {
                    if shift > MAX_SHIFT {
                        return Err("pmap merkle branch exceeded maximum shift".to_owned());
                    }
                    let body_len = usize::try_from(read_u64(bytes, pos, limit)?)
                        .map_err(|_| "pmap merkle branch body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle branch body_len out of bounds".to_owned())?;
                    let base_bitmap = read_u32(bytes, pos, body_end)?;
                    let _old_digest = read_digest(bytes, pos)?;
                    if *pos > body_end {
                        return Err("pmap merkle branch digest exceeds body_len".to_owned());
                    }

                    let mut overlay_mask = 0u32;
                    let mut bucket_counts = [0usize; 32];
                    for &(h, _, _) in overlay {
                        let c = chunk(h, shift) as usize;
                        overlay_mask |= 1u32 << c;
                        bucket_counts[c] += 1;
                    }
                    let merged_bitmap = base_bitmap | overlay_mask;
                    let mut child_digests = [D::empty_digest(); 32];
                    let mut child_idx = 0usize;
                    let mut total_added = 0usize;
                    let mut sub_scratch: Vec<(u64, &K, &V)> = Vec::new();
                    let mut rem = merged_bitmap;
                    while rem != 0 {
                        let c = rem.trailing_zeros() as usize;
                        rem &= rem - 1;
                        let bit = 1u32 << c;
                        let in_base = (base_bitmap & bit) != 0;
                        let in_overlay = (overlay_mask & bit) != 0;
                        match (in_base, in_overlay) {
                            (true, false) => {
                                child_digests[child_idx] = skip_and_read_digest::<K, V, D>(
                                    bytes,
                                    pos,
                                    body_end,
                                    read_digest,
                                )?;
                            }
                            (true, true) => {
                                let sub_slice = if overlay.len() == 1 {
                                    overlay
                                } else {
                                    sub_scratch.clear();
                                    sub_scratch.reserve(bucket_counts[c]);
                                    for &item in overlay {
                                        if chunk(item.0, shift) as usize == c {
                                            sub_scratch.push(item);
                                        }
                                    }
                                    sub_scratch.as_slice()
                                };
                                let (d, added) = merge_node::<K, V, D>(
                                    bytes,
                                    pos,
                                    body_end,
                                    shift + BITS,
                                    sub_slice,
                                    read_digest,
                                    read_entry,
                                )?;
                                child_digests[child_idx] = d;
                                total_added += added;
                            }
                            (false, true) => {
                                let sub_slice = if overlay.len() == 1 {
                                    overlay
                                } else {
                                    sub_scratch.clear();
                                    sub_scratch.reserve(bucket_counts[c]);
                                    for &item in overlay {
                                        if chunk(item.0, shift) as usize == c {
                                            sub_scratch.push(item);
                                        }
                                    }
                                    sub_scratch.as_slice()
                                };
                                let (d, added) =
                                    build_subtree_from_overlay::<K, V, D>(shift + BITS, sub_slice);
                                child_digests[child_idx] = d;
                                total_added += added;
                            }
                            (false, false) => {}
                        }
                        child_idx += 1;
                    }
                    if *pos != body_end {
                        return Err("pmap merkle branch body_len mismatch".to_owned());
                    }
                    Ok((
                        D::branch_digest(merged_bitmap, &child_digests[..child_idx]),
                        total_added,
                    ))
                }
                4 => {
                    let body_len = usize::try_from(read_u64(bytes, pos, limit)?)
                        .map_err(|_| "pmap merkle leaf body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle leaf body_len out of bounds".to_owned())?;
                    let leaf_hash = read_u64(bytes, pos, body_end)?;
                    let leaf_digest = read_digest(bytes, pos)?;
                    let count = read_u32(bytes, pos, body_end)? as usize;
                    if count == 0 {
                        return Err("pmap merkle leaf has zero entries".to_owned());
                    }
                    let mut entries = Vec::with_capacity(count.min(16));
                    for _ in 0..count {
                        let (k, v) = read_entry(bytes, pos)?;
                        if *pos > body_end {
                            return Err("pmap merkle leaf entry exceeds body_len".to_owned());
                        }
                        entries.push(CollisionEntry {
                            key: k,
                            value: v,
                            expanded_weight: 1,
                        });
                    }
                    if *pos != body_end {
                        return Err("pmap merkle leaf body_len mismatch".to_owned());
                    }
                    let bucket = if entries.len() <= INLINE_COLLISION_MAX {
                        CollisionBucket::Inline(entries)
                    } else {
                        let mut root: CollisionLink<K, V> = None;
                        let mut dummy = MutationFacts::default();
                        for entry in entries {
                            let next = match root.as_ref() {
                                None => collision_node(entry, None, None, &mut dummy),
                                Some(node) => collision_insert_node(node, entry, &mut dummy).0,
                            };
                            root = Some(next);
                        }
                        let root = root.ok_or_else(|| "empty collision tree".to_owned())?;
                        CollisionBucket::Tree {
                            len: root.len,
                            expanded_weight: root.expanded_weight,
                            root,
                        }
                    };
                    let mut node = Arc::new(Node::<K, V, D>::Leaf {
                        hash: leaf_hash,
                        bucket,
                        digest: D::populated_leaf_slot(leaf_digest),
                    });
                    let mut facts = MutationFacts::default();
                    let mut total_added = 0usize;
                    for &(h, k, v) in overlay {
                        let (next, is_new) =
                            insert_rec(&node, shift, h, k.clone(), v.clone(), 1, &mut facts);
                        node = next;
                        total_added += usize::from(is_new);
                    }
                    Ok((node.digest(), total_added))
                }
                1 | 2 => Err("pmap merkle blob uses legacy unframed tags".to_owned()),
                _ => Err(format!("pmap merkle blob invalid node tag {tag}")),
            }
        }

        let mut pos = 0usize;
        let base_len = usize::try_from(read_u64(bytes, &mut pos, bytes.len())?)
            .map_err(|_| "pmap merkle length overflow".to_owned())?;
        if base_len == 0 {
            let tag = read_u8(bytes, &mut pos, bytes.len())?;
            if tag != 0 || pos != bytes.len() {
                return Err("pmap merkle empty blob malformed".to_owned());
            }
            return Ok((delta.len(), delta.root_digest()));
        }
        if delta.is_empty() {
            let digest =
                skip_and_read_digest::<K, V, D>(bytes, &mut pos, bytes.len(), read_digest)?;
            if pos != bytes.len() {
                return Err("pmap merkle blob trailing bytes".to_owned());
            }
            return Ok((base_len, digest));
        }
        let overlay: Vec<(u64, &K, &V)> = delta.iter().map(|(k, v)| (k.key_hash(), k, v)).collect();
        let (root_digest, added) = merge_node::<K, V, D>(
            bytes,
            &mut pos,
            bytes.len(),
            0,
            &overlay,
            read_digest,
            read_entry,
        )?;
        if pos != bytes.len() {
            return Err("pmap merkle blob trailing bytes".to_owned());
        }
        let merged_len = base_len
            .checked_add(added)
            .ok_or_else(|| "pmap merkle merged length overflow".to_owned())?;
        Ok((merged_len, root_digest))
    }

    /// Look up a single `key` directly inside a length-prefixed (`tag 3/4`)
    /// Merkle blob emitted by [`Self::encode_merkle_tree`] in `O(log_32 N)`
    /// without hydrating the tree or decoding unrelated entries.
    ///
    /// Fails closed on legacy unframed blobs (`tag 1/2`), truncation, or bad
    /// `body_len` framing so callers can cleanly fall back.
    pub fn lookup_in_merkle_blob(
        bytes: &[u8],
        key: &K,
        read_digest: &mut impl FnMut(&[u8], &mut usize) -> Result<D::Digest, String>,
        read_entry: &mut impl FnMut(&[u8], &mut usize) -> Result<(K, V), String>,
    ) -> Result<Option<V>, String> {
        fn read_u8(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u8, String> {
            if *pos >= limit {
                return Err("pmap merkle blob truncated (u8)".to_owned());
            }
            let b = bytes[*pos];
            *pos += 1;
            Ok(b)
        }
        fn read_u32(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u32, String> {
            let end = pos
                .checked_add(4)
                .filter(|end| *end <= limit)
                .ok_or_else(|| "pmap merkle blob truncated (u32)".to_owned())?;
            let val = u32::from_le_bytes(bytes[*pos..end].try_into().expect("4 bytes"));
            *pos = end;
            Ok(val)
        }
        fn read_u64(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<u64, String> {
            let end = pos
                .checked_add(8)
                .filter(|end| *end <= limit)
                .ok_or_else(|| "pmap merkle blob truncated (u64)".to_owned())?;
            let val = u64::from_le_bytes(bytes[*pos..end].try_into().expect("8 bytes"));
            *pos = end;
            Ok(val)
        }
        fn skip_framed_node(bytes: &[u8], pos: &mut usize, limit: usize) -> Result<(), String> {
            let tag = read_u8(bytes, pos, limit)?;
            match tag {
                3 | 4 => {
                    let body_len = usize::try_from(read_u64(bytes, pos, limit)?)
                        .map_err(|_| "pmap merkle node body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle node body_len out of bounds".to_owned())?;
                    *pos = body_end;
                    Ok(())
                }
                1 | 2 => Err("pmap merkle blob uses legacy unframed tags".to_owned()),
                _ => Err(format!("pmap merkle blob invalid node tag {tag}")),
            }
        }

        let mut pos = 0usize;
        let base_len = usize::try_from(read_u64(bytes, &mut pos, bytes.len())?)
            .map_err(|_| "pmap merkle length overflow".to_owned())?;
        if base_len == 0 {
            let tag = read_u8(bytes, &mut pos, bytes.len())?;
            if tag != 0 || pos != bytes.len() {
                return Err("pmap merkle empty blob malformed".to_owned());
            }
            return Ok(None);
        }

        let key_hash = key.key_hash();
        let mut limit = bytes.len();
        let mut shift = 0u32;
        loop {
            if shift > MAX_SHIFT + BITS {
                return Err("pmap merkle blob exceeded maximum HAMT depth".to_owned());
            }
            let tag = read_u8(bytes, &mut pos, limit)?;
            match tag {
                3 => {
                    if shift > MAX_SHIFT {
                        return Err("pmap merkle branch exceeded maximum shift".to_owned());
                    }
                    let body_len = usize::try_from(read_u64(bytes, &mut pos, limit)?)
                        .map_err(|_| "pmap merkle branch body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle branch body_len out of bounds".to_owned())?;
                    let bitmap = read_u32(bytes, &mut pos, body_end)?;
                    let _digest = read_digest(bytes, &mut pos)?;
                    if pos > body_end {
                        return Err("pmap merkle branch digest exceeds body_len".to_owned());
                    }
                    let c = chunk(key_hash, shift);
                    let bit = 1u32 << c;
                    if (bitmap & bit) == 0 {
                        return Ok(None);
                    }
                    let preceding = (bitmap & (bit - 1)).count_ones();
                    for _ in 0..preceding {
                        skip_framed_node(bytes, &mut pos, body_end)?;
                    }
                    limit = body_end;
                    shift += BITS;
                }
                4 => {
                    let body_len = usize::try_from(read_u64(bytes, &mut pos, limit)?)
                        .map_err(|_| "pmap merkle leaf body_len overflow".to_owned())?;
                    let body_end = pos
                        .checked_add(body_len)
                        .filter(|end| *end <= limit)
                        .ok_or_else(|| "pmap merkle leaf body_len out of bounds".to_owned())?;
                    let leaf_hash = read_u64(bytes, &mut pos, body_end)?;
                    if leaf_hash != key_hash {
                        return Ok(None);
                    }
                    let _digest = read_digest(bytes, &mut pos)?;
                    if pos > body_end {
                        return Err("pmap merkle leaf digest exceeds body_len".to_owned());
                    }
                    let count = read_u32(bytes, &mut pos, body_end)? as usize;
                    if count == 0 {
                        return Err("pmap merkle leaf has zero entries".to_owned());
                    }
                    for _ in 0..count {
                        let (k, v) = read_entry(bytes, &mut pos)?;
                        if pos > body_end {
                            return Err("pmap merkle leaf entry exceeds body_len".to_owned());
                        }
                        if &k == key {
                            return Ok(Some(v));
                        }
                    }
                    return Ok(None);
                }
                1 | 2 => return Err("pmap merkle blob uses legacy unframed tags".to_owned()),
                _ => return Err(format!("pmap merkle blob invalid node tag {tag}")),
            }
        }
    }

    /// Deliberate negative-control mutant (`U5-T`): inserts `key -> value` cleanly into the
    /// subtree while keeping the root `Node::Branch`'s stale cached digest untouched.
    pub fn insert_with_stale_parent_digest_mutant(&self, key: K, value: V) -> Self {
        let updated = self.insert(key, value);
        let Some(old_root) = &self.root else {
            return updated;
        };
        let old_digest = old_root.digest();
        let Some(new_root) = &updated.root else {
            return updated;
        };
        let poisoned = match new_root.as_ref() {
            Node::Branch {
                bitmap, children, ..
            } => Arc::new(Node::Branch {
                bitmap: *bitmap,
                children: children.clone(),
                digest: D::populated_branch_slot(old_digest),
            }),
            Node::Leaf { hash, bucket, .. } => Arc::new(Node::Leaf {
                hash: *hash,
                bucket: bucket.clone_bucket(),
                digest: D::populated_leaf_slot(old_digest),
            }),
        };
        PMap {
            root: Some(poisoned),
            len: updated.len,
        }
    }

    /// Drop a large uniquely-owned trie in parallel across up to `max_threads`
    /// worker threads. Returns immediately without spawning threads when the map
    /// is small, shared at the root, or has fewer than 8 uniquely-owned
    /// top-level subtrees (so incremental worker copies pay ~10ns).
    pub fn drop_parallel_if_unique(mut self, max_threads: usize)
    where
        K: Send + Sync,
        V: Send + Sync,
    {
        if max_threads <= 1 || self.len < 32_768 {
            return;
        }
        let Some(root) = self.root.take() else {
            return;
        };
        let Some(Node::Branch { children, .. }) = Arc::into_inner(root) else {
            return;
        };
        let unique_children = children
            .iter()
            .filter(|child| Arc::strong_count(child) == 1)
            .count();
        if unique_children < 8 || unique_children.saturating_mul(2) < children.len() {
            return;
        }
        // Sample up to 4 uniquely-owned top-level branch children so incremental
        // batch commits that path-copied many top-level slots (while still
        // sharing 95%+ of depth-2 subtrees) never spawn teardown threads.
        let mut sampled_grandchildren = 0usize;
        let mut unique_grandchildren = 0usize;
        let mut sampled_branches = 0usize;
        for child in &children {
            if Arc::strong_count(child) != 1 {
                continue;
            }
            if let Node::Branch {
                children: grand, ..
            } = child.as_ref()
            {
                sampled_grandchildren += grand.len();
                unique_grandchildren +=
                    grand.iter().filter(|gc| Arc::strong_count(gc) == 1).count();
                sampled_branches += 1;
                if sampled_branches >= 4 {
                    break;
                }
            }
        }
        if sampled_branches > 0
            && (unique_grandchildren < 8
                || unique_grandchildren.saturating_mul(2) < sampled_grandchildren)
        {
            return;
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            if std::thread::panicking() {
                return;
            }
            let workers = max_threads.min(children.len()).min(16);
            let chunk_size = children.len().div_ceil(workers);
            let mut iter = children.into_iter();
            let mut chunks: Vec<Vec<Arc<Node<K, V, D>>>> = Vec::with_capacity(workers);
            loop {
                let chunk: Vec<_> = iter.by_ref().take(chunk_size).collect();
                if chunk.is_empty() {
                    break;
                }
                chunks.push(chunk);
            }
            std::thread::scope(|scope| {
                for chunk in chunks {
                    let _ = std::thread::Builder::new()
                        .name("fln-pmap-drop".to_owned())
                        .spawn_scoped(scope, move || drop(chunk));
                }
            });
        }
    }

    /// Whether these are the same map **by construction** — the same root node, not
    /// merely equal contents.
    ///
    /// `O(1)`, and deliberately conservative in one direction: two independently built
    /// maps with identical contents answer `false`. That asymmetry is the point when
    /// this is used to ask whether a decision made against one snapshot is still
    /// meaningful against another. A false negative costs a redecision, which is
    /// inconclusive and recoverable; a false positive would publish work facts
    /// measured against a different trie shape, which is a silent wrong value.
    ///
    /// The pointer is **compared, never recorded**. No address enters a digest, a
    /// canonical encoding, or any evidence record — those are content-addressed, and an
    /// allocation address is not content.
    pub fn is_same_structure(&self, other: &Self) -> bool {
        match (&self.root, &other.root) {
            (None, None) => true,
            (Some(mine), Some(theirs)) => Arc::ptr_eq(mine, theirs),
            (None, Some(_)) | (Some(_), None) => false,
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        let hash = key.key_hash();
        let mut node = self.root.as_ref()?;
        let mut shift = 0u32;
        loop {
            match node.as_ref() {
                Node::Leaf {
                    hash: leaf_hash,
                    bucket,
                    ..
                } => {
                    return if *leaf_hash == hash {
                        bucket.get(key)
                    } else {
                        None
                    };
                }
                Node::Branch {
                    bitmap, children, ..
                } => {
                    let bit = 1u32 << chunk(hash, shift);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    let pos = (bitmap & (bit - 1)).count_ones() as usize;
                    node = children.get(pos)?;
                    shift += BITS;
                }
            }
        }
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Persistent insert: returns the map with `key` bound to `value`,
    /// overwriting any previous binding. The receiver is unchanged.
    pub fn insert(&self, key: K, value: V) -> Self {
        self.insert_profiled_internal(key, value, 1).0
    }

    /// Resource-accounted persistent insertion.
    ///
    /// The caller supplies the expanded semantic weight because `PMap` cannot
    /// infer it from generic values. Exhaustion is typed and atomic: `self`
    /// remains unchanged and no candidate map is returned. The ordinary
    /// [`PMap::insert`] remains the unbounded semantic operation, so a valid
    /// key is never rejected merely because its 64-bit hash collides.
    pub fn try_insert_with_budget(
        &self,
        key: K,
        value: V,
        expanded_weight: u64,
        budget: CollisionBudget,
    ) -> Outcome<Self> {
        let hash = key.key_hash();
        let mut preflight = MutationFacts::default();
        let (entries, total_weight, required_fresh_nodes) =
            match self.insertion_preflight(hash, &key, expanded_weight, &mut preflight) {
                Ok(facts) => facts,
                Err(stop) => return Outcome::Inconclusive(stop),
            };
        if entries > budget.max_collision_entries {
            return Outcome::Inconclusive(collision_stop(
                CollisionResource::Entries,
                usize_as_u128(budget.max_collision_entries),
                usize_as_u128(entries),
                hash,
            ));
        }
        if total_weight > u128::from(budget.max_expanded_weight) {
            return Outcome::Inconclusive(collision_stop(
                CollisionResource::ExpandedWeight,
                u128::from(budget.max_expanded_weight),
                total_weight,
                hash,
            ));
        }
        if required_fresh_nodes > budget.max_fresh_nodes {
            return Outcome::Inconclusive(collision_stop(
                CollisionResource::FreshNodes,
                usize_as_u128(budget.max_fresh_nodes),
                usize_as_u128(required_fresh_nodes),
                hash,
            ));
        }
        Outcome::complete(self.insert_profiled_internal(key, value, expanded_weight).0)
    }

    fn insertion_preflight(
        &self,
        hash: u64,
        key: &K,
        expanded_weight: u64,
        facts: &mut MutationFacts,
    ) -> Result<(usize, u128, usize), Inconclusive> {
        let Some(mut node) = self.root.as_ref() else {
            return Ok((1, u128::from(expanded_weight), 1));
        };
        let mut shift = 0u32;
        let mut ancestor_branches = 0usize;
        loop {
            match node.as_ref() {
                Node::Leaf {
                    hash: leaf_hash,
                    bucket,
                    ..
                } if *leaf_hash == hash => {
                    // The family hash is a diagnostic fact, so it is appended to
                    // `progress` rather than mutated into a field the shared type does not
                    // have.
                    let (_added, entries, total_weight) = bucket
                        .insertion_shape(key, expanded_weight, facts)
                        .map_err(|stop| {
                            stop.with_progress(format!("collision-family/{hash:016x}"))
                        })?;
                    let collision_bound = match bucket {
                        CollisionBucket::Inline(_) if entries > INLINE_COLLISION_MAX => entries,
                        CollisionBucket::Tree { .. } => collision_tree_fresh_node_bound(entries),
                        CollisionBucket::Inline(_) => 0,
                    };
                    return Ok((
                        entries,
                        total_weight,
                        ancestor_branches
                            .saturating_add(1)
                            .saturating_add(collision_bound),
                    ));
                }
                Node::Leaf {
                    hash: leaf_hash, ..
                } => {
                    let split_shift = ((leaf_hash ^ hash).trailing_zeros() / BITS) * BITS;
                    let branch_chain = split_shift.saturating_sub(shift) / BITS;
                    return Ok((
                        1,
                        u128::from(expanded_weight),
                        ancestor_branches
                            .saturating_add(2)
                            .saturating_add(branch_chain as usize),
                    ));
                }
                Node::Branch {
                    bitmap, children, ..
                } => {
                    let bit = 1u32 << chunk(hash, shift);
                    if bitmap & bit == 0 {
                        return Ok((
                            1,
                            u128::from(expanded_weight),
                            ancestor_branches.saturating_add(2),
                        ));
                    }
                    let position = (bitmap & (bit - 1)).count_ones() as usize;
                    let Some(child) = children.get(position) else {
                        return Ok((
                            1,
                            u128::from(expanded_weight),
                            ancestor_branches.saturating_add(2),
                        ));
                    };
                    node = child;
                    ancestor_branches = ancestor_branches.saturating_add(1);
                    shift = shift.saturating_add(BITS);
                }
            }
        }
    }

    fn insert_profiled_internal(
        &self,
        key: K,
        value: V,
        expanded_weight: u64,
    ) -> (Self, MutationFacts) {
        let hash = key.key_hash();
        let mut facts = MutationFacts::default();
        match &self.root {
            None => {
                facts.fresh_map_nodes = 1;
                facts.collision_entries = 1;
                facts.expanded_weight = u128::from(expanded_weight);
                facts.tier = Some(CollisionTier::Inline);
                (
                    PMap {
                        root: Some(Node::leaf(
                            hash,
                            CollisionBucket::singleton(key, value, expanded_weight),
                        )),
                        len: 1,
                    },
                    facts,
                )
            }
            Some(root) => {
                let (new_root, added) =
                    insert_rec(root, 0, hash, key, value, expanded_weight, &mut facts);
                (
                    PMap {
                        root: Some(new_root),
                        len: self.len.saturating_add(usize::from(added)),
                    },
                    facts,
                )
            }
        }
    }

    /// Persistent remove: returns the map without `key`. An absent key
    /// yields an unchanged O(1) clone of the receiver.
    pub fn remove(&self, key: &K) -> Self {
        let hash = key.key_hash();
        let mut facts = MutationFacts::default();
        match &self.root {
            None => self.clone(),
            Some(root) => match remove_rec(root, 0, hash, key, &mut facts) {
                None => self.clone(),
                Some(new_root) => PMap {
                    root: new_root,
                    len: self.len.saturating_sub(1),
                },
            },
        }
    }

    /// Iterates in deterministic trie order (see the module docs).
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let mut stack = Vec::with_capacity(MAX_DEPTH);
        if let Some(root) = &self.root {
            stack.push((root.as_ref(), 0usize));
        }
        Iter {
            stack,
            collision_stack: Vec::new(),
        }
    }

    /// Iterates over every `(key, value)` present in `self` and absent from `base`,
    /// in the exact deterministic trie order of [`Self::iter`].
    ///
    /// Subtrees shared by construction (`Arc::ptr_eq`) are skipped in `O(1)`, so
    /// diffing a descendant map after `Δ` persistent inserts visits only `O(Δ log N)`
    /// trie nodes instead of scanning all `N` entries. Pointer equality is strictly
    /// a sound equivalence short-circuit and never affects the yielded items or order.
    pub fn added_since<'a>(&'a self, base: &'a Self) -> impl Iterator<Item = (&'a K, &'a V)> {
        self.changed_since(base, |_, _| true)
    }

    /// [`Self::added_since`], and every `(key, value)` whose key has a value in `base` that is not
    /// the `same`. Those in shared subtrees are.
    pub fn changed_since<'a>(
        &'a self,
        base: &'a Self,
        same: fn(&V, &V) -> bool,
    ) -> impl Iterator<Item = (&'a K, &'a V)> {
        let mut stack = Vec::with_capacity(MAX_DEPTH);
        match (&self.root, &base.root) {
            (None, _) => {}
            (Some(a), None) => stack.push(DiffFrame::Walk {
                node: a.as_ref(),
                idx: 0,
                filter: false,
            }),
            (Some(a), Some(b)) if Arc::ptr_eq(a, b) => {}
            (Some(a), Some(b)) => stack.push(diff_pair_frame(a, b)),
        }
        ChangedSince {
            base,
            same,
            stack,
            collision_stack: Vec::new(),
            collision_filter: false,
        }
    }

    /// Total node count (branches + leaves); test-only sharing probe.
    #[cfg(test)]
    pub(crate) fn node_count(&self) -> usize {
        fn count<K, V, D: DigestPolicy<K, V>>(node: &Node<K, V, D>) -> usize {
            match node {
                Node::Leaf { .. } => 1,
                Node::Branch { children, .. } => {
                    1 + children.iter().map(|c| count(c)).sum::<usize>()
                }
            }
        }
        self.root.as_ref().map_or(0, |r| count(r))
    }

    /// Addresses of every node, for pointer-identity sharing checks.
    #[cfg(test)]
    pub(crate) fn node_ptrs(&self) -> Vec<*const ()> {
        fn walk<K, V, D: DigestPolicy<K, V>>(node: &Arc<Node<K, V, D>>, out: &mut Vec<*const ()>) {
            out.push(Arc::as_ptr(node).cast());
            if let Node::Branch { children, .. } = node.as_ref() {
                for child in children {
                    walk(child, out);
                }
            }
        }
        let mut out = Vec::new();
        if let Some(root) = &self.root {
            walk(root, &mut out);
        }
        out
    }

    /// Worst-case fresh nodes allocated by one insertion: a replacement path
    /// plus, when two leaf hashes first diverge, one newly branched path.
    #[cfg(test)]
    pub(crate) const fn insertion_fresh_node_bound() -> usize {
        2 * MAX_DEPTH
    }

    /// Existing nodes that one insertion may replace along its root-to-leaf path.
    #[cfg(test)]
    pub(crate) const fn insertion_replaced_node_bound() -> usize {
        MAX_DEPTH
    }

    #[cfg(test)]
    fn insert_profiled(&self, key: K, value: V, expanded_weight: u64) -> (Self, MutationFacts) {
        self.insert_profiled_internal(key, value, expanded_weight)
    }

    #[cfg(test)]
    fn remove_profiled(&self, key: &K) -> (Self, MutationFacts) {
        let hash = key.key_hash();
        let mut facts = MutationFacts::default();
        let map = match &self.root {
            None => self.clone(),
            Some(root) => match remove_rec(root, 0, hash, key, &mut facts) {
                None => self.clone(),
                Some(new_root) => PMap {
                    root: new_root,
                    len: self.len.saturating_sub(1),
                },
            },
        };
        (map, facts)
    }
}

impl<K: PKey, V: Clone, D: DigestPolicy<K, V>> Clone for PMap<K, V, D> {
    /// O(1): copies the root `Arc` and the cached length.
    fn clone(&self) -> Self {
        PMap {
            root: self.root.clone(),
            len: self.len,
        }
    }
}

impl<K: PKey, V: Clone, D: DigestPolicy<K, V>> Default for PMap<K, V, D> {
    fn default() -> Self {
        Self::new_with_digest()
    }
}

impl<K: PKey + std::fmt::Debug, V: Clone + std::fmt::Debug, D: DigestPolicy<K, V>> std::fmt::Debug
    for PMap<K, V, D>
{
    /// Renders entries in iteration (trie) order.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: PKey, V: Clone + PartialEq, D: DigestPolicy<K, V>> PartialEq for PMap<K, V, D> {
    /// Map equality: same key set, equal values — independent of build order
    /// and of bucket order under hash collisions. Shared roots short-circuit.
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        match (&self.root, &other.root) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                Arc::ptr_eq(a, b) || self.iter().all(|(k, v)| other.get(k) == Some(v))
            }
            _ => false,
        }
    }
}

impl<K: PKey, V: Clone + Eq, D: DigestPolicy<K, V>> Eq for PMap<K, V, D> {}

/// Rebuilds the path from `node` for an insert at `shift`; returns the new
/// subtree and whether the key was new (vs. an overwrite).
fn insert_rec<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
    node: &Arc<Node<K, V, D>>,
    shift: u32,
    hash: u64,
    key: K,
    value: V,
    expanded_weight: u64,
    facts: &mut MutationFacts,
) -> (Arc<Node<K, V, D>>, bool) {
    match node.as_ref() {
        Node::Leaf {
            hash: leaf_hash,
            bucket,
            ..
        } => {
            if *leaf_hash == hash {
                let (bucket, added) = bucket.insert(key, value, expanded_weight, facts);
                facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                (Node::leaf(hash, bucket), added)
            } else {
                (
                    split_leaf(
                        Arc::clone(node),
                        *leaf_hash,
                        shift,
                        hash,
                        CollisionEntry {
                            key,
                            value,
                            expanded_weight,
                        },
                        facts,
                    ),
                    true,
                )
            }
        }
        Node::Branch {
            bitmap,
            children,
            digest: prev_slot,
        } => {
            let c = chunk(hash, shift);
            let bit = 1u32 << c;
            let pos = (bitmap & (bit - 1)).count_ones() as usize;
            if bitmap & bit == 0 {
                facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                let new_leaf = Node::leaf(
                    hash,
                    CollisionBucket::singleton(key, value, expanded_weight),
                );
                let mut new_children = Vec::with_capacity(children.len() + 1);
                new_children.extend(children.iter().take(pos).cloned());
                new_children.push(new_leaf);
                new_children.extend(children.iter().skip(pos).cloned());
                facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                (
                    Node::branch_updated(bitmap | bit, new_children, prev_slot, c as u8),
                    true,
                )
            } else {
                let (new_child, added) = match children.get(pos) {
                    Some(child) => insert_rec(
                        child,
                        shift + BITS,
                        hash,
                        key,
                        value,
                        expanded_weight,
                        facts,
                    ),
                    // Unreachable by the bitmap/children invariant; repair
                    // with a fresh leaf rather than panic.
                    None => {
                        facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                        (
                            Node::leaf(
                                hash,
                                CollisionBucket::singleton(key, value, expanded_weight),
                            ),
                            true,
                        )
                    }
                };
                let mut new_children = children.clone();
                match new_children.get_mut(pos) {
                    Some(slot) => *slot = new_child,
                    None => new_children.push(new_child),
                }
                facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                (
                    Node::branch_updated(*bitmap, new_children, prev_slot, c as u8),
                    added,
                )
            }
        }
    }
}

/// Replaces a leaf whose hash differs from the incoming key's: builds the
/// branch chain from `shift` down to the first differing chunk, reusing the
/// old leaf `Arc` untouched. Caller guarantees `old_hash != hash`, so the
/// hashes diverge at some chunk with shift in `shift..=MAX_SHIFT`.
fn split_leaf<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
    old_leaf: Arc<Node<K, V, D>>,
    old_hash: u64,
    shift: u32,
    hash: u64,
    entry: CollisionEntry<K, V>,
    facts: &mut MutationFacts,
) -> Arc<Node<K, V, D>> {
    let diff = old_hash ^ hash;
    debug_assert!(diff != 0, "split_leaf requires distinct hashes");
    let split_shift = (diff.trailing_zeros() / BITS) * BITS;
    let old_chunk = chunk(old_hash, split_shift);
    let new_chunk = chunk(hash, split_shift);
    facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
    let new_leaf = Node::leaf(hash, CollisionBucket::Inline(vec![entry]));
    let bitmap = (1u32 << old_chunk) | (1u32 << new_chunk);
    let children = if old_chunk < new_chunk {
        vec![old_leaf, new_leaf]
    } else {
        vec![new_leaf, old_leaf]
    };
    facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
    let mut node = Node::branch(bitmap, children);
    let mut s = split_shift;
    while s > shift {
        s -= BITS;
        facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
        node = Node::branch(1u32 << chunk(hash, s), vec![node]);
    }
    node
}

/// Rebuilds the path from `node` for a remove at `shift`.
///
/// Returns `None` when the key is absent (no change), `Some(None)` when the
/// subtree became empty, and `Some(Some(n))` for a replacement subtree.
/// Branches that shrink to a single leaf child collapse into that leaf,
/// keeping the trie canonical.
#[allow(clippy::type_complexity)]
fn remove_rec<K: PKey, V: Clone, D: DigestPolicy<K, V>>(
    node: &Arc<Node<K, V, D>>,
    shift: u32,
    hash: u64,
    key: &K,
    facts: &mut MutationFacts,
) -> Option<Option<Arc<Node<K, V, D>>>> {
    match node.as_ref() {
        Node::Leaf {
            hash: leaf_hash,
            bucket,
            ..
        } => {
            if *leaf_hash != hash {
                return None;
            }
            match bucket.remove(key, facts)? {
                None => Some(None),
                Some(bucket) => {
                    facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                    Some(Some(Node::leaf(*leaf_hash, bucket)))
                }
            }
        }
        Node::Branch {
            bitmap,
            children,
            digest: prev_slot,
        } => {
            let c = chunk(hash, shift);
            let bit = 1u32 << c;
            if bitmap & bit == 0 {
                return None;
            }
            let pos = (bitmap & (bit - 1)).count_ones() as usize;
            let child = children.get(pos)?;
            match remove_rec(child, shift + BITS, hash, key, facts)? {
                Some(new_child) => {
                    if children.len() == 1 && matches!(new_child.as_ref(), Node::Leaf { .. }) {
                        return Some(Some(new_child));
                    }
                    let mut new_children = children.clone();
                    match new_children.get_mut(pos) {
                        Some(slot) => *slot = new_child,
                        None => new_children.push(new_child),
                    }
                    facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                    Some(Some(Node::branch_updated(
                        *bitmap,
                        new_children,
                        prev_slot,
                        c as u8,
                    )))
                }
                None => {
                    if children.len() <= 1 {
                        return Some(None);
                    }
                    let kept: Vec<Arc<Node<K, V, D>>> = children
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != pos)
                        .map(|(_, c)| Arc::clone(c))
                        .collect();
                    if let [only] = kept.as_slice()
                        && matches!(only.as_ref(), Node::Leaf { .. })
                    {
                        return Some(Some(Arc::clone(only)));
                    }
                    facts.fresh_map_nodes = facts.fresh_map_nodes.saturating_add(1);
                    Some(Some(Node::branch_updated(
                        bitmap & !bit,
                        kept,
                        prev_slot,
                        c as u8,
                    )))
                }
            }
        }
    }
}

/// Depth-first trie-order iterator; each frame is a node plus the index of
/// its next unvisited child (branch) or entry (leaf).
struct Iter<'a, K, V, D: DigestPolicy<K, V> = NoDigest> {
    stack: Vec<(&'a Node<K, V, D>, usize)>,
    collision_stack: Vec<&'a CollisionNode<K, V>>,
}

impl<'a, K, V, D: DigestPolicy<K, V>> Iterator for Iter<'a, K, V, D> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(node) = self.collision_stack.pop() {
                let mut cursor = node.right.as_deref();
                while let Some(next) = cursor {
                    self.collision_stack.push(next);
                    cursor = next.left.as_deref();
                }
                return Some((&node.entry.key, &node.entry.value));
            }
            let (node, idx) = *self.stack.last()?;
            match node {
                Node::Leaf { bucket, .. } => match bucket {
                    CollisionBucket::Inline(entries) => {
                        if let Some(entry) = entries.get(idx) {
                            if let Some(top) = self.stack.last_mut() {
                                top.1 += 1;
                            }
                            return Some((&entry.key, &entry.value));
                        }
                        self.stack.pop();
                    }
                    CollisionBucket::Tree { root, .. } => {
                        if idx == 0 {
                            if let Some(top) = self.stack.last_mut() {
                                top.1 = 1;
                            }
                            let mut cursor = Some(root.as_ref());
                            while let Some(next) = cursor {
                                self.collision_stack.push(next);
                                cursor = next.left.as_deref();
                            }
                        } else {
                            self.stack.pop();
                        }
                    }
                },
                Node::Branch { children, .. } => match children.get(idx) {
                    Some(child) => {
                        if let Some(top) = self.stack.last_mut() {
                            top.1 += 1;
                        }
                        self.stack.push((child.as_ref(), 0));
                    }
                    None => {
                        self.stack.pop();
                    }
                },
            }
        }
    }
}

enum DiffFrame<'a, K, V, D: DigestPolicy<K, V> = NoDigest> {
    Walk {
        node: &'a Node<K, V, D>,
        idx: usize,
        filter: bool,
    },
    CompareBranches {
        remaining_bits_a: u32,
        pos_a: usize,
        children_a: &'a [Arc<Node<K, V, D>>],
        bm_b: u32,
        children_b: &'a [Arc<Node<K, V, D>>],
    },
}

fn diff_pair_frame<'a, K, V, D: DigestPolicy<K, V>>(
    a: &'a Arc<Node<K, V, D>>,
    b: &'a Arc<Node<K, V, D>>,
) -> DiffFrame<'a, K, V, D> {
    match (a.as_ref(), b.as_ref()) {
        (
            Node::Branch {
                bitmap: bm_a,
                children: ch_a,
                ..
            },
            Node::Branch {
                bitmap: bm_b,
                children: ch_b,
                ..
            },
        ) => DiffFrame::CompareBranches {
            remaining_bits_a: *bm_a,
            pos_a: 0,
            children_a: ch_a.as_slice(),
            bm_b: *bm_b,
            children_b: ch_b.as_slice(),
        },
        (Node::Leaf { hash: ha, .. }, Node::Leaf { hash: hb, .. }) if ha != hb => DiffFrame::Walk {
            node: a.as_ref(),
            idx: 0,
            filter: false,
        },
        _ => DiffFrame::Walk {
            node: a.as_ref(),
            idx: 0,
            filter: true,
        },
    }
}

struct ChangedSince<'a, K: PKey, V: Clone, D: DigestPolicy<K, V> = NoDigest> {
    base: &'a PMap<K, V, D>,
    same: fn(&V, &V) -> bool,
    stack: Vec<DiffFrame<'a, K, V, D>>,
    collision_stack: Vec<&'a CollisionNode<K, V>>,
    collision_filter: bool,
}

impl<'a, K: PKey, V: Clone, D: DigestPolicy<K, V>> Iterator for ChangedSince<'a, K, V, D> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let (base, same) = (self.base, self.same);
        let is_known = |entry: &CollisionEntry<K, V>| {
            let known = base.get(&entry.key);
            known.is_some_and(|known| same(known, &entry.value))
        };
        loop {
            if let Some(node) = self.collision_stack.pop() {
                let mut cursor = node.right.as_deref();
                while let Some(next) = cursor {
                    self.collision_stack.push(next);
                    cursor = next.left.as_deref();
                }
                if !self.collision_filter || !is_known(&node.entry) {
                    return Some((&node.entry.key, &node.entry.value));
                }
                continue;
            }
            let next_push = match self.stack.last_mut()? {
                DiffFrame::Walk { node, idx, filter } => {
                    let current_node = *node;
                    let current_idx = *idx;
                    let current_filter = *filter;
                    match current_node {
                        Node::Leaf { bucket, .. } => match bucket {
                            CollisionBucket::Inline(entries) => {
                                if let Some(entry) = entries.get(current_idx) {
                                    *idx += 1;
                                    if !current_filter || !is_known(entry) {
                                        return Some((&entry.key, &entry.value));
                                    }
                                    continue;
                                }
                                self.stack.pop();
                                continue;
                            }
                            CollisionBucket::Tree { root, .. } => {
                                if current_idx == 0 {
                                    *idx = 1;
                                    self.collision_filter = current_filter;
                                    let mut cursor = Some(root.as_ref());
                                    while let Some(next) = cursor {
                                        self.collision_stack.push(next);
                                        cursor = next.left.as_deref();
                                    }
                                } else {
                                    self.stack.pop();
                                }
                                continue;
                            }
                        },
                        Node::Branch { children, .. } => match children.get(current_idx) {
                            Some(child) => {
                                *idx += 1;
                                DiffFrame::Walk {
                                    node: child.as_ref(),
                                    idx: 0,
                                    filter: current_filter,
                                }
                            }
                            None => {
                                self.stack.pop();
                                continue;
                            }
                        },
                    }
                }
                DiffFrame::CompareBranches {
                    remaining_bits_a,
                    pos_a,
                    children_a,
                    bm_b,
                    children_b,
                } => {
                    if *remaining_bits_a == 0 {
                        self.stack.pop();
                        continue;
                    }
                    let bit = *remaining_bits_a & remaining_bits_a.wrapping_neg();
                    *remaining_bits_a ^= bit;
                    let idx_a = *pos_a;
                    *pos_a += 1;
                    let Some(child_a) = children_a.get(idx_a) else {
                        self.stack.pop();
                        continue;
                    };
                    if *bm_b & bit == 0 {
                        DiffFrame::Walk {
                            node: child_a.as_ref(),
                            idx: 0,
                            filter: false,
                        }
                    } else {
                        let idx_b = (*bm_b & (bit - 1)).count_ones() as usize;
                        match children_b.get(idx_b) {
                            Some(child_b) if Arc::ptr_eq(child_a, child_b) => continue,
                            Some(child_b) => diff_pair_frame(child_a, child_b),
                            None => DiffFrame::Walk {
                                node: child_a.as_ref(),
                                idx: 0,
                                filter: true,
                            },
                        }
                    }
                }
            };
            self.stack.push(next_push);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::constants::{AxiomVal, ConstantInfo, ConstantVal};
    use crate::environment::Environment;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_core::name::{LeafView, Name};
    use fln_core::options::KVMap;
    use fln_core::outcome::InconclusiveCause;
    use fln_hash::domain::{Domain, hash};
    use fln_hash::root::LogicalRoot;
    use std::collections::BTreeMap;
    use std::collections::HashSet;
    use std::sync::Arc;

    /// Deterministic LCG (Knuth MMIX constants).
    fn lcg(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *state
    }

    fn splitmix64(mut x: u64) -> u64 {
        x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^ (x >> 31)
    }

    /// Fold a bounded-insert outcome the way these fixtures expect: a completed map.
    ///
    /// Restores the pre-migration call shape so the 27 existing sites keep their meaning
    /// rather than each growing an `Outcome` match. A non-answer here is surfaced as a test
    /// bug instead of becoming a value.
    #[track_caller]
    fn admitted<K: PKey + std::fmt::Debug, V: Clone + std::fmt::Debug>(
        outcome: Outcome<PMap<K, V>>,
        why: &str,
    ) -> PMap<K, V> {
        match outcome {
            Outcome::Complete(map) => map,
            other => unreachable!("{why}: expected an admitted map, got {other:?}"),
        }
    }

    /// `Outcome`'s test-side ergonomics, as an extension trait.
    ///
    /// `Outcome` is `fln-core`'s type, so fln-env cannot give it inherent methods — the
    /// orphan rule. A trait implemented here restores the `.expect(..)` call shape the
    /// pre-migration fixtures used, so each migrated site changes by one word instead of
    /// being restructured. That matters on this bead specifically: the first attempt at
    /// this migration was reverted because a bulk rewrite of the test half went wrong.
    trait OutcomeTestExt<T> {
        /// The completed value, or a test failure naming the non-answer.
        fn expect_admitted(self, why: &str) -> T;
        /// The completed value as an `Option`, for the model-based fixtures that
        /// short-circuit with `?` rather than assert.
        fn admitted_opt(self) -> Option<T>;
        /// The stop, for the same fixtures. `None` when the outcome was an answer.
        fn stop_opt(self) -> Option<Inconclusive>;
    }

    impl<T: std::fmt::Debug> OutcomeTestExt<T> for Outcome<T> {
        #[track_caller]
        fn expect_admitted(self, why: &str) -> T {
            match self {
                Outcome::Complete(value) => value,
                other => unreachable!("{why}: expected an admitted value, got {other:?}"),
            }
        }

        fn admitted_opt(self) -> Option<T> {
            match self {
                Outcome::Complete(value) => Some(value),
                _ => None,
            }
        }

        fn stop_opt(self) -> Option<Inconclusive> {
            match self {
                Outcome::Inconclusive(inconclusive) => Some(inconclusive),
                _ => None,
            }
        }
    }

    /// The resource facts of a bounded-insert stop: unit, allowed, observed, progress.
    ///
    /// `CollisionResource` is no longer a typed field on the outcome — it is the `progress`
    /// label, exactly as `DeclarationDimension` and `ProofDimension` are on their own
    /// bounded paths. Tests compare against `CollisionResource::as_str_for_test`, so the
    /// typed value is still what the assertion is written in terms of.
    #[track_caller]
    fn stop_facts<T: std::fmt::Debug>(
        outcome: &Outcome<T>,
        why: &str,
    ) -> (StructuralUnit, u64, u64, String) {
        let Outcome::Inconclusive(inconclusive) = outcome else {
            unreachable!("{why}: expected an inconclusive stop, got {outcome:?}")
        };
        let InconclusiveCause::ResourceExhausted { usage } = &inconclusive.cause else {
            unreachable!("{why}: a budget stop must be ResourceExhausted")
        };
        let unit = match &usage.reason {
            ResourceReason::StructuralBudget { unit } => *unit,
            other => unreachable!("{why}: expected a structural budget, got {other:?}"),
        };
        (
            unit,
            usage.allowed,
            usage.observed,
            inconclusive
                .progress
                .as_ref()
                .map(|p| p.text().to_owned())
                .unwrap_or_default(),
        )
    }

    /// Well-distributed test key.
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct HKey(u64);

    impl PKey for HKey {
        fn key_hash(&self) -> u64 {
            splitmix64(self.0)
        }
    }

    /// Adversarial key: every instance collides on the same hash.
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct CollKey(u64);

    impl PKey for CollKey {
        fn key_hash(&self) -> u64 {
            0xDEAD_BEEF
        }
    }

    /// Key with a separately controlled identity order and trie hash.
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct ShapedKey {
        canonical: u64,
        hash: u64,
    }

    impl PKey for ShapedKey {
        fn key_hash(&self) -> u64 {
            self.hash
        }
    }

    fn collision_bucket_for<'a, K: PKey, V: Clone>(
        map: &'a PMap<K, V>,
        key: &K,
    ) -> Option<&'a CollisionBucket<K, V>> {
        let hash = key.key_hash();
        let mut node = map.root.as_ref()?;
        let mut shift = 0u32;
        loop {
            match node.as_ref() {
                Node::Leaf {
                    hash: leaf_hash,
                    bucket,
                    ..
                } => return (*leaf_hash == hash).then_some(bucket),
                Node::Branch {
                    bitmap, children, ..
                } => {
                    let bit = 1u32 << chunk(hash, shift);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    let position = (bitmap & (bit - 1)).count_ones() as usize;
                    node = children.get(position)?;
                    shift = shift.saturating_add(BITS);
                }
            }
        }
    }

    fn assert_collision_tree_invariants<K: PKey + std::fmt::Debug, V: Clone>(
        root: &Arc<CollisionNode<K, V>>,
    ) {
        fn walk<K: PKey + std::fmt::Debug, V: Clone>(
            node: &Arc<CollisionNode<K, V>>,
            lower: Option<&K>,
            upper: Option<&K>,
        ) -> (u16, usize, u128) {
            if let Some(lower) = lower {
                assert!(
                    lower < &node.entry.key,
                    "lower={lower:?}, node={:?}",
                    node.entry.key
                );
            }
            if let Some(upper) = upper {
                assert!(
                    &node.entry.key < upper,
                    "node={:?}, upper={upper:?}",
                    node.entry.key
                );
            }
            let (left_height, left_len, left_weight) = node
                .left
                .as_ref()
                .map_or((0, 0, 0), |left| walk(left, lower, Some(&node.entry.key)));
            let (right_height, right_len, right_weight) = node
                .right
                .as_ref()
                .map_or((0, 0, 0), |right| walk(right, Some(&node.entry.key), upper));
            assert!(
                left_height.abs_diff(right_height) <= 1,
                "AVL imbalance at {:?}: left={left_height}, right={right_height}",
                node.entry.key
            );
            let height = 1 + left_height.max(right_height);
            let len = 1 + left_len + right_len;
            let weight = u128::from(node.entry.expanded_weight) + left_weight + right_weight;
            assert_eq!(node.height, height);
            assert_eq!(node.len, len);
            assert_eq!(node.expanded_weight, weight);
            (height, len, weight)
        }
        let _ = walk(root, None, None);
    }

    fn collision_node_ptrs<K, V>(root: &Arc<CollisionNode<K, V>>) -> HashSet<*const ()> {
        let mut pointers = HashSet::new();
        let mut stack = vec![Arc::clone(root)];
        while let Some(node) = stack.pop() {
            pointers.insert(Arc::as_ptr(&node).cast());
            if let Some(left) = &node.left {
                stack.push(Arc::clone(left));
            }
            if let Some(right) = &node.right {
                stack.push(Arc::clone(right));
            }
        }
        pointers
    }

    fn collision_lookup_comparisons<'a, K: PKey, V: Clone>(
        map: &'a PMap<K, V>,
        key: &K,
    ) -> (Option<&'a V>, usize) {
        let Some(bucket) = collision_bucket_for(map, key) else {
            return (None, 0);
        };
        let mut facts = MutationFacts::default();
        let value = match bucket {
            CollisionBucket::Inline(entries) => {
                let result = entries.binary_search_by(|entry| {
                    facts.comparisons = facts.comparisons.saturating_add(1);
                    entry.key.cmp(key)
                });
                result
                    .ok()
                    .and_then(|index| entries.get(index))
                    .map(|entry| &entry.value)
            }
            CollisionBucket::Tree { root, .. } => {
                collision_find(root, key, &mut facts).map(|entry| &entry.value)
            }
        };
        (value, facts.comparisons)
    }

    fn sorted_contents(map: &PMap<HKey, u64>) -> Vec<(u64, u64)> {
        let mut v: Vec<(u64, u64)> = map.iter().map(|(k, v)| (k.0, *v)).collect();
        v.sort_unstable();
        v
    }

    #[test]
    fn empty_map_basics() {
        let m: PMap<HKey, u64> = PMap::new();
        assert_eq!(m.len(), 0);
        assert!(m.is_empty());
        assert_eq!(format!("{m:?}"), "{}");
        assert_eq!(m.get(&HKey(7)), None);
        assert!(!m.contains_key(&HKey(7)));
        assert_eq!(m.iter().count(), 0);
        let m2 = m.remove(&HKey(7));
        assert!(m2.is_empty());
        let d: PMap<HKey, u64> = PMap::default();
        assert!(d.is_empty());
        let one = d.insert(HKey(1), 10);
        assert_eq!(one.len(), 1);
        let back = one.remove(&HKey(1));
        assert!(back.is_empty());
        assert_eq!(back.iter().count(), 0);
    }

    #[test]
    fn model_based_mixed_operations() {
        let mut rng = 0x1234_5678_9ABC_DEF0u64;
        let mut map: PMap<HKey, u64> = PMap::new();
        let mut model: BTreeMap<u64, u64> = BTreeMap::new();
        const KEY_SPACE: u64 = 2048;

        for _ in 0..10_000 {
            let r = lcg(&mut rng);
            let key = lcg(&mut rng) % KEY_SPACE;
            if r % 100 < 60 {
                let value = lcg(&mut rng);
                map = map.insert(HKey(key), value);
                model.insert(key, value);
            } else {
                map = map.remove(&HKey(key));
                model.remove(&key);
            }

            assert_eq!(map.len(), model.len());
            assert_eq!(map.is_empty(), model.is_empty());
            for _ in 0..50 {
                let probe = lcg(&mut rng) % KEY_SPACE;
                assert_eq!(map.get(&HKey(probe)), model.get(&probe));
                assert_eq!(map.contains_key(&HKey(probe)), model.contains_key(&probe));
            }
        }

        let model_contents: Vec<(u64, u64)> = model.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(sorted_contents(&map), model_contents);
        assert_eq!(map.iter().count(), map.len());
    }

    #[test]
    fn snapshot_isolation_across_forks() {
        let mut rng = 0xFEED_FACE_CAFE_BEEFu64;
        let mut base: PMap<HKey, u64> = PMap::new();
        let mut base_model: BTreeMap<u64, u64> = BTreeMap::new();
        for _ in 0..200 {
            let key = lcg(&mut rng) % 512;
            let value = lcg(&mut rng);
            base = base.insert(HKey(key), value);
            base_model.insert(key, value);
        }

        let fork = base.clone();
        let frozen = sorted_contents(&fork);
        let frozen_len = fork.len();

        let mut branch_a = base;
        let mut model_a = base_model.clone();
        for _ in 0..1_000 {
            let r = lcg(&mut rng);
            let key = lcg(&mut rng) % 512;
            if r % 100 < 55 {
                let value = lcg(&mut rng);
                branch_a = branch_a.insert(HKey(key), value);
                model_a.insert(key, value);
            } else {
                branch_a = branch_a.remove(&HKey(key));
                model_a.remove(&key);
            }
        }

        assert_eq!(sorted_contents(&fork), frozen);
        assert_eq!(fork.len(), frozen_len);

        let mut branch_b = fork.clone();
        let mut model_b = base_model;
        for _ in 0..500 {
            let r = lcg(&mut rng);
            let key = lcg(&mut rng) % 512;
            if r % 100 < 40 {
                let value = lcg(&mut rng);
                branch_b = branch_b.insert(HKey(key), value);
                model_b.insert(key, value);
            } else {
                branch_b = branch_b.remove(&HKey(key));
                model_b.remove(&key);
            }
        }

        assert_eq!(sorted_contents(&fork), frozen);
        let expect_a: Vec<(u64, u64)> = model_a.iter().map(|(k, v)| (*k, *v)).collect();
        let expect_b: Vec<(u64, u64)> = model_b.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(sorted_contents(&branch_a), expect_a);
        assert_eq!(sorted_contents(&branch_b), expect_b);
    }

    #[test]
    fn snapshot_is_constant_time_and_structurally_shared() {
        let mut map: PMap<HKey, u64> = PMap::new();
        for i in 0..100_000u64 {
            map = map.insert(HKey(i), i.wrapping_mul(3));
        }
        assert_eq!(map.len(), 100_000);

        let root = map
            .root
            .as_ref()
            .expect("map with 100_000 entries has a root");
        let before = Arc::strong_count(root);
        let snapshot = map.clone();
        assert_eq!(Arc::strong_count(root), before + 1);
        assert_eq!(snapshot.len(), map.len());
        drop(snapshot);
        assert_eq!(Arc::strong_count(root), before);

        let old_count = map.node_count();
        let new_map = map.insert(HKey(1_000_000), 42);
        let new_count = new_map.node_count();
        let added_nodes = new_count.saturating_sub(old_count);
        let depth = MAX_DEPTH;
        assert!(
            added_nodes <= depth,
            "insert added {added_nodes} nodes, expected <= depth {depth}"
        );

        let old_ptrs: HashSet<*const ()> = map.node_ptrs().into_iter().collect();
        let new_ptrs = new_map.node_ptrs();
        let fresh = new_ptrs.iter().filter(|p| !old_ptrs.contains(*p)).count();
        let shared = new_ptrs.len() - fresh;
        assert!(
            fresh <= 2 * depth,
            "insert built {fresh} fresh nodes, expected <= 2 * depth = {}",
            2 * depth
        );
        assert!(
            shared >= old_count.saturating_sub(depth),
            "only {shared} of {old_count} old nodes shared"
        );
        println!(
            "sharing evidence: old_nodes={old_count} new_nodes={new_count} \
             fresh={fresh} shared={shared} depth_bound={depth}"
        );
    }

    #[test]
    fn full_hash_collisions_behave_like_model() {
        let mut rng = 0x0BAD_F00D_0DDB_A110u64;
        let mut map: PMap<CollKey, u64> = PMap::new();
        let mut model: BTreeMap<u64, u64> = BTreeMap::new();
        const KEY_SPACE: u64 = 40;

        for _ in 0..500 {
            let r = lcg(&mut rng);
            let key = lcg(&mut rng) % KEY_SPACE;
            if r % 100 < 60 {
                let value = lcg(&mut rng);
                map = map.insert(CollKey(key), value);
                model.insert(key, value);
            } else {
                map = map.remove(&CollKey(key));
                model.remove(&key);
            }

            assert_eq!(map.len(), model.len());
            for probe in 0..KEY_SPACE {
                assert_eq!(map.get(&CollKey(probe)), model.get(&probe));
            }
        }

        let contents: Vec<(u64, u64)> = map.iter().map(|(k, v)| (k.0, *v)).collect();
        let expected: Vec<(u64, u64)> = model.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(contents, expected);
    }

    #[test]
    fn collision_avl_rebalancing_covers_all_four_rotation_shapes() {
        let cases = [
            ("left-left", [3, 2, 1]),
            ("right-right", [1, 2, 3]),
            ("left-right", [3, 1, 2]),
            ("right-left", [1, 3, 2]),
        ];

        for (case, [first, second, third]) in cases {
            let mut facts = MutationFacts::default();
            let mut root = collision_node(
                CollisionEntry {
                    key: CollKey(first),
                    value: first,
                    expanded_weight: 1,
                },
                None,
                None,
                &mut facts,
            );
            for key in [second, third] {
                let (next, added) = collision_insert_node(
                    &root,
                    CollisionEntry {
                        key: CollKey(key),
                        value: key,
                        expanded_weight: 1,
                    },
                    &mut facts,
                );
                assert!(added, "{case}: distinct key must increase cardinality");
                root = next;
            }

            assert_eq!(root.entry.key, CollKey(2), "{case}: balanced root");
            assert_eq!(
                root.left.as_ref().map(|node| node.entry.key.0),
                Some(1),
                "{case}: balanced left child"
            );
            assert_eq!(
                root.right.as_ref().map(|node| node.entry.key.0),
                Some(3),
                "{case}: balanced right child"
            );
            assert_eq!(
                collision_collect(&root)
                    .into_iter()
                    .map(|entry| entry.key.0)
                    .collect::<Vec<_>>(),
                vec![1, 2, 3],
                "{case}: canonical in-order traversal"
            );
            assert_collision_tree_invariants(&root);
        }
    }

    #[test]
    fn collision_tier_promotes_overwrites_and_demotes_by_cardinality() {
        let mut map = PMap::new();
        for key in 0..INLINE_COLLISION_MAX as u64 {
            let (next, _) = map.insert_profiled(CollKey(key), key * 10, key + 1);
            map = next;
        }
        let entries = collision_bucket_for(&map, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Inline(entries) => Some(entries),
                CollisionBucket::Tree { .. } => None,
            })
            .expect("eight entries must remain in the inline tier");
        assert_eq!(entries.len(), INLINE_COLLISION_MAX);

        let frozen = map.clone();
        let (promoted, promotion) =
            map.insert_profiled(CollKey(INLINE_COLLISION_MAX as u64), 80, 9);
        assert_eq!(promotion.tier, Some(CollisionTier::Tree));
        assert_eq!(promotion.collision_entries, INLINE_COLLISION_MAX + 1);
        assert_eq!(promotion.cloned_inline_entries, INLINE_COLLISION_MAX);
        let (root, len, expanded_weight) = collision_bucket_for(&promoted, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Tree {
                    root,
                    len,
                    expanded_weight,
                } => Some((root, len, expanded_weight)),
                CollisionBucket::Inline(_) => None,
            })
            .expect("the ninth colliding entry must promote");
        assert_eq!(*len, INLINE_COLLISION_MAX + 1);
        assert_eq!(*expanded_weight, 45);
        assert_collision_tree_invariants(root);
        assert_eq!(frozen.len(), INLINE_COLLISION_MAX);
        assert_eq!(frozen.get(&CollKey(8)), None);

        let (overwritten, overwrite) = promoted.insert_profiled(CollKey(4), 4_444, 100);
        assert_eq!(overwritten.len(), promoted.len());
        assert_eq!(overwritten.get(&CollKey(4)), Some(&4_444));
        assert_eq!(promoted.get(&CollKey(4)), Some(&40));
        assert_eq!(overwrite.tier, Some(CollisionTier::Tree));
        assert_eq!(overwrite.expanded_weight, 140);

        let (demoted, removal) = overwritten.remove_profiled(&CollKey(INLINE_COLLISION_MAX as u64));
        assert_eq!(removal.tier, Some(CollisionTier::Inline));
        assert_eq!(removal.collision_entries, INLINE_COLLISION_MAX);
        assert_eq!(removal.expanded_weight, 131);
        let entries = collision_bucket_for(&demoted, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Inline(entries) => Some(entries),
                CollisionBucket::Tree { .. } => None,
            })
            .expect("removal back to eight entries must demote");
        assert_eq!(entries.len(), INLINE_COLLISION_MAX);
        assert_eq!(
            entries.iter().map(|entry| entry.key.0).collect::<Vec<_>>(),
            (0..INLINE_COLLISION_MAX as u64).collect::<Vec<_>>()
        );
        assert_eq!(
            entries
                .iter()
                .map(|entry| entry.expanded_weight)
                .sum::<u64>(),
            131
        );
    }

    #[test]
    fn collision_tree_collapses_through_inline_to_empty_without_touching_fork() {
        const CARDINALITY: u64 = 65;
        let insertion_order: Vec<u64> = (0..CARDINALITY).collect();
        let original = collision_map(&insertion_order);
        let frozen = original.clone();
        let frozen_contents = collision_contents(&frozen);
        let mut removal_order: Vec<u64> = (0..CARDINALITY).step_by(2).collect();
        removal_order.extend((1..CARDINALITY).step_by(2));

        let mut draining = original;
        for (removed_count, key) in removal_order.into_iter().enumerate() {
            let before_len = draining.len();
            let (next, facts) = draining.remove_profiled(&CollKey(key));
            assert_eq!(next.len(), before_len - 1);
            assert_eq!(next.get(&CollKey(key)), None);
            let remaining = CARDINALITY as usize - removed_count - 1;
            if remaining == 0 {
                assert!(next.is_empty());
                assert!(next.root.is_none());
                assert_eq!(facts.tier, None);
            } else {
                let bucket = collision_bucket_for(&next, &CollKey((key + 1) % CARDINALITY))
                    .or_else(|| collision_bucket_for(&next, &CollKey(0)))
                    .expect("a non-empty all-collision map retains its bucket");
                if remaining <= INLINE_COLLISION_MAX {
                    assert!(matches!(bucket, CollisionBucket::Inline(_)));
                    assert_eq!(facts.tier, Some(CollisionTier::Inline));
                } else {
                    let (root, len) = match bucket {
                        CollisionBucket::Tree { root, len, .. } => Some((root, len)),
                        CollisionBucket::Inline(_) => None,
                    }
                    .expect("a family above the inline threshold remains a tree");
                    assert_eq!(*len, remaining);
                    assert_collision_tree_invariants(root);
                    assert_eq!(facts.tier, Some(CollisionTier::Tree));
                }
            }
            draining = next;
        }

        assert_eq!(collision_contents(&frozen), frozen_contents);
        assert_eq!(frozen.len(), CARDINALITY as usize);
        let frozen_root = frozen.root.as_ref().expect("frozen map has a root");
        let (unchanged, absent_facts) = frozen.remove_profiled(&CollKey(CARDINALITY + 1));
        assert_eq!(unchanged, frozen);
        assert!(Arc::ptr_eq(
            unchanged.root.as_ref().expect("unchanged map has a root"),
            frozen_root
        ));
        assert_eq!(absent_facts.actual_fresh_nodes(), 0);
    }

    #[test]
    fn collision_resource_budgets_are_typed_atomic_and_recoverable() {
        let empty = PMap::<CollKey, u64>::new();
        let empty_error = empty.try_insert_with_budget(
            CollKey(0),
            0,
            1,
            CollisionBudget {
                max_collision_entries: 1,
                max_expanded_weight: 1,
                max_fresh_nodes: 0,
            },
        );
        let (unit, _allowed, observed, progress) =
            stop_facts(&empty_error, "empty-map fresh-node bound");
        assert_eq!(unit, StructuralUnit::ProducedNodes);
        assert_eq!(observed, 1);
        assert!(
            progress.contains(CollisionResource::FreshNodes.as_str_for_test()),
            "the refused resource must still be identifiable: {progress}"
        );
        assert_eq!(empty.len(), 0);
        assert_eq!(
            admitted(
                empty.try_insert_with_budget(
                    CollKey(0),
                    0,
                    1,
                    CollisionBudget {
                        max_collision_entries: 1,
                        max_expanded_weight: 1,
                        max_fresh_nodes: 1,
                    },
                ),
                "the exact empty-map allocation boundary is admitted"
            )
            .len(),
            1
        );

        let mut map = PMap::new();
        for key in 0..INLINE_COLLISION_MAX as u64 {
            map = map.insert_profiled(CollKey(key), key, 1).0;
        }
        let before = collision_contents(&map);
        let before_root = Arc::clone(map.root.as_ref().expect("non-empty map has a root"));
        let mut preflight = MutationFacts::default();
        let (_, _, promotion_bound) = map
            .insertion_preflight(CollKey(8).key_hash(), &CollKey(8), 1, &mut preflight)
            .expect("promotion preflight succeeds");
        assert_eq!(promotion_bound, INLINE_COLLISION_MAX + 2);

        let entries_error = map.try_insert_with_budget(
            CollKey(8),
            8,
            1,
            CollisionBudget {
                max_collision_entries: INLINE_COLLISION_MAX,
                max_expanded_weight: u64::MAX,
                max_fresh_nodes: usize::MAX,
            },
        );
        let (unit, allowed, observed, progress) = stop_facts(&entries_error, "entries bound");
        assert_eq!(unit, StructuralUnit::ProducedNodes);
        assert_eq!(allowed, INLINE_COLLISION_MAX as u64);
        assert_eq!(observed, 9);
        assert!(progress.contains(CollisionResource::Entries.as_str_for_test()));
        assert_eq!(collision_contents(&map), before);

        let weight_error = map.try_insert_with_budget(
            CollKey(8),
            8,
            5,
            CollisionBudget {
                max_collision_entries: 9,
                max_expanded_weight: 12,
                max_fresh_nodes: usize::MAX,
            },
        );
        let (unit, allowed, observed, progress) =
            stop_facts(&weight_error, "expanded-weight bound");
        assert_eq!(
            unit,
            StructuralUnit::ExpandedWeight,
            "a denoted-size bound has its own unit: it is reduced by removing \
             sharing-amplifying structure, not by storing fewer entries"
        );
        assert_eq!(allowed, 12);
        assert_eq!(observed, 13);
        assert!(progress.contains(CollisionResource::ExpandedWeight.as_str_for_test()));
        assert_eq!(collision_contents(&map), before);

        let allocation_error = map.try_insert_with_budget(
            CollKey(8),
            8,
            1,
            CollisionBudget {
                max_collision_entries: 9,
                max_expanded_weight: 9,
                max_fresh_nodes: promotion_bound - 1,
            },
        );
        let (unit, allowed, observed, progress) = stop_facts(&allocation_error, "fresh-node bound");
        assert_eq!(unit, StructuralUnit::ProducedNodes);
        assert_eq!(allowed, (promotion_bound - 1) as u64);
        assert_eq!(observed, promotion_bound as u64);
        assert!(progress.contains(CollisionResource::FreshNodes.as_str_for_test()));
        assert_eq!(collision_contents(&map), before);
        assert!(Arc::ptr_eq(
            map.root.as_ref().expect("refused map retains its root"),
            &before_root
        ));

        let exact = map
            .try_insert_with_budget(
                CollKey(8),
                8,
                1,
                CollisionBudget {
                    max_collision_entries: 9,
                    max_expanded_weight: 9,
                    max_fresh_nodes: promotion_bound,
                },
            )
            .expect_admitted("the exact boundary is admitted");
        assert_eq!(exact.len(), 9);
        assert_eq!(exact.get(&CollKey(8)), Some(&8));
        let (_, promotion_facts) = map.insert_profiled(CollKey(8), 8, 1);
        assert_eq!(promotion_facts.actual_fresh_nodes(), promotion_bound);

        let exact_before = collision_contents(&exact);
        let exact_root = Arc::clone(exact.root.as_ref().expect("promoted map has a root"));
        let mut overwrite_preflight = MutationFacts::default();
        let (overwrite_entries, overwrite_weight, overwrite_fresh_bound) = exact
            .insertion_preflight(
                CollKey(4).key_hash(),
                &CollKey(4),
                100,
                &mut overwrite_preflight,
            )
            .expect("tree overwrite preflight succeeds");
        assert_eq!(overwrite_entries, 9);
        assert_eq!(overwrite_weight, 108);
        let overwrite_error = exact.try_insert_with_budget(
            CollKey(4),
            4_444,
            100,
            CollisionBudget {
                max_collision_entries: overwrite_entries,
                max_expanded_weight: 107,
                max_fresh_nodes: overwrite_fresh_bound,
            },
        );
        let (unit, allowed, observed, progress) =
            stop_facts(&overwrite_error, "tree-overwrite expanded-weight bound");
        assert_eq!(unit, StructuralUnit::ExpandedWeight);
        assert_eq!(allowed, 107);
        assert_eq!(observed, 108);
        assert!(progress.contains(CollisionResource::ExpandedWeight.as_str_for_test()));
        assert_eq!(collision_contents(&exact), exact_before);
        assert!(Arc::ptr_eq(
            exact.root.as_ref().expect("refused overwrite retains root"),
            &exact_root
        ));
        let overwritten = exact
            .try_insert_with_budget(
                CollKey(4),
                4_444,
                100,
                CollisionBudget {
                    max_collision_entries: overwrite_entries,
                    max_expanded_weight: 108,
                    max_fresh_nodes: overwrite_fresh_bound,
                },
            )
            .expect_admitted("exact tree-overwrite boundaries are admitted");
        assert_eq!(overwritten.len(), exact.len());
        assert_eq!(overwritten.get(&CollKey(4)), Some(&4_444));
        assert_eq!(exact.get(&CollKey(4)), Some(&4));

        let wide_base = PMap::new()
            .try_insert_with_budget(CollKey(0), 0, u64::MAX, CollisionBudget::UNBOUNDED)
            .expect_admitted("one maximum-weight entry is representable");
        let capped = wide_base.try_insert_with_budget(
            CollKey(1),
            1,
            1,
            CollisionBudget {
                max_expanded_weight: u64::MAX,
                ..CollisionBudget::UNBOUNDED
            },
        );
        // THE SATURATION BOUNDARY OF THE u64 NARROWING, asserted rather than left to be
        // discovered. The measured total is `u128` while `allowed`/`observed` are `u64`,
        // so the true attempt here (u64::MAX + 1) is not representable. The library
        // reports a WITNESSED FLOOR — `min(attempted, u64::MAX).max(allowed + 1)` — which
        // normally guarantees `observed > allowed`. At `allowed == u64::MAX` that
        // guarantee cannot hold and the pair degenerates to equal.
        //
        // That is a wart, and it is the honest one to have: the AUTHORITY is still a
        // refusal, which is the load-bearing fact, and only the reported pair is
        // degenerate. The alternative — widening the shared `ResourceUsage` to `u128` for
        // one caller's extreme — was rejected on this bead.
        let (unit, allowed, observed, progress) =
            stop_facts(&capped, "expanded-weight at the representable ceiling");
        assert_eq!(unit, StructuralUnit::ExpandedWeight);
        assert_eq!(allowed, u64::MAX);
        assert_eq!(
            observed,
            u64::MAX,
            "the observed floor saturates at the ceiling; it cannot exceed `allowed` here"
        );
        assert!(progress.contains(CollisionResource::ExpandedWeight.as_str_for_test()));
        assert!(
            matches!(capped, Outcome::Inconclusive(_)),
            "the degenerate number pair must not weaken the refusal itself"
        );
        assert_eq!(wide_base.len(), 1);

        // THE WRAP THAT THE `u128` TOTAL PREVENTS, which is a different hazard from the
        // saturation wart just above and is why both are asserted. A second maximum-weight
        // entry makes the family total `2 * u64::MAX`. Accumulated in `u64` that sum WRAPS
        // to `u64::MAX - 1` — strictly BELOW the limit — so a narrower accumulator would
        // ADMIT it; a saturating one would report exactly `u64::MAX`, which is not greater
        // than the limit either, so it would admit it too. Only the `u128` measurement
        // refuses. That is the asymmetry the narrowing decision deliberately kept: the
        // LIMIT is `u64` so a stop's numbers fit the shared authority type, while the
        // MEASURED total stays `u128` so a stop is reached at all.
        let wide_overflow =
            wide_base.try_insert_with_budget(CollKey(1), 1, u64::MAX, CollisionBudget::UNBOUNDED);
        let (unit, allowed, observed, progress) = stop_facts(
            &wide_overflow,
            "a family total past the representable ceiling must refuse, not wrap into admission",
        );
        assert_eq!(unit, StructuralUnit::ExpandedWeight);
        assert_eq!(allowed, u64::MAX);
        assert_eq!(observed, u64::MAX);
        assert!(progress.contains(CollisionResource::ExpandedWeight.as_str_for_test()));
        assert_eq!(wide_base.len(), 1, "a refused insertion is atomic");

        // ABOVE the widest admissible envelope the MEASUREMENT is still exact, which is
        // what makes the refusal above correct rather than lucky. Reached through the
        // unbudgeted profiled path because, by construction since `max_expanded_weight`
        // became a `u64`, NO budget can admit a family this heavy — `CollisionBudget` is
        // the widest representable envelope, not the absence of one.
        let wide = wide_base.insert_profiled(CollKey(1), 1, u64::MAX).0;
        assert_eq!(wide.len(), 2);
        let mut wide_preflight = MutationFacts::default();
        let (_, wide_weight, _) = wide
            .insertion_preflight(
                CollKey(1).key_hash(),
                &CollKey(1),
                u64::MAX,
                &mut wide_preflight,
            )
            .expect("wide overwrite preflight succeeds");
        assert_eq!(wide_weight, 2 * u128::from(u64::MAX));
        let mut wide_tree = PMap::new();
        for key in 0..=INLINE_COLLISION_MAX as u64 {
            // Unbudgeted for the same reason: tree-tier aggregation must stay exact above
            // `u64` even though no envelope admits the result, because the candidate total
            // a refusal is computed FROM is aggregated by this same arithmetic.
            wide_tree = wide_tree.insert_profiled(CollKey(key), key, u64::MAX).0;
        }
        let wide_tree_weight = collision_bucket_for(&wide_tree, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Tree {
                    expanded_weight, ..
                } => Some(*expanded_weight),
                CollisionBucket::Inline(_) => None,
            })
            .expect("nine maximum-weight entries promote to the tree tier");
        assert_eq!(
            wide_tree_weight,
            (INLINE_COLLISION_MAX as u128 + 1) * u128::from(u64::MAX)
        );

        let recovered = map.insert(CollKey(8), 8);
        assert_eq!(recovered.len(), 9);
        assert_eq!(
            collision_contents(&recovered),
            (0..9).map(|key| (key, key)).collect::<Vec<_>>()
        );
    }

    #[test]
    fn collision_allocation_budget_is_schedule_independent_and_bounds_actual_work() {
        const CARDINALITY: usize = 257;
        let forward: Vec<u64> = (0..CARDINALITY as u64).collect();
        let reverse: Vec<u64> = forward.iter().rev().copied().collect();
        let mut shuffled = forward.clone();
        let mut rng = 0xB0D6_E7ED_C011_1510u64;
        for index in (1..shuffled.len()).rev() {
            let swap_with = (lcg(&mut rng) % (index as u64 + 1)) as usize;
            shuffled.swap(index, swap_with);
        }

        let mut declared_bound = None;
        for order in [&forward, &reverse, &shuffled] {
            let map = collision_map(order);
            let key = CollKey(CARDINALITY as u64);
            let mut preflight = MutationFacts::default();
            let (entries, weight, required) = map
                .insertion_preflight(key.key_hash(), &key, 1, &mut preflight)
                .expect("bounded shape arithmetic does not overflow");
            assert_eq!(entries, CARDINALITY + 1);
            assert_eq!(weight, (CARDINALITY + 1) as u128);
            match declared_bound {
                None => declared_bound = Some(required),
                Some(expected) => assert_eq!(
                    required, expected,
                    "resource verdict must not depend on AVL construction history"
                ),
            }

            let refused = map.try_insert_with_budget(
                key.clone(),
                CARDINALITY as u64,
                1,
                CollisionBudget {
                    max_collision_entries: CARDINALITY + 1,
                    max_expanded_weight: (CARDINALITY + 1) as u64,
                    max_fresh_nodes: required - 1,
                },
            );
            let (unit, _allowed, observed, progress) =
                stop_facts(&refused, "schedule-independent fresh-node bound");
            assert_eq!(unit, StructuralUnit::ProducedNodes);
            assert_eq!(observed, required as u64);
            assert!(progress.contains(CollisionResource::FreshNodes.as_str_for_test()));
            assert_eq!(map.len(), CARDINALITY);
            assert_eq!(map.get(&key), None);

            let (profiled, actual) = map.insert_profiled(key.clone(), CARDINALITY as u64, 1);
            assert!(
                actual.actual_fresh_nodes() <= required,
                "actual={} required={required}",
                actual.actual_fresh_nodes()
            );
            assert_eq!(profiled.get(&key), Some(&(CARDINALITY as u64)));
            let admitted = map
                .try_insert_with_budget(
                    key.clone(),
                    CARDINALITY as u64,
                    1,
                    CollisionBudget {
                        max_collision_entries: CARDINALITY + 1,
                        max_expanded_weight: (CARDINALITY + 1) as u64,
                        max_fresh_nodes: required,
                    },
                )
                .expect_admitted("the schedule-independent declared boundary is admitted");
            assert_eq!(collision_contents(&admitted), collision_contents(&profiled));
        }
    }

    #[test]
    fn all_collision_random_lifecycle_matches_btree_model_across_tiers() {
        let mut rng = 0xA11C_0111_5100_0001u64;
        let mut map = PMap::new();
        let mut model = BTreeMap::new();
        const KEY_SPACE: u64 = 512;
        for step in 0..10_000u64 {
            let key = lcg(&mut rng) % KEY_SPACE;
            if lcg(&mut rng) % 100 < 61 {
                let value = lcg(&mut rng);
                let collision_key = CollKey(key);
                let mut preflight = MutationFacts::default();
                let (_, _, required_fresh_nodes) = map
                    .insertion_preflight(
                        collision_key.key_hash(),
                        &collision_key,
                        1,
                        &mut preflight,
                    )
                    .expect("unit expanded weight cannot overflow");
                let (next, facts) = map.insert_profiled(collision_key, value, 1);
                assert!(
                    facts.actual_fresh_nodes() <= required_fresh_nodes,
                    "step={step}, actual={}, required={required_fresh_nodes}",
                    facts.actual_fresh_nodes()
                );
                map = next;
                model.insert(key, value);
            } else {
                map = map.remove(&CollKey(key));
                model.remove(&key);
            }
            assert_eq!(map.len(), model.len(), "step={step}");
            if step % 97 == 0 {
                let actual = collision_contents(&map);
                let expected = model
                    .iter()
                    .map(|(key, value)| (*key, *value))
                    .collect::<Vec<_>>();
                assert_eq!(actual, expected, "step={step}");
                for probe in 0..32 {
                    let key = (lcg(&mut rng) + probe) % KEY_SPACE;
                    assert_eq!(map.get(&CollKey(key)), model.get(&key), "step={step}");
                }
                if let Some(CollisionBucket::Tree { root, .. }) =
                    collision_bucket_for(&map, &CollKey(0))
                {
                    assert_collision_tree_invariants(root);
                }
            }
        }
    }

    fn profiled_collision_family(cardinality: usize) -> (PMap<CollKey, u64>, MutationFacts) {
        let mut map = PMap::new();
        let mut total = MutationFacts::default();
        for key in 0..cardinality as u64 {
            let (next, facts) = map.insert_profiled(CollKey(key), key, 1);
            total.comparisons = total.comparisons.saturating_add(facts.comparisons);
            total.fresh_map_nodes = total.fresh_map_nodes.saturating_add(facts.fresh_map_nodes);
            total.fresh_collision_nodes = total
                .fresh_collision_nodes
                .saturating_add(facts.fresh_collision_nodes);
            total.cloned_inline_entries = total
                .cloned_inline_entries
                .saturating_add(facts.cloned_inline_entries);
            map = next;
        }
        (map, total)
    }

    /// The adversarial case this bead exists for: an attacker who can choose keys
    /// crafts a family that all hashes to one 64-bit value, then keeps pushing.
    ///
    /// `CollKey` is not a mock — its keys genuinely share a `key_hash`, and the code
    /// under test is the production bucket, preflight, and budget. It models an
    /// attacker who has *found* collisions; finding them is assumed, not performed.
    ///
    /// Two properties have to hold together, and only the pair defends the boundary:
    /// the budget must actually bind (a refusal happens), and the refusal must be
    /// CHEAP. A bound that costs O(n) per refused attempt is not a defence — an
    /// attacker sending n requests still extracts O(n^2) work while being told "no"
    /// every time.
    #[test]
    fn an_adversarial_collision_family_binds_the_budget_with_bounded_refusal_work() {
        const ADMITTED: usize = 512;

        let mut map = PMap::new();
        for key in 0..ADMITTED as u64 {
            map = map
                .try_insert_with_budget(CollKey(key), key, 1, CollisionBudget::UNBOUNDED)
                .expect_admitted("the unbounded envelope admits the whole family");
        }
        assert_eq!(map.len(), ADMITTED);

        // Every entry shares one hash, so this is a single full-hash family in the
        // tree tier — the shape the attacker is trying to weaponize.
        let (_, len) = collision_bucket_for(&map, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Tree { root, len, .. } => Some((root, len)),
                CollisionBucket::Inline(_) => None,
            })
            .expect("an adversarial family must be in the tree tier");
        assert_eq!(*len, ADMITTED);

        // Exact boundary: a budget of exactly the resulting cardinality admits, and
        // one less refuses. `entries` counts the family AFTER the insertion, so
        // admitting the (ADMITTED+1)-th needs a budget of ADMITTED + 1.
        let at_limit = CollisionBudget {
            max_collision_entries: ADMITTED + 1,
            ..CollisionBudget::UNBOUNDED
        };
        let one_under = CollisionBudget {
            max_collision_entries: ADMITTED,
            ..CollisionBudget::UNBOUNDED
        };
        let grown = map
            .try_insert_with_budget(CollKey(ADMITTED as u64), 0, 1, at_limit)
            .expect_admitted("the exact budget admits");
        assert_eq!(grown.len(), ADMITTED + 1);

        let exhausted = map.try_insert_with_budget(CollKey(ADMITTED as u64), 0, 1, one_under);
        let (unit, allowed, observed, progress) = stop_facts(&exhausted, "entries one-under");
        assert_eq!(unit, StructuralUnit::ProducedNodes);
        assert_eq!(allowed, ADMITTED as u64);
        assert_eq!(observed, ADMITTED as u64 + 1);
        // Both finer facts survive the fold, on `progress`: which resource, and which
        // collision family. They are no longer typed fields, so this is what keeps them
        // asserted rather than merely present.
        assert!(progress.contains(CollisionResource::Entries.as_str_for_test()));
        assert!(
            progress.contains(&format!("{:016x}", CollKey(0).key_hash())),
            "the collision family must remain identifiable: {progress}"
        );

        // Atomic: a refused attempt leaves the receiver untouched. Not "mostly
        // unchanged" — the same length, and every prior key still resolves.
        assert_eq!(map.len(), ADMITTED);
        assert_eq!(map.get(&CollKey(ADMITTED as u64)), None);
        for probe in [0u64, (ADMITTED / 2) as u64, ADMITTED as u64 - 1] {
            assert_eq!(map.get(&CollKey(probe)), Some(&probe));
        }

        // The anti-DoS property: refusal cost is logarithmic in family size, not
        // linear. Measured as the comparisons the preflight actually charged.
        let log = ceil_log2(ADMITTED + 1);
        let refusal_bound = 2 * log + 2;
        let mut refusal_facts = MutationFacts::default();
        let hash = CollKey(0).key_hash();
        let bucket = collision_bucket_for(&map, &CollKey(0)).expect("family is present");
        let shape = bucket.insertion_shape(&CollKey(ADMITTED as u64), 1, &mut refusal_facts);
        assert!(shape.is_ok(), "the preflight itself must not fail");
        assert!(
            refusal_facts.comparisons <= refusal_bound,
            "refusing one adversarial insert cost {} comparisons, bound {refusal_bound} \
             for cardinality {ADMITTED}; a linear refusal path is an amplification vector",
            refusal_facts.comparisons
        );
        assert!(
            refusal_facts.comparisons < ADMITTED,
            "refusal work must be sublinear in the family the attacker built"
        );

        // Each dimension binds independently, so a budget cannot be evaded by
        // trading one resource against another.
        let weight_bound = map.try_insert_with_budget(
            CollKey(ADMITTED as u64),
            0,
            1,
            CollisionBudget {
                max_expanded_weight: ADMITTED as u64,
                ..CollisionBudget::UNBOUNDED
            },
        );
        let (unit, _, _, progress) = stop_facts(&weight_bound, "weight bound");
        assert_eq!(unit, StructuralUnit::ExpandedWeight);
        assert!(progress.contains(CollisionResource::ExpandedWeight.as_str_for_test()));
        assert!(progress.contains(&format!("{hash:016x}")));

        let node_bound = map.try_insert_with_budget(
            CollKey(ADMITTED as u64),
            0,
            1,
            CollisionBudget {
                max_fresh_nodes: 0,
                ..CollisionBudget::UNBOUNDED
            },
        );
        let (unit, _, _, progress) = stop_facts(&node_bound, "fresh-node bound");
        assert_eq!(unit, StructuralUnit::ProducedNodes);
        assert!(progress.contains(CollisionResource::FreshNodes.as_str_for_test()));

        // Recovery: the refusal is about the envelope, never about the key. Raising
        // the budget admits the very entry that was just refused, which is what makes
        // this inconclusive rather than a rejection.
        let recovered = map
            .try_insert_with_budget(CollKey(ADMITTED as u64), 0, 1, CollisionBudget::UNBOUNDED)
            .expect_admitted("a valid key is never rejected merely for colliding");
        assert_eq!(recovered.len(), ADMITTED + 1);
        assert_eq!(recovered.get(&CollKey(ADMITTED as u64)), Some(&0));

        println!(
            "adversarial collision evidence: cardinality={ADMITTED} \
             refusal_comparisons={} refusal_bound={refusal_bound} hash={hash:016x}",
            refusal_facts.comparisons
        );
    }

    #[test]
    fn collision_families_at_1k_and_10k_have_non_quadratic_exact_counters() {
        for cardinality in [1_000usize, 10_000] {
            let (map, facts) = profiled_collision_family(cardinality);
            assert_eq!(map.len(), cardinality);
            let (root, len) = collision_bucket_for(&map, &CollKey(0))
                .and_then(|bucket| match bucket {
                    CollisionBucket::Tree { root, len, .. } => Some((root, len)),
                    CollisionBucket::Inline(_) => None,
                })
                .expect("large collision family must use the tree tier");
            assert_eq!(*len, cardinality);
            assert_collision_tree_invariants(root);

            let log = ceil_log2(cardinality + 1);
            let comparison_bound = cardinality.saturating_mul(2 * log + 4);
            let allocation_bound =
                cardinality.saturating_mul(collision_tree_fresh_node_bound(cardinality) + 1);
            assert!(
                facts.comparisons <= comparison_bound,
                "cardinality={cardinality}, comparisons={}, bound={comparison_bound}",
                facts.comparisons
            );
            assert!(
                facts.actual_fresh_nodes() <= allocation_bound,
                "cardinality={cardinality}, allocations={}, bound={allocation_bound}",
                facts.actual_fresh_nodes()
            );
            assert_eq!(
                facts.fresh_map_nodes, cardinality,
                "one all-collision insert must allocate exactly one HAMT leaf"
            );
            assert_eq!(
                facts.cloned_inline_entries,
                INLINE_COLLISION_MAX * (INLINE_COLLISION_MAX + 1) / 2,
                "inline clone work is exact and stops permanently after promotion"
            );

            let legacy_vec_copies = cardinality.saturating_mul(cardinality - 1) / 2;
            assert!(
                facts.actual_fresh_nodes().saturating_mul(8) < legacy_vec_copies,
                "the planted whole-Vec-copy model must be decisively separated"
            );

            for probe in [0usize, cardinality / 2, cardinality - 1] {
                let (actual, comparisons) =
                    collision_lookup_comparisons(&map, &CollKey(probe as u64));
                assert_eq!(actual, Some(&(probe as u64)));
                assert!(
                    comparisons <= 2 * log + 2,
                    "cardinality={cardinality}, probe={probe}, comparisons={comparisons}"
                );
            }
            let (missing, comparisons) =
                collision_lookup_comparisons(&map, &CollKey(cardinality as u64 + 7));
            assert_eq!(missing, None);
            assert!(comparisons <= 2 * log + 2);

            println!(
                "collision complexity evidence: cardinality={cardinality} \
                 comparisons={} fresh_map_nodes={} fresh_collision_nodes={} \
                 cloned_inline_entries={} legacy_vec_copies={legacy_vec_copies}",
                facts.comparisons,
                facts.fresh_map_nodes,
                facts.fresh_collision_nodes,
                facts.cloned_inline_entries
            );
        }
    }

    #[test]
    fn large_collision_snapshots_share_the_tree_and_mutate_one_log_path() {
        let (map, _) = profiled_collision_family(10_000);
        let root_arc = map.root.as_ref().expect("non-empty map");
        let before = Arc::strong_count(root_arc);
        let snapshot = map.clone();
        assert_eq!(Arc::strong_count(root_arc), before + 1);

        let root = collision_bucket_for(&map, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Tree { root, .. } => Some(root),
                CollisionBucket::Inline(_) => None,
            })
            .expect("large family must be promoted");
        let old_pointers = collision_node_ptrs(root);
        let (mutated, facts) = map.insert_profiled(CollKey(10_000), 10_000, 1);
        let new_root = collision_bucket_for(&mutated, &CollKey(0))
            .and_then(|bucket| match bucket {
                CollisionBucket::Tree { root, .. } => Some(root),
                CollisionBucket::Inline(_) => None,
            })
            .expect("mutated family must remain promoted");
        let new_pointers = collision_node_ptrs(new_root);
        let shared = new_pointers
            .iter()
            .filter(|pointer| old_pointers.contains(pointer))
            .count();
        assert!(
            shared >= 10_000 - collision_tree_fresh_node_bound(10_001),
            "shared={shared}, fresh={}",
            facts.fresh_collision_nodes
        );
        assert_eq!(snapshot.len(), 10_000);
        assert_eq!(snapshot.get(&CollKey(10_000)), None);
        assert_eq!(mutated.get(&CollKey(10_000)), Some(&10_000));
        drop(snapshot);
        assert_eq!(Arc::strong_count(root_arc), before);
    }

    fn collision_map(order: &[u64]) -> PMap<CollKey, u64> {
        order.iter().fold(PMap::new(), |map, key| {
            map.insert(CollKey(*key), key.wrapping_mul(17))
        })
    }

    fn collision_contents(map: &PMap<CollKey, u64>) -> Vec<(u64, u64)> {
        map.iter().map(|(key, value)| (key.0, *value)).collect()
    }

    #[test]
    fn collision_bucket_lifecycle_is_canonical_under_every_build_order() {
        const CARDINALITY: u64 = 257;
        let forward_order: Vec<u64> = (0..CARDINALITY).collect();
        let reverse_order: Vec<u64> = forward_order.iter().rev().copied().collect();
        let mut shuffled_order = forward_order.clone();
        let mut rng = 0xC011_1510_0BAD_5EEDu64;
        for index in (1..shuffled_order.len()).rev() {
            let swap_with = (lcg(&mut rng) % (index as u64 + 1)) as usize;
            shuffled_order.swap(index, swap_with);
        }

        let mut forward = collision_map(&forward_order);
        let mut reverse = collision_map(&reverse_order);
        let mut shuffled = collision_map(&shuffled_order);
        let expected: Vec<(u64, u64)> = forward_order
            .iter()
            .map(|key| (*key, key.wrapping_mul(17)))
            .collect();

        assert_eq!(collision_contents(&forward), expected);
        assert_eq!(collision_contents(&reverse), expected);
        assert_eq!(collision_contents(&shuffled), expected);
        assert_eq!(format!("{forward:?}"), format!("{reverse:?}"));
        assert_eq!(format!("{forward:?}"), format!("{shuffled:?}"));
        assert_eq!(forward, reverse);
        assert_eq!(forward, shuffled);

        // Overwrite identical keys in opposing orders. Existing key objects stay
        // in their canonical slots; only values change.
        for key in forward_order.iter().step_by(3) {
            forward = forward.insert(CollKey(*key), key.wrapping_mul(31));
        }
        for key in reverse_order.iter().filter(|key| **key % 3 == 0) {
            reverse = reverse.insert(CollKey(*key), key.wrapping_mul(31));
        }
        for key in shuffled_order.iter().filter(|key| **key % 3 == 0) {
            shuffled = shuffled.insert(CollKey(*key), key.wrapping_mul(31));
        }
        assert_eq!(collision_contents(&forward), collision_contents(&reverse));
        assert_eq!(collision_contents(&forward), collision_contents(&shuffled));
        assert_eq!(format!("{forward:?}"), format!("{reverse:?}"));
        assert_eq!(format!("{forward:?}"), format!("{shuffled:?}"));
        assert_eq!(forward, reverse);
        assert_eq!(forward, shuffled);

        // Forks remain immutable while branches remove the same keys in distinct
        // orders, then reinsert them in a third pair of orders.
        let frozen = forward.clone();
        let frozen_contents = collision_contents(&frozen);
        let removed: Vec<u64> = forward_order
            .iter()
            .copied()
            .filter(|key| key % 5 == 0)
            .collect();
        for key in &removed {
            forward = forward.remove(&CollKey(*key));
        }
        for key in removed.iter().rev() {
            reverse = reverse.remove(&CollKey(*key));
        }
        assert_eq!(collision_contents(&forward), collision_contents(&reverse));
        assert_eq!(format!("{forward:?}"), format!("{reverse:?}"));
        assert_eq!(forward, reverse);
        assert_eq!(collision_contents(&frozen), frozen_contents);
        assert_eq!(collision_contents(&frozen), collision_contents(&shuffled));
        assert_eq!(format!("{frozen:?}"), format!("{shuffled:?}"));
        assert_eq!(frozen, shuffled);

        for key in removed.iter().rev() {
            forward = forward.insert(CollKey(*key), key.wrapping_mul(47));
        }
        for key in &removed {
            reverse = reverse.insert(CollKey(*key), key.wrapping_mul(47));
        }
        assert_eq!(collision_contents(&forward), collision_contents(&reverse));
        assert_eq!(format!("{forward:?}"), format!("{reverse:?}"));
        assert_eq!(forward, reverse);
        assert_eq!(forward.len(), CARDINALITY as usize);
    }

    #[test]
    fn near_collision_trie_exercises_every_hash_chunk_including_partial_top_chunk() {
        for shift in (0..=MAX_SHIFT).step_by(BITS as usize) {
            let low = ShapedKey {
                canonical: 0,
                hash: 0,
            };
            let high = ShapedKey {
                canonical: 1,
                hash: 1u64 << shift,
            };
            let singleton = PMap::new().insert(low.clone(), 0);
            let mut preflight = MutationFacts::default();
            let (_, _, required_fresh_nodes) = singleton
                .insertion_preflight(high.key_hash(), &high, 1, &mut preflight)
                .expect("unit expanded weight cannot overflow");
            let (forward, actual) = singleton.insert_profiled(high.clone(), 1, 1);
            assert_eq!(
                actual.actual_fresh_nodes(),
                required_fresh_nodes,
                "shift={shift}"
            );
            let refused = singleton.try_insert_with_budget(
                high.clone(),
                1,
                1,
                CollisionBudget {
                    max_collision_entries: 1,
                    max_expanded_weight: 1,
                    max_fresh_nodes: required_fresh_nodes.saturating_sub(1),
                },
            );
            let (unit, _, observed, progress) = stop_facts(&refused, "shaped-key fresh-node bound");
            assert_eq!(unit, StructuralUnit::ProducedNodes, "shift={shift}");
            assert!(
                progress.contains(CollisionResource::FreshNodes.as_str_for_test()),
                "shift={shift}"
            );
            assert_eq!(observed, required_fresh_nodes as u64, "shift={shift}");
            let reverse = PMap::new().insert(high, 1).insert(low, 0);
            let expected_nodes = (shift / BITS) as usize + 3;
            assert_eq!(forward.node_count(), expected_nodes, "shift={shift}");
            assert_eq!(reverse.node_count(), expected_nodes, "shift={shift}");
            assert_eq!(
                forward.iter().collect::<Vec<_>>(),
                reverse.iter().collect::<Vec<_>>(),
                "shift={shift}"
            );
        }

        // Only four real bits remain at shift 60; the five-bit mask must not
        // manufacture a seventeenth bucket or discard the high nibble.
        assert_eq!(chunk(u64::MAX, MAX_SHIFT), 15);
        let top_nibble = PMap::new()
            .insert(
                ShapedKey {
                    canonical: 0,
                    hash: 0,
                },
                0,
            )
            .insert(
                ShapedKey {
                    canonical: 15,
                    hash: 0xFu64 << MAX_SHIFT,
                },
                15,
            );
        assert_eq!(top_nibble.node_count(), (MAX_SHIFT / BITS) as usize + 3);

        // Exercise all divergence depths together, with a full-hash collision
        // bucket at zero, so insertion order cannot hide interactions between
        // the trie topology and the bucket tie-break.
        let mut mixed_keys = vec![
            ShapedKey {
                canonical: 0,
                hash: 0,
            },
            ShapedKey {
                canonical: 1,
                hash: 0,
            },
        ];
        mixed_keys.extend((0..=MAX_SHIFT).step_by(BITS as usize).enumerate().map(
            |(index, shift)| ShapedKey {
                canonical: index as u64 + 2,
                hash: 1u64 << shift,
            },
        ));
        let mixed_forward = mixed_keys.iter().fold(PMap::new(), |map, key| {
            map.insert(key.clone(), key.canonical)
        });
        let mixed_reverse = mixed_keys.iter().rev().fold(PMap::new(), |map, key| {
            map.insert(key.clone(), key.canonical)
        });
        assert_eq!(
            mixed_forward.iter().collect::<Vec<_>>(),
            mixed_reverse.iter().collect::<Vec<_>>()
        );
        assert_eq!(format!("{mixed_forward:?}"), format!("{mixed_reverse:?}"));
        assert_eq!(mixed_forward, mixed_reverse);
    }

    fn independently_built_deep_name(depth: u64) -> Name {
        (0..depth).fold(Name::anonymous(), Name::num)
    }

    #[test]
    fn pinned_name_order_handles_deep_full_hash_collisions_without_host_recursion() {
        const DEPTH: u64 = 20_000;
        let first = Name::num_overflowing(independently_built_deep_name(DEPTH), 11);
        let second = Name::num_overflowing(independently_built_deep_name(DEPTH), 29);
        assert_eq!(first.hash(), second.hash(), "overflowing Name nums collide");
        assert!(
            first < second,
            "the pinned Name.cmp order is the bucket CGSE"
        );

        let map = PMap::new()
            .insert(second.clone(), 29)
            .insert(first.clone(), 11);
        assert_eq!(numeric_leaf_order(&map), Some(vec![11, 29]));
        assert_eq!(map.get(&first), Some(&11));
        assert_eq!(map.get(&second), Some(&29));
    }

    fn colliding_environment_name(component: u64) -> Name {
        Name::num_overflowing(Name::str(Name::anonymous(), "fln-amv-collision"), component)
    }

    fn collision_axiom(name: Name) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name,
                level_params: vec![],
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        })
    }

    fn partitioned_insertion_order(
        cardinality: usize,
        partitions: usize,
        rotation: usize,
    ) -> Vec<u64> {
        let mut rows: Vec<Vec<u64>> = (0..partitions)
            .map(|partition| {
                let mut row: Vec<u64> = (partition..cardinality)
                    .step_by(partitions)
                    .map(|index| index as u64)
                    .collect();
                if partition % 2 == 0 {
                    row.reverse();
                }
                row
            })
            .collect();
        rows.rotate_left(rotation % partitions);
        rows.into_iter().flatten().collect()
    }

    fn build_collision_environment(order: &[u64]) -> Option<(PMap<Name, u64>, Environment)> {
        let mut enumeration = PMap::new();
        let mut environment = Environment::new();
        for component in order {
            let name = colliding_environment_name(*component);
            enumeration = enumeration.insert(name.clone(), *component);
            environment = environment.add_decl(collision_axiom(name)).ok()?;
        }
        Some((enumeration, environment))
    }

    fn numeric_leaf_order(map: &PMap<Name, u64>) -> Option<Vec<u64>> {
        map.iter()
            .map(|(name, _)| match name.leaf_view() {
                LeafView::Num(component) => Some(component),
                LeafView::Anonymous | LeafView::Str(_) => None,
            })
            .collect()
    }

    fn json_u64_array(values: &[u64]) -> String {
        let body = values
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    }

    fn json_u64_matrix(rows: &[Vec<u64>]) -> String {
        let body = rows
            .iter()
            .map(|row| json_u64_array(row))
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    }

    fn u64_sequence_root(values: &[u64]) -> String {
        let mut bytes = Vec::with_capacity(std::mem::size_of_val(values));
        for value in values {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        format!("fln-fixture:{}", hash(Domain::Fixture, &bytes))
    }

    fn json_string(value: &str) -> String {
        let mut encoded = String::from("\"");
        for ch in value.chars() {
            match ch {
                '"' => encoded.push_str("\\\""),
                '\\' => encoded.push_str("\\\\"),
                '\u{08}' => encoded.push_str("\\b"),
                '\u{0c}' => encoded.push_str("\\f"),
                '\n' => encoded.push_str("\\n"),
                '\r' => encoded.push_str("\\r"),
                '\t' => encoded.push_str("\\t"),
                control if control <= '\u{1f}' => {
                    encoded.push_str(&format!("\\u{:04x}", control as u32));
                }
                ordinary => encoded.push(ordinary),
            }
        }
        encoded.push('"');
        encoded
    }

    fn json_string_array(values: &[String]) -> String {
        let body = values
            .iter()
            .map(|value| json_string(value))
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    }

    #[test]
    fn robot_json_string_escapes_every_control_character_class() {
        let input: String = [
            '\0', '\u{1f}', '"', '\\', '\n', '\r', '\t', '\u{08}', '\u{0c}',
        ]
        .into_iter()
        .collect();
        assert_eq!(
            json_string(&input),
            "\"\\u0000\\u001f\\\"\\\\\\n\\r\\t\\b\\f\""
        );
    }

    struct ScheduleEvidence {
        insertion_order: Vec<u64>,
        enumeration: Vec<u64>,
        enumeration_nodes: usize,
        environment_entries: usize,
        root: LogicalRoot,
    }

    fn concurrent_schedule_evidence(cardinality: usize, threads: usize) -> Vec<ScheduleEvidence> {
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..threads)
                .map(|worker| {
                    scope.spawn(move || {
                        let insertion_order =
                            partitioned_insertion_order(cardinality, threads, worker);
                        let (enumeration, environment) =
                            build_collision_environment(&insertion_order)?;
                        Some(ScheduleEvidence {
                            insertion_order,
                            enumeration: numeric_leaf_order(&enumeration)?,
                            enumeration_nodes: enumeration.node_count(),
                            environment_entries: environment.len(),
                            root: environment.logical_root(&KVMap::new()),
                        })
                    })
                })
                .collect();
            let mut evidence = Vec::with_capacity(threads);
            for handle in handles {
                if let Ok(Some(row)) = handle.join() {
                    evidence.push(row);
                }
            }
            evidence
        })
    }

    struct CollisionResourceScheduleEvidence {
        insertion_order: Vec<u64>,
        enumeration: Vec<u64>,
        environment_entries: usize,
        environment_root: LogicalRoot,
        recovery_root: LogicalRoot,
        representation_tier: &'static str,
        comparisons: usize,
        fresh_map_nodes: usize,
        fresh_collision_nodes: usize,
        cloned_inline_entries: usize,
        collision_nodes: usize,
        snapshot_shared_map_root: bool,
        snapshot_root_arc_bumps: usize,
        snapshot_shared_collision_nodes: usize,
        append_shared_collision_nodes: usize,
        append_fresh_nodes: usize,
        max_lookup_comparisons: usize,
        required_fresh_nodes: usize,
        refusal_resource: CollisionResource,
        refusal_limit: u128,
        refusal_attempted: u128,
    }

    fn build_collision_resource_schedule(
        order: &[u64],
    ) -> Option<CollisionResourceScheduleEvidence> {
        let mut enumeration = PMap::new();
        let mut environment = Environment::new();
        let mut totals = MutationFacts::default();
        for component in order {
            let name = colliding_environment_name(*component);
            let (next, facts) = enumeration.insert_profiled(name.clone(), *component, 1);
            totals.comparisons = totals.comparisons.saturating_add(facts.comparisons);
            totals.fresh_map_nodes = totals.fresh_map_nodes.saturating_add(facts.fresh_map_nodes);
            totals.fresh_collision_nodes = totals
                .fresh_collision_nodes
                .saturating_add(facts.fresh_collision_nodes);
            totals.cloned_inline_entries = totals
                .cloned_inline_entries
                .saturating_add(facts.cloned_inline_entries);
            enumeration = next;
            environment = environment.add_decl(collision_axiom(name)).ok()?;
        }

        let probe = colliding_environment_name(0);
        let CollisionBucket::Tree { root, len, .. } = collision_bucket_for(&enumeration, &probe)?
        else {
            return None;
        };
        let collision_nodes = *len;
        let old_collision_pointers = collision_node_ptrs(root);
        let map_root_refs_before = enumeration.root.as_ref().map_or(0, Arc::strong_count);
        let snapshot = enumeration.clone();
        let map_root_refs_after = enumeration.root.as_ref().map_or(0, Arc::strong_count);
        let snapshot_root_arc_bumps = map_root_refs_after.saturating_sub(map_root_refs_before);
        let snapshot_shared_map_root = match (&enumeration.root, &snapshot.root) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        };
        let snapshot_shared_collision_nodes = match collision_bucket_for(&snapshot, &probe)? {
            CollisionBucket::Tree {
                root: snapshot_root,
                len: snapshot_len,
                ..
            } if Arc::ptr_eq(root, snapshot_root) => *snapshot_len,
            CollisionBucket::Tree {
                root: snapshot_root,
                ..
            } => collision_node_ptrs(snapshot_root)
                .intersection(&old_collision_pointers)
                .count(),
            CollisionBucket::Inline(_) => 0,
        };

        let next_component = order.len() as u64;
        let next_name = colliding_environment_name(next_component);
        let mut preflight = MutationFacts::default();
        let (next_len, next_weight, required_fresh_nodes) = enumeration
            .insertion_preflight(next_name.hash(), &next_name, 1, &mut preflight)
            .ok()?;
        let exact_budget = CollisionBudget {
            max_collision_entries: next_len,
            // The measured total is `u128`; the budget is `u64` after the narrowing. A
            // model input that does not fit is out of this model's domain, so it declines
            // rather than clamping to a budget it did not mean.
            max_expanded_weight: u64::try_from(next_weight).ok()?,
            max_fresh_nodes: required_fresh_nodes,
        };
        let refusal = enumeration
            .try_insert_with_budget(
                next_name.clone(),
                next_component,
                1,
                CollisionBudget {
                    max_fresh_nodes: required_fresh_nodes.saturating_sub(1),
                    ..exact_budget
                },
            )
            .stop_opt()?;
        let InconclusiveCause::ResourceExhausted { usage } = &refusal.cause else {
            return None;
        };
        let progress = refusal.progress.as_ref().map(|p| p.text()).unwrap_or("");
        if usage.reason
            != (ResourceReason::StructuralBudget {
                unit: StructuralUnit::ProducedNodes,
            })
            || !progress.contains(CollisionResource::FreshNodes.as_str_for_test())
            || usage.allowed != required_fresh_nodes.saturating_sub(1) as u64
            || usage.observed != required_fresh_nodes as u64
            || enumeration.get(&next_name).is_some()
        {
            return None;
        }

        let admitted = enumeration
            .try_insert_with_budget(next_name.clone(), next_component, 1, exact_budget)
            .admitted_opt()?;
        let (profiled, append_facts) =
            enumeration.insert_profiled(next_name.clone(), next_component, 1);
        if admitted != profiled || append_facts.actual_fresh_nodes() > required_fresh_nodes {
            return None;
        }
        let CollisionBucket::Tree {
            root: appended_root,
            ..
        } = collision_bucket_for(&profiled, &probe)?
        else {
            return None;
        };
        let appended_pointers = collision_node_ptrs(appended_root);
        let append_shared_collision_nodes = appended_pointers
            .intersection(&old_collision_pointers)
            .count();

        let mut max_lookup_comparisons = 0usize;
        for component in [0, order.len() / 2, order.len().saturating_sub(1)] {
            let key = colliding_environment_name(component as u64);
            let (value, comparisons) = collision_lookup_comparisons(&enumeration, &key);
            if value != Some(&(component as u64)) {
                return None;
            }
            max_lookup_comparisons = max_lookup_comparisons.max(comparisons);
        }
        let missing = colliding_environment_name(next_component.saturating_add(17));
        let (missing_value, missing_comparisons) =
            collision_lookup_comparisons(&enumeration, &missing);
        if missing_value.is_some() {
            return None;
        }
        max_lookup_comparisons = max_lookup_comparisons.max(missing_comparisons);

        let recovery = environment.add_decl(collision_axiom(next_name)).ok()?;
        let result = CollisionResourceScheduleEvidence {
            insertion_order: order.to_vec(),
            enumeration: numeric_leaf_order(&enumeration)?,
            environment_entries: environment.len(),
            environment_root: environment.logical_root(&KVMap::new()),
            recovery_root: recovery.logical_root(&KVMap::new()),
            representation_tier: "persistent-avl",
            comparisons: totals.comparisons,
            fresh_map_nodes: totals.fresh_map_nodes,
            fresh_collision_nodes: totals.fresh_collision_nodes,
            cloned_inline_entries: totals.cloned_inline_entries,
            collision_nodes,
            snapshot_shared_map_root,
            snapshot_root_arc_bumps,
            snapshot_shared_collision_nodes,
            append_shared_collision_nodes,
            append_fresh_nodes: append_facts.actual_fresh_nodes(),
            max_lookup_comparisons,
            required_fresh_nodes,
            refusal_resource: CollisionResource::FreshNodes,
            refusal_limit: u128::from(usage.allowed),
            refusal_attempted: u128::from(usage.observed),
        };
        drop(snapshot);
        Some(result)
    }

    fn concurrent_collision_resource_evidence(
        cardinality: usize,
        threads: usize,
    ) -> Vec<CollisionResourceScheduleEvidence> {
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..threads)
                .map(|worker| {
                    scope.spawn(move || {
                        let insertion_order =
                            partitioned_insertion_order(cardinality, threads, worker);
                        build_collision_resource_schedule(&insertion_order)
                    })
                })
                .collect();
            let mut evidence = Vec::with_capacity(threads);
            for handle in handles {
                if let Ok(Some(row)) = handle.join() {
                    evidence.push(row);
                }
            }
            evidence
        })
    }

    fn json_usize_array(values: &[usize]) -> String {
        let body = values
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    }

    fn json_u128_array(values: &[u128]) -> String {
        let body = values
            .iter()
            .map(u128::to_string)
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    }

    #[test]
    fn environment_collision_resource_e2e_emits_detailed_evidence() {
        const CARDINALITY: usize = 1_000;
        const THREAD_MATRIX: [usize; 3] = [1, 8, 32];
        let expected_order: Vec<u64> = (0..CARDINALITY as u64).collect();
        let expected_avl_height = collision_tree_max_height(CARDINALITY);
        let expected_comparison_bound =
            CARDINALITY.saturating_mul(expected_avl_height.saturating_add(4));
        let expected_lookup_bound = expected_avl_height;
        let expected_inline_clone_bound = INLINE_COLLISION_MAX * (INLINE_COLLISION_MAX + 1) / 2;
        let expected_tree_fresh_bound = collision_tree_fresh_node_bound(CARDINALITY + 1);
        let expected_append_sharing = CARDINALITY.saturating_sub(expected_tree_fresh_bound);
        let legacy_vector_copies = CARDINALITY.saturating_mul(CARDINALITY - 1) / 2;
        let started = std::time::Instant::now();
        let mut expected_root = None;
        let mut expected_recovery_root = None;
        let mut expected_required_fresh_nodes = None;
        let mut run_id = std::env::var("FLN_ENV_E2E_RUN_ID")
            .unwrap_or_else(|_| "unit".to_string())
            .chars()
            .filter(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'))
            .collect::<String>();
        if run_id.is_empty() {
            run_id.push_str("unit");
        }
        let artifact_fallback =
            std::env::var("FLN_ENV_E2E_ARTIFACT").unwrap_or_else(|_| "stdout".to_string());
        let stdout_artifact = std::env::var("FLN_ENV_E2E_STDOUT_ARTIFACT")
            .unwrap_or_else(|_| artifact_fallback.clone());
        let stderr_artifact =
            std::env::var("FLN_ENV_E2E_STDERR_ARTIFACT").unwrap_or(artifact_fallback);
        let cache_state =
            std::env::var("FLN_ENV_E2E_CACHE_STATE").unwrap_or_else(|_| "uncontrolled".to_string());
        let argv = std::env::var("FLN_ENV_E2E_ARGV").unwrap_or_else(|_| {
            "cargo test -p fln-env pmap::tests::environment_collision_resource_e2e_emits_detailed_evidence -- --exact --nocapture".to_string()
        });
        let cwd = std::env::current_dir()
            .map(|path| path.to_string_lossy().into_owned())
            .unwrap_or_else(|_| "unknown".to_string());
        let canonical_input_root = u64_sequence_root(&expected_order);

        for threads in THREAD_MATRIX {
            let schedule_started_us = started.elapsed().as_micros();
            let schedules = concurrent_collision_resource_evidence(CARDINALITY, threads);
            let schedule_finished_us = started.elapsed().as_micros();
            assert_eq!(
                schedules.len(),
                threads,
                "collision resource schedule missing: threads={threads}"
            );
            let representative = schedules.first().expect("the matrix is non-empty");
            let distinct_orders = schedules
                .iter()
                .map(|schedule| &schedule.insertion_order)
                .collect::<std::collections::BTreeSet<_>>()
                .len();
            assert_eq!(distinct_orders, threads, "threads={threads}");

            for schedule in &schedules {
                assert_eq!(schedule.enumeration, expected_order, "threads={threads}");
                assert_eq!(schedule.environment_entries, CARDINALITY);
                assert_eq!(schedule.representation_tier, "persistent-avl");
                assert!(schedule.comparisons <= expected_comparison_bound);
                assert_eq!(schedule.fresh_map_nodes, CARDINALITY);
                assert_eq!(schedule.cloned_inline_entries, expected_inline_clone_bound);
                assert_eq!(schedule.collision_nodes, CARDINALITY);
                assert!(schedule.snapshot_shared_map_root);
                assert_eq!(schedule.snapshot_root_arc_bumps, 1);
                assert_eq!(schedule.snapshot_shared_collision_nodes, CARDINALITY);
                assert!(schedule.append_shared_collision_nodes >= expected_append_sharing);
                assert!(schedule.append_fresh_nodes <= schedule.required_fresh_nodes);
                assert!(schedule.max_lookup_comparisons <= expected_lookup_bound);
                assert_eq!(schedule.refusal_resource, CollisionResource::FreshNodes);
                assert_eq!(
                    schedule.refusal_limit,
                    usize_as_u128(schedule.required_fresh_nodes.saturating_sub(1))
                );
                assert_eq!(
                    schedule.refusal_attempted,
                    usize_as_u128(schedule.required_fresh_nodes)
                );
                match expected_root {
                    None => expected_root = Some(schedule.environment_root),
                    Some(root) => assert_eq!(schedule.environment_root, root),
                }
                match expected_recovery_root {
                    None => expected_recovery_root = Some(schedule.recovery_root),
                    Some(root) => assert_eq!(schedule.recovery_root, root),
                }
                match expected_required_fresh_nodes {
                    None => expected_required_fresh_nodes = Some(schedule.required_fresh_nodes),
                    Some(required) => assert_eq!(schedule.required_fresh_nodes, required),
                }
            }

            let comparison_counts: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.comparisons)
                .collect();
            let fresh_map_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.fresh_map_nodes)
                .collect();
            let fresh_collision_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.fresh_collision_nodes)
                .collect();
            let cloned_inline_entries: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.cloned_inline_entries)
                .collect();
            let snapshot_shared_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.snapshot_shared_collision_nodes)
                .collect();
            let snapshot_root_arc_bumps: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.snapshot_root_arc_bumps)
                .collect();
            let collision_node_counts: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.collision_nodes)
                .collect();
            let append_shared_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.append_shared_collision_nodes)
                .collect();
            let append_fresh_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.append_fresh_nodes)
                .collect();
            let lookup_comparisons: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.max_lookup_comparisons)
                .collect();
            let required_fresh_nodes: Vec<usize> = schedules
                .iter()
                .map(|schedule| schedule.required_fresh_nodes)
                .collect();
            let refusal_attempted: Vec<u128> = schedules
                .iter()
                .map(|schedule| schedule.refusal_attempted)
                .collect();
            let refusal_limits: Vec<u128> = schedules
                .iter()
                .map(|schedule| schedule.refusal_limit)
                .collect();
            let worker_insertion_order_roots: Vec<String> = schedules
                .iter()
                .map(|schedule| u64_sequence_root(&schedule.insertion_order))
                .collect();
            let worker_enumeration_roots: Vec<String> = schedules
                .iter()
                .map(|schedule| u64_sequence_root(&schedule.enumeration))
                .collect();
            let worker_roots: Vec<String> = schedules
                .iter()
                .map(|schedule| schedule.environment_root.to_string())
                .collect();
            let worker_recovery_roots: Vec<String> = schedules
                .iter()
                .map(|schedule| schedule.recovery_root.to_string())
                .collect();
            let root = expected_root.expect("at least one environment root");
            let recovery_root =
                expected_recovery_root.expect("at least one recovered environment root");
            println!(
                "{{\"schema\":\"fln.e2e.environment-resource-collision\",\"version\":1,\
                 \"run_id\":{},\"bead\":\"fln-amv.13\",\
                 \"claim_id\":\"fln-amv.13-resource-bounded-collisions\",\
                 \"claim_type\":\"bounded_model\",\"invariant_id\":\"FL-INV-01\",\
                 \"invariant_relation\":\"supports-local-pmap-slice\",\
                 \"gate_id\":\"PG-5\",\"gate_relation\":\"partial-component-evidence\",\
                 \"parity_ledger_row\":\"not_applicable_internal_data_structure_resource_bound\",\
                 \"data_grade\":\"verified\",\"epoch\":\"lean-v4.32.0\",\
                 \"mode\":\"sound\",\"profile\":\"e2e\",\"platform\":\"{}-{}\",\
                 \"seed\":\"partition-rotation-v1\",\
                 \"cache_state\":{},\"canonical_input_root\":\"{canonical_input_root}\",\
                 \"scenario\":\"collision-resource-schedule-matrix\",\
                 \"schedule_id\":\"partitioned-{threads}\",\"status\":\"pass\",\
                 \"cwd\":{},\"argv\":[{}],\"stdout_artifact\":{},\"stderr_artifact\":{},\
                 \"collision_cardinality\":{CARDINALITY},\"collision_hash\":\"{:016x}\",\
                 \"threads\":{threads},\"workers_built\":{},\"distinct_insertion_orders\":{distinct_orders},\
                 \"representative_insertion_order\":{},\"worker_insertion_order_roots\":{},\
                 \"expected_order\":{},\"actual_order\":{},\
                 \"worker_enumeration_roots\":{},\
                 \"expected_root\":\"{root}\",\"actual_root\":\"{}\",\"worker_roots\":{},\
                 \"expected_recovery_root\":\"{recovery_root}\",\"actual_recovery_root\":\"{}\",\
                 \"worker_recovery_roots\":{},\"representation_tier\":\"persistent-avl\",\
                 \"secondary_identity\":\"exact-PKey-Ord-with-Eq-consistency\",\
                 \"secondary_hashing\":\"none\",\
                 \"secondary_identity_collision_behavior\":\"Ord-equal-overwrites;Ord-distinct-path-copies\",\
                 \"promotion_cardinality\":{},\"demotion_cardinality\":{},\
                 \"comparisons\":{},\"fresh_map_nodes\":{},\"fresh_collision_nodes\":{},\
                 \"cloned_inline_entries\":{},\"final_collision_nodes\":{},\
                 \"snapshot_root_arc_bumps\":{},\"snapshot_shared_collision_nodes\":{},\
                 \"append_shared_collision_nodes\":{},\"append_fresh_nodes\":{},\
                 \"max_lookup_comparisons\":{},\
                 \"budget\":{{\"max_collision_entries\":{},\"max_expanded_weight\":{},\
                 \"admission_max_fresh_nodes\":{},\"refusal_max_fresh_nodes\":{},\
                 \"refusal_resource\":\"FreshNodes\",\
                 \"refusal_attempted\":{},\"failure_atomic\":true,\"exact_boundary_recovery\":true}},\
                 \"bounds\":{{\"construction_comparisons\":{expected_comparison_bound},\
                 \"inline_cloned_entries\":{expected_inline_clone_bound},\
                 \"append_minimum_shared_nodes\":{expected_append_sharing},\
                 \"lookup_comparisons\":{expected_lookup_bound},\
                 \"maximum_avl_height\":{expected_avl_height},\
                 \"tree_fresh_nodes_per_insert\":{expected_tree_fresh_bound},\
                 \"legacy_vector_copies\":{legacy_vector_copies}}},\
                 \"resources\":{{\"expanded_weight\":{CARDINALITY},\
                 \"environment_entries\":{CARDINALITY},\"timing_used_as_gate\":false}},\
                 \"monotonic_start_us\":{schedule_started_us},\
                 \"monotonic_end_us\":{schedule_finished_us},\"duration_us\":{},\
                 \"timing_used_as_gate\":false,\"process_exit\":0,\"signal\":null,\
                 \"first_divergence\":null,\
                 \"cleanup_status\":\"retained_by_policy\",\
                 \"final_state\":\"typed-refusal-followed-by-exact-bound-recovery\"}}",
                json_string(&run_id),
                std::env::consts::OS,
                std::env::consts::ARCH,
                json_string(&cache_state),
                json_string(&cwd),
                json_string(&argv),
                json_string(&stdout_artifact),
                json_string(&stderr_artifact),
                colliding_environment_name(0).hash(),
                schedules.len(),
                json_u64_array(&representative.insertion_order),
                json_string_array(&worker_insertion_order_roots),
                json_u64_array(&expected_order),
                json_u64_array(&representative.enumeration),
                json_string_array(&worker_enumeration_roots),
                representative.environment_root,
                json_string_array(&worker_roots),
                representative.recovery_root,
                json_string_array(&worker_recovery_roots),
                INLINE_COLLISION_MAX + 1,
                INLINE_COLLISION_MAX,
                json_usize_array(&comparison_counts),
                json_usize_array(&fresh_map_nodes),
                json_usize_array(&fresh_collision_nodes),
                json_usize_array(&cloned_inline_entries),
                json_usize_array(&collision_node_counts),
                json_usize_array(&snapshot_root_arc_bumps),
                json_usize_array(&snapshot_shared_nodes),
                json_usize_array(&append_shared_nodes),
                json_usize_array(&append_fresh_nodes),
                json_usize_array(&lookup_comparisons),
                CARDINALITY + 1,
                CARDINALITY + 1,
                json_usize_array(&required_fresh_nodes),
                json_u128_array(&refusal_limits),
                json_u128_array(&refusal_attempted),
                schedule_finished_us - schedule_started_us,
            );
        }
    }

    #[test]
    fn environment_collision_e2e_emits_detailed_real_path_evidence() {
        const CARDINALITY: usize = 96;
        const THREAD_MATRIX: [usize; 3] = [1, 8, 32];
        let started = std::time::Instant::now();
        let expected_order: Vec<u64> = (0..CARDINALITY as u64).collect();
        let mut expected_root = None;
        let mut run_id = std::env::var("FLN_ENV_E2E_RUN_ID")
            .unwrap_or_else(|_| "unit".to_string())
            .chars()
            .filter(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'))
            .collect::<String>();
        if run_id.is_empty() {
            run_id.push_str("unit");
        }
        let mut input_bytes = Vec::with_capacity(CARDINALITY * std::mem::size_of::<u64>());
        for component in &expected_order {
            input_bytes.extend_from_slice(&component.to_le_bytes());
        }
        let canonical_input_root = hash(Domain::Fixture, &input_bytes);
        let cwd = std::env::current_dir()
            .map(|path| path.to_string_lossy().into_owned())
            .unwrap_or_else(|_| "unknown".to_string());
        let artifact_fallback =
            std::env::var("FLN_ENV_E2E_ARTIFACT").unwrap_or_else(|_| "stdout".to_string());
        let stdout_artifact = std::env::var("FLN_ENV_E2E_STDOUT_ARTIFACT")
            .unwrap_or_else(|_| artifact_fallback.clone());
        let stderr_artifact =
            std::env::var("FLN_ENV_E2E_STDERR_ARTIFACT").unwrap_or(artifact_fallback);
        let argv = std::env::var("FLN_ENV_E2E_ARGV").unwrap_or_else(|_| {
            "cargo test -p fln-env pmap::tests::environment_collision_e2e_emits_detailed_real_path_evidence -- --exact --nocapture".to_string()
        });
        let cache_state =
            std::env::var("FLN_ENV_E2E_CACHE_STATE").unwrap_or_else(|_| "uncontrolled".to_string());
        let cwd_json = json_string(&cwd);
        let stdout_artifact_json = json_string(&stdout_artifact);
        let stderr_artifact_json = json_string(&stderr_artifact);
        let argv_json = json_string(&argv);
        let cache_state_json = json_string(&cache_state);

        for threads in THREAD_MATRIX {
            let schedule_started_us = started.elapsed().as_micros();
            let schedules = concurrent_schedule_evidence(CARDINALITY, threads);
            let schedule_finished_us = started.elapsed().as_micros();
            assert_eq!(schedules.len(), threads, "threads={threads}");
            let Some(representative) = schedules.first() else {
                continue;
            };
            for schedule in &schedules {
                assert_eq!(schedule.insertion_order.len(), CARDINALITY);
                assert_eq!(
                    schedule.enumeration, expected_order,
                    "collision enumeration diverged: threads={threads}"
                );
                match expected_root {
                    None => expected_root = Some(schedule.root),
                    Some(expected) => assert_eq!(schedule.root, expected, "threads={threads}"),
                }
            }
            let root = expected_root.unwrap_or(representative.root);
            let distinct_orders = schedules
                .iter()
                .map(|schedule| &schedule.insertion_order)
                .collect::<std::collections::BTreeSet<_>>()
                .len();
            assert_eq!(distinct_orders, threads, "threads={threads}");
            let worker_roots: Vec<String> = schedules
                .iter()
                .map(|schedule| schedule.root.to_string())
                .collect();
            let worker_insertion_orders: Vec<Vec<u64>> = schedules
                .iter()
                .map(|schedule| schedule.insertion_order.clone())
                .collect();
            let worker_enumerations: Vec<Vec<u64>> = schedules
                .iter()
                .map(|schedule| schedule.enumeration.clone())
                .collect();
            let enumeration_nodes: Vec<u64> = schedules
                .iter()
                .map(|schedule| schedule.enumeration_nodes as u64)
                .collect();
            let environment_entries: Vec<u64> = schedules
                .iter()
                .map(|schedule| schedule.environment_entries as u64)
                .collect();
            println!(
                "{{\"schema\":\"fln.e2e.environment-collision\",\"version\":2,\"run_id\":\"{run_id}\",\"bead\":\"fln-amv.10\",\"claim_id\":\"fln-amv.10-collision-canonicality\",\"claim_type\":\"bounded_model\",\"invariant_id\":\"FL-INV-01\",\"invariant_relation\":\"supports-local-pmap-slice\",\"gate_id\":\"PG-5\",\"gate_relation\":\"partial-component-evidence\",\"parity_ledger_row\":\"not_applicable_internal_data_structure_determinism\",\"data_grade\":\"verified\",\"epoch\":\"lean-v4.32.0\",\"mode\":\"sound\",\"profile\":\"e2e\",\"platform\":\"{}-{}\",\"seed\":\"partition-rotation-v1\",\"cache_state\":{cache_state_json},\"canonical_input_root\":\"fln-fixture:{canonical_input_root}\",\"scenario\":\"full-hash-collision-schedule-matrix\",\"schedule_id\":\"partitioned-{threads}\",\"status\":\"pass\",\"cwd\":{cwd_json},\"argv\":[{argv_json}],\"stdout_artifact\":{stdout_artifact_json},\"stderr_artifact\":{stderr_artifact_json},\"collision_cardinality\":{CARDINALITY},\"collision_hash\":\"{:016x}\",\"threads\":{threads},\"workers_built\":{},\"distinct_insertion_orders\":{distinct_orders},\"representative_insertion_order\":{},\"worker_insertion_orders\":{},\"expected_enumeration\":{},\"actual_enumeration\":{},\"worker_enumerations\":{},\"expected_root\":\"{root}\",\"actual_root\":\"{}\",\"worker_roots\":{},\"enumeration_insert_operations\":{},\"environment_insert_operations\":{},\"environment_duplicate_checks\":{},\"observed_enumeration_nodes\":{},\"observed_environment_entries\":{},\"theoretical_fresh_node_bound_per_insert\":{},\"theoretical_replaced_node_bound_per_insert\":{},\"operation_budget\":{{\"max_collision_cardinality\":{CARDINALITY},\"thread_matrix\":[1,8,32]}},\"bucket_policy\":\"PKey-Ord\",\"lookup_complexity\":\"O(bucket)\",\"insert_complexity\":\"O(log(bucket))-comparisons-plus-O(bucket)-clone-shift\",\"resource_followup\":\"fln-amv.13\",\"monotonic_start_us\":{schedule_started_us},\"monotonic_end_us\":{schedule_finished_us},\"duration_us\":{},\"timing_used_as_gate\":false,\"process_exit\":0,\"signal\":null,\"first_divergence\":null,\"cleanup_status\":\"retained_by_policy\",\"final_state\":\"canonical-enumeration-and-root-verified\"}}",
                std::env::consts::OS,
                std::env::consts::ARCH,
                colliding_environment_name(0).hash(),
                schedules.len(),
                json_u64_array(&representative.insertion_order),
                json_u64_matrix(&worker_insertion_orders),
                json_u64_array(&expected_order),
                json_u64_array(&representative.enumeration),
                json_u64_matrix(&worker_enumerations),
                representative.root,
                json_string_array(&worker_roots),
                CARDINALITY * schedules.len(),
                CARDINALITY * schedules.len(),
                CARDINALITY * schedules.len(),
                json_u64_array(&enumeration_nodes),
                json_u64_array(&environment_entries),
                2 * MAX_DEPTH,
                MAX_DEPTH,
                schedule_finished_us - schedule_started_us,
            );
        }
    }

    #[test]
    fn iteration_order_is_insertion_order_independent() {
        let pairs: Vec<(u64, u64)> = (0..500u64).map(|i| (i, i.wrapping_mul(10))).collect();

        let mut forward: PMap<HKey, u64> = PMap::new();
        for (k, v) in &pairs {
            forward = forward.insert(HKey(*k), *v);
        }

        let mut shuffled = pairs.clone();
        let mut rng = 0x5EED_5EED_5EED_5EEDu64;
        for i in (1..shuffled.len()).rev() {
            let j = (lcg(&mut rng) % (i as u64 + 1)) as usize;
            shuffled.swap(i, j);
        }
        assert_ne!(shuffled, pairs);
        let mut permuted: PMap<HKey, u64> = PMap::new();
        for (k, v) in &shuffled {
            permuted = permuted.insert(HKey(*k), *v);
        }

        assert_eq!(forward.len(), permuted.len());
        let order_a: Vec<(u64, u64)> = forward.iter().map(|(k, v)| (k.0, *v)).collect();
        let order_b: Vec<(u64, u64)> = permuted.iter().map(|(k, v)| (k.0, *v)).collect();
        assert_eq!(order_a, order_b);
        assert_eq!(order_a.len(), 500);
        assert_eq!(forward, permuted);
        assert_ne!(forward, forward.remove(&HKey(0)));
    }

    #[test]
    fn added_since_matches_filtered_iter_for_shared_disjoint_and_colliding_maps() {
        #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
        struct FixedHashKey(u64);
        impl PKey for FixedHashKey {
            fn key_hash(&self) -> u64 {
                0xCAFE_BABE_1234_5678
            }
        }

        // 1. Shared descendant with additions, overwrites, and removals.
        let mut base: PMap<HKey, u64> = PMap::new();
        for i in 0..400u64 {
            base = base.insert(HKey(i), i);
        }
        let mut next = base.clone();
        for i in 0..40u64 {
            next = next.insert(HKey(i * 7), 999);
        }
        for i in 400..475u64 {
            next = next.insert(HKey(i), i * 3);
        }
        for i in [5u64, 19, 100, 399] {
            next = next.remove(&HKey(i));
        }
        let expected: Vec<_> = next
            .iter()
            .filter(|(k, _)| !base.contains_key(k))
            .map(|(k, v)| (k.0, *v))
            .collect();
        let actual: Vec<_> = next.added_since(&base).map(|(k, v)| (k.0, *v)).collect();
        assert_eq!(actual, expected);
        assert_eq!(actual.len(), 75);
        assert!(base.added_since(&base).next().is_none());
        let changed = |next: &PMap<HKey, u64>| {
            let changed = next.changed_since(&base, |known, value| known == value);
            let mut changed: Vec<_> = changed.map(|(k, v)| (k.0, *v)).collect();
            changed.sort_unstable();
            changed
        };
        let mut unlike: Vec<_> = next.iter().map(|(k, v)| (k.0, *v)).collect();
        unlike.retain(|(k, v)| base.get(&HKey(*k)) != Some(v));
        unlike.sort_unstable();
        assert!(unlike.len() > actual.len());
        assert_eq!(changed(&next), unlike);
        assert!(changed(&base).is_empty());

        // 2. Independently built maps with zero shared Arc nodes.
        let mut independent: PMap<HKey, u64> = PMap::new();
        for i in (0..400u64).rev() {
            independent = independent.insert(HKey(i), i);
        }
        for i in 400..475u64 {
            independent = independent.insert(HKey(i), i * 3);
        }
        for i in [5u64, 19, 100, 399] {
            independent = independent.remove(&HKey(i));
        }
        let indep_actual: Vec<_> = independent
            .added_since(&base)
            .map(|(k, v)| (k.0, *v))
            .collect();
        assert_eq!(indep_actual, expected);
        let more = independent.insert(HKey(1), 999);
        assert_eq!(changed(&more).len(), expected.len() + 1);

        // 3. Hash-colliding keys covering both inline and tree collision buckets.
        let mut col_base: PMap<FixedHashKey, u64> = PMap::new();
        for i in 0..24u64 {
            col_base = col_base.insert(FixedHashKey(i), i);
        }
        let mut col_next = col_base.clone();
        for i in 24..40u64 {
            col_next = col_next.insert(FixedHashKey(i), i * 2);
        }
        let col_expected: Vec<_> = col_next
            .iter()
            .filter(|(k, _)| !col_base.contains_key(k))
            .map(|(k, v)| (k.0, *v))
            .collect();
        let col_actual: Vec<_> = col_next
            .added_since(&col_base)
            .map(|(k, v)| (k.0, *v))
            .collect();
        assert_eq!(col_actual, col_expected);
        let col_changed = col_next.insert(FixedHashKey(3), 999);
        let col_changed = col_changed.changed_since(&col_base, |known, value| known == value);
        assert_eq!(col_changed.count(), 17);
        assert_eq!(col_actual.len(), 16);
    }

    #[test]
    fn merkle_root_merged_over_blob_matches_full_pmap_for_disjoint_overwrites_and_collisions() {
        use std::sync::OnceLock;

        #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
        struct MixKey {
            hash: u64,
            id: u64,
        }
        impl PKey for MixKey {
            fn key_hash(&self) -> u64 {
                self.hash
            }
        }

        struct XorDigest;
        impl DigestPolicy<MixKey, u64> for XorDigest {
            type Digest = u64;
            type LeafSlot = OnceLock<u64>;
            type BranchSlot = OnceLock<u64>;

            fn populated_leaf_slot(digest: u64) -> OnceLock<u64> {
                let s = OnceLock::new();
                let _ = s.set(digest);
                s
            }
            fn populated_branch_slot(digest: u64) -> OnceLock<u64> {
                let s = OnceLock::new();
                let _ = s.set(digest);
                s
            }
            fn get_or_init_leaf(slot: &OnceLock<u64>, compute: impl FnOnce() -> u64) -> u64 {
                *slot.get_or_init(compute)
            }
            fn get_or_init_branch(
                slot: &OnceLock<u64>,
                bitmap: u32,
                get_child: impl Fn(usize) -> u64,
                child_count: usize,
            ) -> u64 {
                *slot.get_or_init(|| {
                    let mut children = [0u64; 32];
                    for (i, slot) in children[..child_count].iter_mut().enumerate() {
                        *slot = get_child(i);
                    }
                    Self::branch_digest(bitmap, &children[..child_count])
                })
            }
            fn empty_digest() -> u64 {
                0x1111_2222_3333_4444
            }
            fn leaf_digest_entries<'a, I>(hash: u64, entries: I) -> u64
            where
                I: Iterator<Item = (&'a MixKey, &'a u64)>,
            {
                let mut acc = hash.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A;
                for (k, v) in entries {
                    acc = acc
                        .rotate_left(13)
                        .wrapping_add(k.id.wrapping_mul(0xBF58_476D_1CE4_E5B9))
                        ^ v.wrapping_mul(0x94D0_49BB_1331_11EB);
                }
                acc
            }
            fn branch_digest(bitmap: u32, children: &[u64]) -> u64 {
                let mut acc = u64::from(bitmap).wrapping_mul(0x517C_C1B7_2722_0A95);
                for &c in children {
                    acc = acc.rotate_left(7).wrapping_add(c ^ 0xD1B5_4A32_D192_ED03);
                }
                acc
            }
        }

        let encode = |map: &PMap<MixKey, u64, XorDigest>| {
            let mut blob = Vec::new();
            map.encode_merkle_tree(
                &mut blob,
                &mut |d, buf| buf.extend_from_slice(&d.to_le_bytes()),
                &mut |k, v, buf| {
                    buf.extend_from_slice(&k.hash.to_le_bytes());
                    buf.extend_from_slice(&k.id.to_le_bytes());
                    buf.extend_from_slice(&v.to_le_bytes());
                },
            );
            blob
        };
        let read_digest = |buf: &[u8], pos: &mut usize| -> Result<u64, String> {
            let s = buf.get(*pos..*pos + 8).ok_or("trunc digest")?;
            *pos += 8;
            Ok(u64::from_le_bytes(s.try_into().unwrap()))
        };
        let read_entry = |buf: &[u8], pos: &mut usize| -> Result<(MixKey, u64), String> {
            let s = buf.get(*pos..*pos + 24).ok_or("trunc entry")?;
            *pos += 24;
            let hash = u64::from_le_bytes(s[0..8].try_into().unwrap());
            let id = u64::from_le_bytes(s[8..16].try_into().unwrap());
            let v = u64::from_le_bytes(s[16..24].try_into().unwrap());
            Ok((MixKey { hash, id }, v))
        };

        // Build a base map with normal keys, close-prefix keys, and an AVL collision family.
        let mut base = PMap::<MixKey, u64, XorDigest>::new_with_digest();
        let mut rng = 0x1234_5678_9ABC_DEF0u64;
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut base_keys = Vec::new();
        for i in 0..400u64 {
            let hash = if i < 12 {
                0xDEAD_BEEF_CAFE_0001
            } else if i < 20 {
                // Share lower 55 bits so splits occur deep near MAX_SHIFT.
                0x0012_3456_789A_BCDE ^ (i << 58)
            } else {
                next_u64()
            };
            let k = MixKey { hash, id: i };
            base = base.insert(k.clone(), i * 11 + 3);
            base_keys.push(k);
        }
        let blob = encode(&base);

        // Full round-trip decode matches exactly.
        let decoded = PMap::<MixKey, u64, XorDigest>::decode_merkle_tree(
            &blob,
            &mut |b, p| read_digest(b, p),
            &mut |b, p| read_entry(b, p),
        )
        .expect("decode framed blob");
        assert_eq!(decoded.len(), base.len());
        assert_eq!(decoded.root_digest(), base.root_digest());
        assert_eq!(
            decoded.root_digest(),
            base.recompute_root_digest_from_scratch()
        );

        // Test 1: empty delta.
        let empty = PMap::<MixKey, u64, XorDigest>::new_with_digest();
        let (l, d) = PMap::<MixKey, u64, XorDigest>::merkle_root_merged_over_blob(
            &blob,
            &empty,
            &mut |b, p| read_digest(b, p),
            &mut |b, p| read_entry(b, p),
        )
        .expect("empty delta");
        assert_eq!((l, d), (base.len(), base.root_digest()));

        // Test 2: single fresh insert, single overwrite, single collision insert,
        // and multi-entry mixed deltas across 40 rounds.
        for round in 0..40u64 {
            let mut delta = PMap::<MixKey, u64, XorDigest>::new_with_digest();
            let mut expected = base.clone();
            let count = match round {
                0..=5 => 1,
                6..=15 => 3,
                _ => ((round % 17) + 1) as usize,
            };
            for j in 0..count {
                let k = if (round + j as u64).is_multiple_of(5) {
                    // Overwrite existing base key.
                    base_keys[(round as usize * 13 + j * 7) % base_keys.len()].clone()
                } else if (round + j as u64).is_multiple_of(7) {
                    // New key inside collision bucket (promotes/updates AVL bucket).
                    MixKey {
                        hash: 0xDEAD_BEEF_CAFE_0001,
                        id: 10_000 + round * 32 + j as u64,
                    }
                } else if (round + j as u64).is_multiple_of(11) {
                    // Deep split near MAX_SHIFT.
                    MixKey {
                        hash: 0x0012_3456_789A_BCDE ^ ((round + 100) << 56),
                        id: 20_000 + round * 32 + j as u64,
                    }
                } else {
                    MixKey {
                        hash: next_u64(),
                        id: 30_000 + round * 32 + j as u64,
                    }
                };
                let val = round * 1000 + j as u64 + 7;
                delta = delta.insert(k.clone(), val);
                expected = expected.insert(k, val);
            }
            let (merged_len, merged_root) =
                PMap::<MixKey, u64, XorDigest>::merkle_root_merged_over_blob(
                    &blob,
                    &delta,
                    &mut |b, p| read_digest(b, p),
                    &mut |b, p| read_entry(b, p),
                )
                .expect("merge over blob");
            assert_eq!(merged_len, expected.len(), "round {round} len");
            assert_eq!(
                merged_root,
                expected.recompute_root_digest_from_scratch(),
                "round {round} root"
            );
        }

        // Test 3: tampered body_len fails closed.
        let mut corrupt = blob.clone();
        corrupt[9..17].copy_from_slice(&999_999_999u64.to_le_bytes());
        assert!(
            PMap::<MixKey, u64, XorDigest>::merkle_root_merged_over_blob(
                &corrupt,
                &empty,
                &mut |b, p| read_digest(b, p),
                &mut |b, p| read_entry(b, p),
            )
            .is_err()
        );

        // Test 4: O(log_32 N) single-key lookup directly inside the framed blob
        // matches `PMap::get` for every base key (including AVL collisions & deep splits),
        // returns `Ok(None)` for absent keys, and fails closed on corruption.
        for k in &base_keys {
            let got = PMap::<MixKey, u64, XorDigest>::lookup_in_merkle_blob(
                &blob,
                k,
                &mut |b, p| read_digest(b, p),
                &mut |b, p| read_entry(b, p),
            )
            .expect("lookup existing key");
            assert_eq!(got, base.get(k).copied());
        }
        for absent in [
            MixKey {
                hash: 0xDEAD_BEEF_CAFE_0001,
                id: 999_999,
            },
            MixKey {
                hash: 0x1111_2222_3333_4444,
                id: 777_777,
            },
            MixKey {
                hash: 0x0012_3456_789A_BCDE ^ (77u64 << 56),
                id: 888_888,
            },
        ] {
            let got = PMap::<MixKey, u64, XorDigest>::lookup_in_merkle_blob(
                &blob,
                &absent,
                &mut |b, p| read_digest(b, p),
                &mut |b, p| read_entry(b, p),
            )
            .expect("lookup absent key");
            assert_eq!(got, None);
        }
        assert!(
            PMap::<MixKey, u64, XorDigest>::lookup_in_merkle_blob(
                &corrupt,
                &base_keys[0],
                &mut |b, p| read_digest(b, p),
                &mut |b, p| read_entry(b, p),
            )
            .is_err()
        );
    }
}
