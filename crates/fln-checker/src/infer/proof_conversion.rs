//! A typed, sufficient KR-305 conversion lane. The untyped converter cannot
//! identify proofs under binders because it has no local type context. This
//! worklist opens matching binders hygienically and uses checker-owned typing
//! to compare proofs of the same proposition, (KR-315) values of the same
//! unit-like structure type, and (KR-312) a lambda against a function that is
//! not one, by eta-expanding the latter through its Π-type, and a structure
//! constructor application against a term that is not one, field by field, and
//! (KR-317) a K recursor stuck on a major premise that is not a constructor
//! application, by reducing it as if the major were the nullary constructor.
//! Probes explicitly disable this lane, so nested conversion never recursively
//! reenters typed inference.
use super::*;
use crate::universe::{NormalNode, level_roots_equal, normalize};
use crate::wire::WireLevel;

/// The kind of task a pair of terms was taken on as, in the lane's worklist.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Taken {
    Pair,
    Binders,
    Eta(bool),
}

/// Classification of two same-head applications in [`Probe::same_head_arguments`].
#[derive(Debug, PartialEq, Eq)]
enum SameHeadMatch {
    /// Same `Regular(_)` delta definition (optionally beneath matching bare
    /// projections), matching pinned `type_checker.cpp:936` and `1131`: tried
    /// speculatively under `Work::Attempt` so argument failure falls back to
    /// lazy delta unfolding.
    Speculative(Vec<(ExprId, ExprId)>),
    /// Direct applications (no peeled projection) of an injective non-delta,
    /// non-`Prop`, non-unit-like head (`Inductive`, or `Constructor` with
    /// `num_fields > 0` of a statically non-`Prop` inductive): congruence is
    /// exact (iff), so arguments are queued directly without `Work::Attempt`
    /// or rollback/retry overhead.
    Exact(Vec<(ExprId, ExprId)>),
}

#[derive(Debug)]
pub(crate) enum ProofConversionOutcome {
    Complete { equal: bool, polls: u64 },
    Halted(Box<InferenceOutcome>),
}

#[derive(Default)]
struct SpineHead {
    delta_priority: Option<(u8, u32)>,
    is_projection: bool,
    /// True when the head is a concrete non-reducible value form (constructor,
    /// Nat/String literal, or Sort) that can never match a delta-reducible head
    /// on the opposite side without unfolding that side to WHNF first.
    is_concrete_terminal: bool,
    /// The projection's structure when only applications precede the head.
    /// The K preflight does not peel metadata, unlike lazy delta.
    unwrapped_projection: Option<ExprId>,
}

/// A comparand expression in `Probe::run`, shared via `Arc` for O(1) clones
/// across worklist/memo entries and tagged with `copied` so WHNF skips
/// redundant input materialization (`WhnfInput::Copied`) across lazy-delta steps.
#[derive(Clone)]
struct Term {
    expr: Arc<WireExpr>,
    copied: bool,
}

impl Term {
    fn new(expr: WireExpr) -> Self {
        Self {
            expr: Arc::new(expr),
            copied: false,
        }
    }

    fn with_copy_status(expr: WireExpr, copied: bool) -> Self {
        Self {
            expr: Arc::new(expr),
            copied,
        }
    }

    fn as_whnf_input(&self) -> crate::whnf::WhnfInput<'_> {
        if self.copied {
            // The WHNF copier has already compacted this arena under the exact
            // materialization budget of the enclosing probe's reducer.
            crate::whnf::WhnfInput::CopiedWithinBudget(&self.expr)
        } else {
            crate::whnf::WhnfInput::Borrowed(&self.expr)
        }
    }
}

impl std::ops::Deref for Term {
    type Target = WireExpr;

    fn deref(&self) -> &Self::Target {
        &self.expr
    }
}

struct Probe<'a> {
    budget: InferenceBudget,
    steps: u64,
    polls: u64,
    cancelled: &'a mut dyn FnMut() -> bool,
    stop: Option<InferenceStop>,
    root_left: &'a WireExpr,
    root_right: &'a WireExpr,
    root_context: &'a InferenceContext,
    reserved: Option<BTreeSet<WireName>>,
    unreserved_nested: Vec<(WireExpr, WireExpr)>,
    next: u64,
    constant_lookup: &'a mut crate::environment::ConstantLookupCache,
    /// Pairs whose congruence attempt failed. Like the pin's `failed_before`,
    /// it only stops the attempt being repeated; the pair itself takes the
    /// other rules.
    incongruent: PairSet,
    /// Pairs unconditionally proven convertible in this run (`m_eqv_manager` in
    /// `type_checker.cpp`), retained even when an enclosing congruence attempt
    /// fails on a sibling argument.
    proven: PairSet,
    /// Congruence- and transitivity-closed positive equivalence manager
    /// (`equiv_manager.cpp:56-126`) over hash-consed structural DAG nodes.
    equiv: &'a mut EquivManager,
    /// Pairs that exhausted all rules of this lane in this run (`m_failure` in
    /// `type_checker.cpp`), preventing exponential re-exploration.
    disproven: PairSet,
    /// The untyped converter's answers in this run (`PairAnswers`).
    answers: PairAnswers,
    /// Types and WHNF reductions persisted across `proof_conversion` calls of
    /// one inference run (valid because every local name in one run has one
    /// unique immutable type and optional `let` value).
    caches: &'a mut ProofConvCaches,
    /// Terms refused by `infer_without_proof_conversion` within this single
    /// probe call (never persisted across calls).
    local_infer_refused: InferredTypes,
    /// The local each binder and eta task opened (`OpenedLocals`).
    opened: OpenedLocals,
}
/// The local each binder and eta task of one run opened, by the task's key.
///
/// A failed congruence attempt gives back the tasks it took, so a later
/// decomposition opens the same binder pair again. On `MvPolynomial.degrees_def`
/// (bead `fln-kiq3`) 42% of 48,000 descents repeated one already made. Each
/// opened a fresh local, which made every pair below it new to `taken`,
/// `answers` and `incongruent`, so a repeat cost as much as the first descent
/// and the run never ended.
///
/// Opening the pair again at the local it was opened at before is opening it at
/// a fresh local, so nothing the lane concludes changes: that local does not
/// occur in the pair, since it was fresh for exactly this pair; it has the type
/// the pair's binder gives it, as before; and it is reused only when the context
/// does not already hold it. A local name thus still means one thing throughout
/// the run, as `taken` and `answers` require.
enum SmallBucket<T> {
    One(T),
    Many(Vec<T>),
}

impl<T> SmallBucket<T> {
    #[inline]
    fn as_slice(&self) -> &[T] {
        match self {
            Self::One(entry) => std::slice::from_ref(entry),
            Self::Many(entries) => entries.as_slice(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Many(entries) => entries.len(),
        }
    }

    fn push(&mut self, entry: T) {
        match self {
            Self::Many(entries) => entries.push(entry),
            Self::One(_) => {
                let placeholder = Self::Many(Vec::new());
                let Self::One(first) = std::mem::replace(self, placeholder) else {
                    unreachable!();
                };
                *self = Self::Many(vec![first, entry]);
            }
        }
    }
}

type OpenedEntry = (Taken, WireExpr, WireExpr, WireName);

#[derive(Default)]
struct OpenedLocals {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<OpenedEntry>>,
    accounted: crate::whnf::memo::FastHashSet<usize>,
    entries: usize,
    nodes: usize,
}
impl OpenedLocals {
    /// Unique retained `WireExprData` node budget and entry cap. Past either,
    /// new tasks open fresh locals, as before.
    const MAX_NODES: usize = 8 << 20;
    const MAX_ENTRIES: usize = 1 << 15;
    #[inline]
    fn get(
        &self,
        fingerprint: u64,
        kind: Taken,
        left: &WireExpr,
        right: &WireExpr,
    ) -> Option<&WireName> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|(k, l, r, _)| *k == kind && l.alpha_eq(left) && r.alpha_eq(right))
            .map(|(_, _, _, name)| name)
    }
    fn insert(
        &mut self,
        fingerprint: u64,
        kind: Taken,
        left: &WireExpr,
        right: &WireExpr,
        name: WireName,
    ) {
        if self.entries >= Self::MAX_ENTRIES {
            return;
        }
        let l_addr = left.data_addr();
        let r_addr = right.data_addr();
        let mut added_nodes = 0usize;
        if !self.accounted.contains(&l_addr) {
            added_nodes = added_nodes.saturating_add(left.nodes().len());
        }
        if r_addr != l_addr && !self.accounted.contains(&r_addr) {
            added_nodes = added_nodes.saturating_add(right.nodes().len());
        }
        if self.nodes.saturating_add(added_nodes) > Self::MAX_NODES {
            return;
        }
        match self.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One((kind, left.clone(), right.clone(), name)));
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                if slot
                    .get()
                    .as_slice()
                    .iter()
                    .any(|(k, l, r, _)| *k == kind && l.alpha_eq(left) && r.alpha_eq(right))
                {
                    return;
                }
                slot.get_mut()
                    .push((kind, left.clone(), right.clone(), name));
            }
        }
        if self.accounted.insert(l_addr) {
            self.nodes = self.nodes.saturating_add(left.nodes().len());
        }
        if self.accounted.insert(r_addr) {
            self.nodes = self.nodes.saturating_add(right.nodes().len());
        }
        self.entries += 1;
    }
}

/// Inferred types already obtained in one run (`m_infer_type` in the vendored
/// `type_checker.cpp`).
///
/// Every local name in one `Probe` run has a unique declaration (`root_context`
/// locals are fixed, and `OpenedLocals` binds each fresh name to one `domain`),
/// and every query runs under the same `self.budget` and `InferOnly` mode.
/// When every `Free` variable occurring in `term` is bound in `context`, the
/// inferred type is identical across contexts of this run. Stops and faults are
/// never recorded.
#[derive(Default)]
pub(super) struct ProofConvCaches {
    inferred: InferredTypes,
    whnf: WhnfTermCache,
    whnf_core: WhnfCoreTermCache,
    whnf_proj_core: WhnfCoreTermCache,
}

#[derive(Clone)]
struct InferredTypeEntry {
    term: WireExpr,
    answer: Option<WireExpr>,
    has_free: bool,
    steps_needed: u64,
}

#[derive(Default)]
struct InferredTypes {
    current: InferredTypeTable,
    previous: InferredTypeTable,
}
#[derive(Default)]
struct InferredTypeTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<InferredTypeEntry>>,
    nodes: usize,
}
impl InferredTypeTable {
    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&InferredTypeEntry> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|entry| entry.term.alpha_eq(term))
    }
}
impl InferredTypes {
    const MAX_GENERATION_NODES: usize = 1 << 20;
    const MAX_BUCKET: usize = 8;
    #[inline]
    fn fingerprint(term: &WireExpr) -> u64 {
        term.alpha_cached_hash()
    }
    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&InferredTypeEntry> {
        self.current
            .get(fingerprint, term)
            .or_else(|| self.previous.get(fingerprint, term))
    }
    fn insert(
        &mut self,
        fingerprint: u64,
        term: &WireExpr,
        answer: Option<WireExpr>,
        has_free: bool,
        steps_needed: u64,
    ) {
        let answer_nodes = answer.as_ref().map_or(0, |ty| ty.nodes().len());
        let nodes = term.nodes().len().saturating_add(answer_nodes);
        if nodes > Self::MAX_GENERATION_NODES {
            return;
        }
        if self.current.nodes.saturating_add(nodes) > Self::MAX_GENERATION_NODES {
            self.previous = std::mem::take(&mut self.current);
        }
        let entry = InferredTypeEntry {
            term: term.clone(),
            answer,
            has_free,
            steps_needed,
        };
        match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One(entry));
                self.current.nodes += nodes;
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET
                    && !bucket
                        .as_slice()
                        .iter()
                        .any(|stored| stored.term.alpha_eq(term))
                {
                    bucket.push(entry);
                    self.current.nodes += nodes;
                }
            }
        }
    }
}

#[derive(Clone)]
struct WhnfTermEntry {
    term: WireExpr,
    reduced: WireExpr,
    has_free: bool,
    steps: u64,
    reductions: u64,
}

#[derive(Default)]
struct WhnfTermCache {
    current: WhnfTermTable,
    previous: WhnfTermTable,
}

#[derive(Default)]
struct WhnfTermTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<WhnfTermEntry>>,
    nodes: usize,
}

impl WhnfTermTable {
    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&WhnfTermEntry> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|entry| entry.term == *term)
    }
}

impl WhnfTermCache {
    const MAX_GENERATION_NODES: usize = 1 << 20;
    const MAX_BUCKET: usize = 8;

    #[inline]
    fn fingerprint(term: &WireExpr) -> u64 {
        term.cached_hash()
    }

    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&WhnfTermEntry> {
        self.current
            .get(fingerprint, term)
            .or_else(|| self.previous.get(fingerprint, term))
    }

    fn insert(
        &mut self,
        fingerprint: u64,
        term: &WireExpr,
        reduced: WireExpr,
        has_free: bool,
        steps: u64,
        reductions: u64,
    ) {
        let nodes = term.nodes().len().saturating_add(reduced.nodes().len());
        if nodes > Self::MAX_GENERATION_NODES {
            return;
        }
        if self.current.nodes.saturating_add(nodes) > Self::MAX_GENERATION_NODES {
            self.previous = std::mem::take(&mut self.current);
        }
        let entry = WhnfTermEntry {
            term: term.clone(),
            reduced,
            has_free,
            steps,
            reductions,
        };
        match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One(entry));
                self.current.nodes += nodes;
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET
                    && !bucket.as_slice().iter().any(|stored| stored.term == *term)
                {
                    bucket.push(entry);
                    self.current.nodes += nodes;
                }
            }
        }
    }
}

#[derive(Clone)]
struct WhnfCoreTermEntry {
    term: WireExpr,
    /// `None` means `WhnfCoreOutcome::Unchanged`; `Some(r)` means `Complete(r)`.
    reduced: Option<WireExpr>,
    has_free: bool,
    steps: u64,
    reductions: u64,
}

#[derive(Default)]
struct WhnfCoreTermCache {
    current: WhnfCoreTermTable,
    previous: WhnfCoreTermTable,
}

#[derive(Default)]
struct WhnfCoreTermTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<WhnfCoreTermEntry>>,
    nodes: usize,
}

impl WhnfCoreTermTable {
    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&WhnfCoreTermEntry> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|entry| entry.term == *term)
    }
}

impl WhnfCoreTermCache {
    const MAX_GENERATION_NODES: usize = 1 << 20;
    const MAX_BUCKET: usize = 8;

    #[inline]
    fn fingerprint(term: &WireExpr) -> u64 {
        term.cached_hash()
    }

    #[inline]
    fn get(&self, fingerprint: u64, term: &WireExpr) -> Option<&WhnfCoreTermEntry> {
        self.current
            .get(fingerprint, term)
            .or_else(|| self.previous.get(fingerprint, term))
    }

    fn insert(
        &mut self,
        fingerprint: u64,
        term: &WireExpr,
        reduced: Option<WireExpr>,
        has_free: bool,
        steps: u64,
        reductions: u64,
    ) {
        let reduced_nodes = reduced.as_ref().map_or(0, |r| r.nodes().len());
        let nodes = term.nodes().len().saturating_add(reduced_nodes);
        if nodes > Self::MAX_GENERATION_NODES {
            return;
        }
        if self.current.nodes.saturating_add(nodes) > Self::MAX_GENERATION_NODES {
            self.previous = std::mem::take(&mut self.current);
        }
        let entry = WhnfCoreTermEntry {
            term: term.clone(),
            reduced,
            has_free,
            steps,
            reductions,
        };
        match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One(entry));
                self.current.nodes += nodes;
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET
                    && !bucket.as_slice().iter().any(|stored| stored.term == *term)
                {
                    bucket.push(entry);
                    self.current.nodes += nodes;
                }
            }
        }
    }
}

/// Returns `Some(has_free)` when every free variable in `term` is bound in
/// `context`, or `None` if any free variable is absent from `context`.
fn scan_free_locals_in_context(term: &WireExpr, context: &InferenceContext) -> Option<bool> {
    let mut has_free = false;
    for node in term.nodes() {
        if let ExprNode::Free { name } = node {
            context.local(name)?;
            has_free = true;
        }
    }
    Some(has_free)
}

fn all_free_locals_in_context(term: &WireExpr, context: &InferenceContext) -> bool {
    term.nodes().iter().all(|node| match node {
        ExprNode::Free { name } => context.local(name).is_some(),
        _ => true,
    })
}
/// A bounded two-generation symmetric set of term pairs (`m_eqv_manager` /
/// `m_failure` canonicalization in `type_checker.cpp:864-881`), looked up
/// without copying the terms.
#[derive(Default)]
pub(super) struct PairSet {
    current: PairSetTable,
    previous: PairSetTable,
}
#[derive(Default)]
struct PairSetTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<(Arc<WireExpr>, Arc<WireExpr>)>>,
    /// Distinct `WireExprData` `Arc` addresses already charged into `nodes`
    /// for this generation (kept alive by entries in `buckets` until rotation).
    accounted: crate::whnf::memo::FastHashSet<usize>,
    entries: usize,
    nodes: usize,
}
impl PairSetTable {
    #[inline]
    fn contains(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> bool {
        if self.buckets.is_empty() {
            return false;
        }
        self.buckets.get(&fingerprint).is_some_and(|pairs| {
            pairs.as_slice().iter().any(|(l, r)| {
                ((std::ptr::eq(l.as_ref(), left) || l.alpha_eq(left))
                    && (std::ptr::eq(r.as_ref(), right) || r.alpha_eq(right)))
                    || ((std::ptr::eq(l.as_ref(), right) || l.alpha_eq(right))
                        && (std::ptr::eq(r.as_ref(), left) || r.alpha_eq(left)))
            })
        })
    }
}
impl PairSet {
    const MAX_GENERATION_NODES: usize = 8 << 20;
    const MAX_GENERATION_ENTRIES: usize = 1 << 16;
    const MAX_BUCKET: usize = 8;
    pub(super) fn fingerprint(left: &WireExpr, right: &WireExpr) -> u64 {
        use std::hash::Hasher;
        let mut hasher = crate::whnf::memo::Fingerprinter::default();
        hasher.write_u64(left.alpha_cached_hash());
        hasher.write_u64(right.alpha_cached_hash());
        hasher.finish()
    }
    fn symmetric_fingerprint(left: &WireExpr, right: &WireExpr) -> u64 {
        use std::hash::Hasher;
        let a = left.alpha_cached_hash();
        let b = right.alpha_cached_hash();
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        let mut combined = crate::whnf::memo::Fingerprinter::default();
        combined.write_u64(lo);
        combined.write_u64(hi);
        combined.finish()
    }
    #[inline]
    fn contains(&self, left: &WireExpr, right: &WireExpr) -> bool {
        if self.current.buckets.is_empty() && self.previous.buckets.is_empty() {
            return false;
        }
        let fingerprint = Self::symmetric_fingerprint(left, right);
        self.current.contains(fingerprint, left, right)
            || self.previous.contains(fingerprint, left, right)
    }
    fn insert(&mut self, left: Arc<WireExpr>, right: Arc<WireExpr>) {
        let fingerprint = Self::symmetric_fingerprint(&left, &right);
        if self.current.contains(fingerprint, &left, &right)
            || self.previous.contains(fingerprint, &left, &right)
        {
            return;
        }
        let l_addr = left.data_addr();
        let r_addr = right.data_addr();
        let pair_unique_nodes = if l_addr == r_addr {
            left.nodes().len()
        } else {
            left.nodes().len().saturating_add(right.nodes().len())
        };
        if pair_unique_nodes > Self::MAX_GENERATION_NODES {
            return;
        }
        let mut added_nodes = 0usize;
        if !self.current.accounted.contains(&l_addr) {
            added_nodes = added_nodes.saturating_add(left.nodes().len());
        }
        if r_addr != l_addr && !self.current.accounted.contains(&r_addr) {
            added_nodes = added_nodes.saturating_add(right.nodes().len());
        }
        if self.current.entries >= Self::MAX_GENERATION_ENTRIES
            || self.current.nodes.saturating_add(added_nodes) > Self::MAX_GENERATION_NODES
        {
            self.previous = std::mem::take(&mut self.current);
        }
        let inserted = match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One((left, right)));
                true
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET {
                    bucket.push((left, right));
                    true
                } else {
                    false
                }
            }
        };
        if inserted {
            if self.current.accounted.insert(l_addr) {
                let len = self.current.buckets[&fingerprint]
                    .as_slice()
                    .last()
                    .map_or(0, |(l, _)| l.nodes().len());
                self.current.nodes = self.current.nodes.saturating_add(len);
            }
            if self.current.accounted.insert(r_addr) {
                let len = self.current.buckets[&fingerprint]
                    .as_slice()
                    .last()
                    .map_or(0, |(_, r)| r.nodes().len());
                self.current.nodes = self.current.nodes.saturating_add(len);
            }
            self.current.entries += 1;
        }
    }
}

/// Congruence- and transitivity-closed positive equivalence manager
/// (`equiv_manager.cpp:56-126`) over hash-consed structural DAG nodes.
///
/// Every local name in one `Probe` run has a unique immutable declaration
/// (`root_context` locals are fixed and `OpenedLocals` binds each fresh name to
/// one domain), so any pair `(a, b)` of closed-under-bvar terms unconditionally
/// proven convertible in this run remains convertible in every context of the
/// run and implies structural congruence `C[a] ≡ C[b]` for every enclosing
/// expression context `C` (including `Abbrev` applications, projections,
/// theorems, binders, and arenas with differing node layouts or `Metadata`
/// wrappers).
#[derive(Clone, PartialEq, Eq, Hash)]
enum EquivLevelKey {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Parameter(u32),
    Meta(u32),
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum EquivNodeKey {
    Bound(u32),
    Sort(u32),
    Constant0(u32),
    Constant1(u32, u32),
    Constant2(u32, u32, u32),
    ConstantMany(u32, Box<[u32]>),
    Free(u32),
    Meta(u32),
    Apply(u32, u32),
    Lambda(u32, u32),
    Forall(u32, u32),
    Let(u32, u32, u32, bool),
    NatLiteral(Box<[u64]>),
    StringLiteral(String),
    Projection(u32, u64, u32),
}

pub(super) struct EquivManager {
    max_nodes: usize,
    names: crate::whnf::memo::FastHashMap<WireName, u32>,
    levels: crate::whnf::memo::FastHashMap<EquivLevelKey, u32>,
    node_to_id: crate::whnf::memo::FastHashMap<EquivNodeKey, u32>,
    expr_cache: crate::whnf::memo::FastHashMap<usize, (Arc<WireExpr>, u32)>,
    expr_cache_nodes: usize,
    nodes: Vec<EquivNodeKey>,
    bvar_range: Vec<u64>,
    parent: Vec<u32>,
    rank: Vec<u8>,
    merges: u64,
    scratch_mapped: Vec<Option<u32>>,
    scratch_visiting: Vec<bool>,
    scratch_stack: Vec<(usize, bool)>,
    scratch_level_mapped: Vec<Option<u32>>,
    scratch_level_visiting: Vec<bool>,
    scratch_level_stack: Vec<(usize, bool)>,
}

impl EquivManager {
    /// Hard cap on unique interned DAG nodes per `Probe` run so memory stays
    /// strictly bounded even under elevated memo budgets.
    const HARD_MAX_NODES: usize = 1 << 22;
    /// Maximum retained `WireExpr` arena nodes in `expr_cache` before clearing
    /// the pointer fast-path (the union-find DAG itself stays intact).
    const MAX_EXPR_CACHE_NODES: usize = 1 << 20;

    pub(super) fn new(max_nodes: usize) -> Self {
        Self {
            max_nodes: max_nodes.min(Self::HARD_MAX_NODES),
            names: crate::whnf::memo::FastHashMap::default(),
            levels: crate::whnf::memo::FastHashMap::default(),
            node_to_id: crate::whnf::memo::FastHashMap::default(),
            expr_cache: crate::whnf::memo::FastHashMap::default(),
            expr_cache_nodes: 0,
            nodes: Vec::new(),
            bvar_range: Vec::new(),
            parent: Vec::new(),
            rank: Vec::new(),
            merges: 0,
            scratch_mapped: Vec::new(),
            scratch_visiting: Vec::new(),
            scratch_stack: Vec::new(),
            scratch_level_mapped: Vec::new(),
            scratch_level_visiting: Vec::new(),
            scratch_level_stack: Vec::new(),
        }
    }

    fn has_merges(&self) -> bool {
        self.merges > 0
    }

    fn intern_name(&mut self, name: &WireName) -> Option<u32> {
        if let Some(&id) = self.names.get(name) {
            return Some(id);
        }
        if self.names.len() >= self.max_nodes {
            return None;
        }
        let id = u32::try_from(self.names.len()).ok()?;
        self.names.insert(name.clone(), id);
        Some(id)
    }

    fn intern_level_table(
        &mut self,
        levels: &[LevelNode],
        poll: &mut impl FnMut() -> bool,
    ) -> Option<Vec<Option<u32>>> {
        let len = levels.len();
        let mut mapped = std::mem::take(&mut self.scratch_level_mapped);
        mapped.clear();
        if len == 0 {
            return Some(mapped);
        }
        mapped.resize(len, None);
        let mut visiting = std::mem::take(&mut self.scratch_level_visiting);
        visiting.clear();
        visiting.resize(len, false);
        let mut stack = std::mem::take(&mut self.scratch_level_stack);
        stack.clear();
        let mut visited: usize = 0;
        let mut ok = true;
        'outer: for start in 0..len {
            if mapped[start].is_some() {
                continue;
            }
            stack.push((start, false));
            while let Some((idx, expanded)) = stack.pop() {
                if idx >= len {
                    ok = false;
                    break 'outer;
                }
                if mapped[idx].is_some() {
                    continue;
                }
                if !expanded {
                    if visited & 63 == 0 && poll() {
                        ok = false;
                        break 'outer;
                    }
                    visited = visited.wrapping_add(1);
                    if visiting[idx] {
                        ok = false;
                        break 'outer;
                    }
                    visiting[idx] = true;
                    stack.push((idx, true));
                    match &levels[idx] {
                        LevelNode::Succ(a) => {
                            let ai = a.index();
                            if ai >= len {
                                ok = false;
                                break 'outer;
                            }
                            if mapped[ai].is_none() {
                                stack.push((ai, false));
                            }
                        }
                        LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                            let (ai, bi) = (a.index(), b.index());
                            if ai >= len || bi >= len {
                                ok = false;
                                break 'outer;
                            }
                            if mapped[bi].is_none() {
                                stack.push((bi, false));
                            }
                            if mapped[ai].is_none() {
                                stack.push((ai, false));
                            }
                        }
                        LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => {}
                    }
                } else {
                    visiting[idx] = false;
                    let key = match &levels[idx] {
                        LevelNode::Zero => EquivLevelKey::Zero,
                        LevelNode::Succ(a) => match mapped.get(a.index()).copied().flatten() {
                            Some(x) => EquivLevelKey::Succ(x),
                            None => {
                                ok = false;
                                break 'outer;
                            }
                        },
                        LevelNode::Max(a, b) => match (
                            mapped.get(a.index()).copied().flatten(),
                            mapped.get(b.index()).copied().flatten(),
                        ) {
                            (Some(x), Some(y)) => EquivLevelKey::Max(x, y),
                            _ => {
                                ok = false;
                                break 'outer;
                            }
                        },
                        LevelNode::IMax(a, b) => match (
                            mapped.get(a.index()).copied().flatten(),
                            mapped.get(b.index()).copied().flatten(),
                        ) {
                            (Some(x), Some(y)) => EquivLevelKey::IMax(x, y),
                            _ => {
                                ok = false;
                                break 'outer;
                            }
                        },
                        LevelNode::Parameter(n) => match self.intern_name(n) {
                            Some(x) => EquivLevelKey::Parameter(x),
                            None => {
                                ok = false;
                                break 'outer;
                            }
                        },
                        LevelNode::Meta(n) => match self.intern_name(n) {
                            Some(x) => EquivLevelKey::Meta(x),
                            None => {
                                ok = false;
                                break 'outer;
                            }
                        },
                    };
                    let id = if let Some(&existing) = self.levels.get(&key) {
                        existing
                    } else {
                        if self.levels.len() >= self.max_nodes {
                            ok = false;
                            break 'outer;
                        }
                        let Some(next) = u32::try_from(self.levels.len()).ok() else {
                            ok = false;
                            break 'outer;
                        };
                        self.levels.insert(key, next);
                        next
                    };
                    mapped[idx] = Some(id);
                }
            }
        }
        self.scratch_level_visiting = visiting;
        self.scratch_level_stack = stack;
        if ok {
            Some(mapped)
        } else {
            self.scratch_level_mapped = mapped;
            None
        }
    }

    fn intern_node(&mut self, key: EquivNodeKey, bvar_range: u64) -> Option<u32> {
        if let Some(&id) = self.node_to_id.get(&key) {
            return Some(id);
        }
        if self.nodes.len() >= self.max_nodes {
            return None;
        }
        let id = u32::try_from(self.nodes.len()).ok()?;
        self.node_to_id.insert(key.clone(), id);
        self.nodes.push(key);
        self.bvar_range.push(bvar_range);
        self.parent.push(id);
        self.rank.push(0);
        Some(id)
    }

    fn intern_arc(&mut self, expr: &Arc<WireExpr>, poll: &mut impl FnMut() -> bool) -> Option<u32> {
        let key = Arc::as_ptr(expr) as usize;
        if let Some((cached, id)) = self.expr_cache.get(&key)
            && Arc::ptr_eq(cached, expr)
        {
            return Some(*id);
        }
        let id = self.intern_expr(expr, poll)?;
        let cache_cap = self.max_nodes.min(Self::MAX_EXPR_CACHE_NODES);
        let cost = expr.nodes().len();
        if cost <= cache_cap {
            if self.expr_cache_nodes.saturating_add(cost) > cache_cap {
                self.expr_cache.clear();
                self.expr_cache_nodes = 0;
            }
            self.expr_cache.insert(key, (Arc::clone(expr), id));
            self.expr_cache_nodes = self.expr_cache_nodes.saturating_add(cost);
        }
        Some(id)
    }

    fn intern_expr(&mut self, expr: &WireExpr, poll: &mut impl FnMut() -> bool) -> Option<u32> {
        let node_slice = expr.nodes();
        let len = node_slice.len();
        let root_idx = expr.root().index();
        if root_idx >= len || self.max_nodes == 0 {
            return None;
        }
        let level_ids = self.intern_level_table(expr.levels(), poll)?;
        let mut mapped = std::mem::take(&mut self.scratch_mapped);
        mapped.clear();
        mapped.resize(len, None);
        let mut visiting = std::mem::take(&mut self.scratch_visiting);
        visiting.clear();
        visiting.resize(len, false);
        let mut stack = std::mem::take(&mut self.scratch_stack);
        stack.clear();
        stack.push((root_idx, false));
        let mut visited: usize = 0;
        let mut failed = false;
        while let Some((idx, expanded)) = stack.pop() {
            if idx >= len {
                failed = true;
                break;
            }
            if mapped[idx].is_some() {
                continue;
            }
            if !expanded {
                if visited & 63 == 0 && poll() {
                    failed = true;
                    break;
                }
                visited = visited.wrapping_add(1);
                if visiting[idx] {
                    failed = true;
                    break;
                }
                visiting[idx] = true;
                stack.push((idx, true));
                match &node_slice[idx] {
                    ExprNode::Apply { function, argument } => {
                        let (fi, ai) = (function.index(), argument.index());
                        if fi >= len || ai >= len {
                            failed = true;
                            break;
                        }
                        if mapped[ai].is_none() {
                            stack.push((ai, false));
                        }
                        if mapped[fi].is_none() {
                            stack.push((fi, false));
                        }
                    }
                    ExprNode::Lambda {
                        binder_type, body, ..
                    }
                    | ExprNode::Forall {
                        binder_type, body, ..
                    } => {
                        let (di, bi) = (binder_type.index(), body.index());
                        if di >= len || bi >= len {
                            failed = true;
                            break;
                        }
                        if mapped[bi].is_none() {
                            stack.push((bi, false));
                        }
                        if mapped[di].is_none() {
                            stack.push((di, false));
                        }
                    }
                    ExprNode::Let {
                        type_, value, body, ..
                    } => {
                        let (ti, vi, bi) = (type_.index(), value.index(), body.index());
                        if ti >= len || vi >= len || bi >= len {
                            failed = true;
                            break;
                        }
                        if mapped[bi].is_none() {
                            stack.push((bi, false));
                        }
                        if mapped[vi].is_none() {
                            stack.push((vi, false));
                        }
                        if mapped[ti].is_none() {
                            stack.push((ti, false));
                        }
                    }
                    ExprNode::Metadata { expression, .. }
                    | ExprNode::Projection { expression, .. } => {
                        let ei = expression.index();
                        if ei >= len {
                            failed = true;
                            break;
                        }
                        if mapped[ei].is_none() {
                            stack.push((ei, false));
                        }
                    }
                    ExprNode::Bound { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Constant { .. }
                    | ExprNode::Free { .. }
                    | ExprNode::Meta { .. }
                    | ExprNode::NatLiteral { .. }
                    | ExprNode::StringLiteral(_) => {}
                }
            } else {
                visiting[idx] = false;
                let maybe_id = match &node_slice[idx] {
                    ExprNode::Metadata { expression, .. } => {
                        mapped.get(expression.index()).copied().flatten()
                    }
                    ExprNode::Bound { index } => self.intern_node(
                        EquivNodeKey::Bound(*index),
                        u64::from(*index).saturating_add(1),
                    ),
                    ExprNode::Sort { level } => level_ids
                        .get(level.index())
                        .copied()
                        .flatten()
                        .and_then(|l| self.intern_node(EquivNodeKey::Sort(l), 0)),
                    ExprNode::Constant { name, levels } => {
                        self.intern_name(name)
                            .and_then(|nid| match levels.as_slice() {
                                [] => self.intern_node(EquivNodeKey::Constant0(nid), 0),
                                [l0] => {
                                    level_ids.get(l0.index()).copied().flatten().and_then(|a| {
                                        self.intern_node(EquivNodeKey::Constant1(nid, a), 0)
                                    })
                                }
                                [l0, l1] => level_ids
                                    .get(l0.index())
                                    .copied()
                                    .flatten()
                                    .zip(level_ids.get(l1.index()).copied().flatten())
                                    .and_then(|(a, b)| {
                                        self.intern_node(EquivNodeKey::Constant2(nid, a, b), 0)
                                    }),
                                many => {
                                    let mut ls = Vec::with_capacity(many.len());
                                    for l in many {
                                        ls.push(level_ids.get(l.index()).copied().flatten()?);
                                    }
                                    self.intern_node(
                                        EquivNodeKey::ConstantMany(nid, ls.into_boxed_slice()),
                                        0,
                                    )
                                }
                            })
                    }
                    ExprNode::Free { name } => self
                        .intern_name(name)
                        .and_then(|nid| self.intern_node(EquivNodeKey::Free(nid), 0)),
                    ExprNode::Meta { name } => self
                        .intern_name(name)
                        .and_then(|nid| self.intern_node(EquivNodeKey::Meta(nid), 0)),
                    ExprNode::Apply { function, argument } => mapped
                        .get(function.index())
                        .copied()
                        .flatten()
                        .zip(mapped.get(argument.index()).copied().flatten())
                        .and_then(|(f, a)| {
                            let br = self.bvar_range[f as usize].max(self.bvar_range[a as usize]);
                            self.intern_node(EquivNodeKey::Apply(f, a), br)
                        }),
                    ExprNode::Lambda {
                        binder_type, body, ..
                    } => mapped
                        .get(binder_type.index())
                        .copied()
                        .flatten()
                        .zip(mapped.get(body.index()).copied().flatten())
                        .and_then(|(d, b)| {
                            let br = self.bvar_range[d as usize]
                                .max(self.bvar_range[b as usize].saturating_sub(1));
                            self.intern_node(EquivNodeKey::Lambda(d, b), br)
                        }),
                    ExprNode::Forall {
                        binder_type, body, ..
                    } => mapped
                        .get(binder_type.index())
                        .copied()
                        .flatten()
                        .zip(mapped.get(body.index()).copied().flatten())
                        .and_then(|(d, b)| {
                            let br = self.bvar_range[d as usize]
                                .max(self.bvar_range[b as usize].saturating_sub(1));
                            self.intern_node(EquivNodeKey::Forall(d, b), br)
                        }),
                    ExprNode::Let {
                        type_,
                        value,
                        body,
                        non_dependent,
                        ..
                    } => mapped.get(type_.index()).copied().flatten().and_then(|t| {
                        let v = mapped.get(value.index()).copied().flatten()?;
                        let b = mapped.get(body.index()).copied().flatten()?;
                        let br = self.bvar_range[t as usize]
                            .max(self.bvar_range[v as usize])
                            .max(self.bvar_range[b as usize].saturating_sub(1));
                        self.intern_node(EquivNodeKey::Let(t, v, b, *non_dependent), br)
                    }),
                    ExprNode::NatLiteral { limbs_le } => {
                        self.intern_node(EquivNodeKey::NatLiteral(limbs_le.as_slice().into()), 0)
                    }
                    ExprNode::StringLiteral(s) => {
                        self.intern_node(EquivNodeKey::StringLiteral(s.clone()), 0)
                    }
                    ExprNode::Projection {
                        structure_name,
                        index,
                        expression,
                    } => self.intern_name(structure_name).and_then(|sid| {
                        let e = mapped.get(expression.index()).copied().flatten()?;
                        let br = self.bvar_range[e as usize];
                        self.intern_node(EquivNodeKey::Projection(sid, *index, e), br)
                    }),
                };
                let Some(id) = maybe_id else {
                    failed = true;
                    break;
                };
                mapped[idx] = Some(id);
            }
        }
        let result = if failed { None } else { mapped[root_idx] };
        self.scratch_level_mapped = level_ids;
        self.scratch_mapped = mapped;
        self.scratch_visiting = visiting;
        self.scratch_stack = stack;
        result
    }

    fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let p = self.parent[x as usize];
            let gp = self.parent[p as usize];
            self.parent[x as usize] = gp;
            x = gp;
        }
        x
    }

    fn merge(&mut self, a: u32, b: u32) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        if self.rank[ra as usize] < self.rank[rb as usize] {
            self.parent[ra as usize] = rb;
        } else if self.rank[ra as usize] > self.rank[rb as usize] {
            self.parent[rb as usize] = ra;
        } else {
            self.parent[rb as usize] = ra;
            self.rank[ra as usize] = self.rank[ra as usize].saturating_add(1);
        }
        self.merges = self.merges.saturating_add(1);
    }

    fn add_equiv_arc(
        &mut self,
        left: &Arc<WireExpr>,
        right: &Arc<WireExpr>,
        poll: &mut impl FnMut() -> bool,
    ) {
        let Some(a) = self.intern_arc(left, poll) else {
            return;
        };
        let Some(b) = self.intern_arc(right, poll) else {
            return;
        };
        if self.bvar_range[a as usize] == 0 && self.bvar_range[b as usize] == 0 {
            self.merge(a, b);
        }
    }

    pub(super) fn add_equiv(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        poll: &mut impl FnMut() -> bool,
    ) {
        if left.alpha_eq(right) {
            return;
        }
        let (Some(a), Some(b)) = (self.intern_expr(left, poll), self.intern_expr(right, poll))
        else {
            return;
        };
        if self.bvar_range[a as usize] == 0 && self.bvar_range[b as usize] == 0 {
            self.merge(a, b);
        }
    }

    fn is_equiv_ids(
        &mut self,
        root_a: u32,
        root_b: u32,
        tick: &mut impl FnMut() -> Result<()>,
    ) -> Result<bool> {
        if self.find(root_a) == self.find(root_b) {
            return Ok(true);
        }
        if !self.has_merges() {
            return Ok(false);
        }
        enum Op {
            Enter(u32, u32),
            Combine(u32, u32),
        }
        let mut stack = vec![Op::Enter(root_a, root_b)];
        let mut verified: crate::whnf::memo::FastHashMap<(u32, u32), ()> =
            crate::whnf::memo::FastHashMap::default();
        while let Some(op) = stack.pop() {
            match op {
                Op::Enter(a, b) => {
                    tick()?;
                    let ra = self.find(a);
                    let rb = self.find(b);
                    if ra == rb {
                        continue;
                    }
                    let pair = if ra <= rb { (ra, rb) } else { (rb, ra) };
                    if verified.contains_key(&pair) {
                        continue;
                    }
                    match (&self.nodes[a as usize], &self.nodes[b as usize]) {
                        (&EquivNodeKey::Apply(fa, xa), &EquivNodeKey::Apply(fb, xb)) => {
                            stack.push(Op::Combine(a, b));
                            stack.push(Op::Enter(fa, fb));
                            stack.push(Op::Enter(xa, xb));
                        }
                        (&EquivNodeKey::Lambda(da, ba), &EquivNodeKey::Lambda(db, bb))
                        | (&EquivNodeKey::Forall(da, ba), &EquivNodeKey::Forall(db, bb)) => {
                            stack.push(Op::Combine(a, b));
                            stack.push(Op::Enter(ba, bb));
                            stack.push(Op::Enter(da, db));
                        }
                        (
                            &EquivNodeKey::Let(ta, va, ba, na),
                            &EquivNodeKey::Let(tb, vb, bb, nb),
                        ) if na == nb => {
                            stack.push(Op::Combine(a, b));
                            stack.push(Op::Enter(ba, bb));
                            stack.push(Op::Enter(va, vb));
                            stack.push(Op::Enter(ta, tb));
                        }
                        (
                            &EquivNodeKey::Projection(sa, ia, ea),
                            &EquivNodeKey::Projection(sb, ib, eb),
                        ) if sa == sb && ia == ib => {
                            stack.push(Op::Combine(a, b));
                            stack.push(Op::Enter(ea, eb));
                        }
                        _ => {
                            return Ok(false);
                        }
                    }
                }
                Op::Combine(a, b) => {
                    let ra = self.find(a);
                    let rb = self.find(b);
                    let pair = if ra <= rb { (ra, rb) } else { (rb, ra) };
                    verified.insert(pair, ());
                    if self.bvar_range[a as usize] == 0 && self.bvar_range[b as usize] == 0 {
                        self.merge(a, b);
                    }
                }
            }
        }
        Ok(true)
    }
}

/// Cross-call positive conversion memo for one `InferenceEngine` run.
///
/// Records only proven `ConversionMode::Ordinary` equalities together with the
/// inference step count they required. Every local name in an `InferenceEngine`
/// run is either an immutable caller local or a monotonically fresh
/// `_fln_checker_local.<N>` that is never rebound to another value, so a pair
/// proven convertible once remains convertible throughout that run. Refusals,
/// deferrals, stops, and faults are never cached, and a hit is taken only when
/// the remaining inference step budget covers `steps_needed`.
#[derive(Default)]
pub(super) struct DomainEqualityCache {
    /// Positive equalities proved by the typed `proof_conversion` lane
    /// (`steps_needed > 0`), isolated from cheap `def_eq` entries so thousands
    /// of trivial untyped conversions never evict multi-second proof conversions.
    typed: DomainEqualityTier,
    /// Positive equalities proved directly by `def_eq` (`steps_needed == 0`).
    fast: DomainEqualityTier,
}
#[derive(Default)]
struct DomainEqualityTier {
    current: DomainEqualityTable,
    previous: DomainEqualityTable,
}
#[derive(Default)]
struct DomainEqualityTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<(WireExpr, WireExpr, u64)>>,
    /// Distinct `WireExprData` `Arc` addresses already charged into `nodes`
    /// for this generation (kept alive by entries in `buckets` until rotation).
    accounted: crate::whnf::memo::FastHashSet<usize>,
    entries: usize,
    nodes: usize,
}
impl DomainEqualityTable {
    #[inline]
    fn get(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> Option<u64> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|(l, r, _)| l.alpha_eq(left) && r.alpha_eq(right))
            .map(|(_, _, steps)| *steps)
    }
}
impl DomainEqualityTier {
    const MAX_BUCKET: usize = 8;
    const MAX_ENTRIES: usize = 1 << 17;
    #[inline]
    fn get(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> Option<u64> {
        self.current
            .get(fingerprint, left, right)
            .or_else(|| self.previous.get(fingerprint, left, right))
    }
    fn incremental_nodes(table: &DomainEqualityTable, left: &WireExpr, right: &WireExpr) -> usize {
        let la = left.data_addr();
        let ra = right.data_addr();
        let ln = if table.accounted.contains(&la) {
            1
        } else {
            left.nodes().len().max(1)
        };
        let rn = if ra == la || table.accounted.contains(&ra) {
            1
        } else {
            right.nodes().len().max(1)
        };
        ln.saturating_add(rn)
    }
    fn insert(
        &mut self,
        fingerprint: u64,
        left: &WireExpr,
        right: &WireExpr,
        steps_needed: u64,
        max_generation_nodes: usize,
    ) {
        if self.get(fingerprint, left, right).is_some() {
            return;
        }
        let nodes = Self::incremental_nodes(&self.current, left, right);
        if self.current.entries >= Self::MAX_ENTRIES
            || self.current.nodes.saturating_add(nodes) > max_generation_nodes
        {
            self.previous = std::mem::take(&mut self.current);
        }
        let nodes = Self::incremental_nodes(&self.current, left, right);
        if nodes > max_generation_nodes {
            return;
        }
        let inserted = match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One((
                    left.clone(),
                    right.clone(),
                    steps_needed,
                )));
                true
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET {
                    bucket.push((left.clone(), right.clone(), steps_needed));
                    true
                } else {
                    false
                }
            }
        };
        if inserted {
            self.current.entries += 1;
            self.current.nodes = self.current.nodes.saturating_add(nodes);
            self.current.accounted.insert(left.data_addr());
            self.current.accounted.insert(right.data_addr());
        }
    }
}
impl DomainEqualityCache {
    const MAX_FAST_GENERATION_NODES: usize = 4 << 20;
    const MAX_TYPED_GENERATION_NODES: usize = 4 << 20;
    #[inline]
    pub(super) fn get(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> Option<u64> {
        self.typed
            .get(fingerprint, left, right)
            .or_else(|| self.fast.get(fingerprint, left, right))
    }
    pub(super) fn insert(
        &mut self,
        fingerprint: u64,
        left: &WireExpr,
        right: &WireExpr,
        steps_needed: u64,
    ) {
        if self.get(fingerprint, left, right).is_some() {
            return;
        }
        if steps_needed > 0 {
            self.typed.insert(
                fingerprint,
                left,
                right,
                steps_needed,
                Self::MAX_TYPED_GENERATION_NODES,
            );
        } else {
            self.fast
                .insert(fingerprint, left, right, 0, Self::MAX_FAST_GENERATION_NODES);
        }
    }
}
/// The untyped converter's answers already obtained in one run, by pair.
///
/// The same pairs are asked again and again: a failed congruence attempt gives
/// back the obligations it took, and the decompositions that follow re-ask
/// them. On `TensorProduct.rightComm_def` (bead
/// `fln-checker-associator-time-y8wc`), 91,603 of 107,837 untyped queries
/// repeated a pair already asked in the same run, and those queries were nearly
/// all of the declaration's time. The pin answers a repeat from its conversion
/// caches (`m_eqv_manager`, `m_failure` in the vendored `type_checker.cpp`).
///
/// An answer is reused only within the run that obtained it, for the reason
/// `taken` is: local names are fresh and bound once, so a pair of terms means
/// the same thing in every context of one run, and every query runs under the
/// same fresh conversion budget, so asking again would return the same answer.
/// A stop or a fault is never recorded: it ends the run.
///
/// Memory is bounded by generations. A pair is asked again soon after it was
/// given back, so the record keeps the recent pairs: when the current table
/// holds `MAX_GENERATION_NODES` nodes it becomes the previous one, the previous
/// one is dropped, and both are consulted. A dropped pair is simply asked again.
#[derive(Default)]
struct PairAnswers {
    current: PairTable,
    previous: PairTable,
}
#[derive(Default)]
struct PairTable {
    buckets: crate::whnf::memo::PrehashedMap<SmallBucket<(WireExpr, WireExpr, Option<bool>)>>,
    nodes: usize,
}
impl PairTable {
    #[inline]
    fn get(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> Option<Option<bool>> {
        if self.buckets.is_empty() {
            return None;
        }
        self.buckets
            .get(&fingerprint)?
            .as_slice()
            .iter()
            .find(|(l, r, _)| l.alpha_eq(left) && r.alpha_eq(right))
            .map(|(_, _, answer)| *answer)
    }
}
impl PairAnswers {
    /// About a hundred megabytes of terms per generation.
    const MAX_GENERATION_NODES: usize = 1 << 21;
    /// A full bucket takes no more pairs, so no collision makes a lookup
    /// compare more than this many.
    const MAX_BUCKET: usize = 8;
    #[inline]
    fn get(&self, fingerprint: u64, left: &WireExpr, right: &WireExpr) -> Option<Option<bool>> {
        self.current
            .get(fingerprint, left, right)
            .or_else(|| self.previous.get(fingerprint, left, right))
    }
    fn insert(
        &mut self,
        fingerprint: u64,
        left: &WireExpr,
        right: &WireExpr,
        answer: Option<bool>,
    ) {
        let nodes = left.nodes().len().saturating_add(right.nodes().len());
        if nodes > Self::MAX_GENERATION_NODES {
            return;
        }
        if self.current.nodes.saturating_add(nodes) > Self::MAX_GENERATION_NODES {
            self.previous = std::mem::take(&mut self.current);
        }
        match self.current.buckets.entry(fingerprint) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(SmallBucket::One((left.clone(), right.clone(), answer)));
                self.current.nodes += nodes;
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                if bucket.len() < Self::MAX_BUCKET {
                    bucket.push((left.clone(), right.clone(), answer));
                    self.current.nodes += nodes;
                }
            }
        }
    }
}
/// Keep the short speculative major-premise search. A projection search can
/// also follow the full path found by its metered, read-only preflight.
const SPECULATIVE_K_DEPTH: usize = 8;

/// Which steps `nested_k_reduction` may take down from a term.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// Recursor majors only: the eager rule, tried on every pair that gets there.
    Majors,
    /// Recursor majors and projected structures: tried whenever the spine head
    /// is a projection whose in-place chain reaches a K-like recursor
    /// (`projection_k_depth`), including when both sides share the same
    /// projection head. Skipping shared projection heads would strip the
    /// projection irrevocably and force equality on unrelated fields of the
    /// projected structure (`TopCat.Presheaf.generateEquivalenceOpensLe._proof_2`:
    /// `f.hom.right ≟ (eqToHom h).hom.right`). Keeping the zero-WHNF
    /// `projection_k_depth` guard avoids the projection-WHNF cost on BVDecide
    /// and DHashMap.
    MajorsAndProjections,
}

/// Whether a comparand's type is known to inhabit `Prop`, known not to, or
/// could not be inferred without further reduction.
enum ProofStatus {
    Proof(WireExpr),
    NotProof,
    Unknown,
}

/// How `nested_k_reduction` reached the next term down from the current one.
enum Descent {
    /// The recursor's major premise, at this spine position.
    Major(usize),
    /// The structure of the projection at the head of the spine.
    Projection,
}
type Result<T> = std::result::Result<T, Box<InferenceOutcome>>;
impl Probe<'_> {
    fn progress(&self) -> InferenceProgress {
        InferenceProgress {
            steps: self.steps,
            ..InferenceProgress::default()
        }
    }
    fn poll(&mut self) -> bool {
        if self.stop.is_some() {
            return true;
        }
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            self.stop = Some(InferenceStop::Cancelled {
                phase: InferencePhase::DomainComparison,
                at: 0,
                polls: self.polls,
                progress: self.progress(),
            });
        }
        self.stop.is_some()
    }
    fn tick(&mut self) -> Result<()> {
        if self.poll() {
            return self.check_stop();
        }
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.budget.max_steps {
            self.stop = Some(InferenceStop::Resource {
                limit: InferenceLimit::Steps,
                allowed: self.budget.max_steps,
                observed: self.steps,
                phase: InferencePhase::DomainComparison,
                at: 0,
                progress: self.progress(),
            });
        }
        self.check_stop()
    }
    fn check_stop(&mut self) -> Result<()> {
        if let Some(stop) = self.stop.take() {
            Err(Box::new(InferenceOutcome::Inconclusive(stop)))
        } else {
            Ok(())
        }
    }
    fn equiv_add(&mut self, left: &Arc<WireExpr>, right: &Arc<WireExpr>) -> Result<()> {
        let steps = self.steps;
        let polls = &mut self.polls;
        let cancelled = &mut self.cancelled;
        let stop = &mut self.stop;
        let mut poll = || -> bool {
            if stop.is_some() {
                return true;
            }
            *polls = polls.saturating_add(1);
            if (*cancelled)() {
                *stop = Some(InferenceStop::Cancelled {
                    phase: InferencePhase::DomainComparison,
                    at: 0,
                    polls: *polls,
                    progress: InferenceProgress {
                        steps,
                        ..InferenceProgress::default()
                    },
                });
            }
            stop.is_some()
        };
        self.equiv.add_equiv_arc(left, right, &mut poll);
        self.check_stop()
    }
    fn equiv_is_equiv(&mut self, left: &Arc<WireExpr>, right: &Arc<WireExpr>) -> Result<bool> {
        if !self.equiv.has_merges() {
            return Ok(false);
        }
        let steps = &mut self.steps;
        let polls = &mut self.polls;
        let max_steps = self.budget.max_steps;
        let cancelled = &mut self.cancelled;
        let stop = &mut self.stop;
        let (a, b) = {
            let mut poll = || -> bool {
                if stop.is_some() {
                    return true;
                }
                *polls = polls.saturating_add(1);
                if (*cancelled)() {
                    *stop = Some(InferenceStop::Cancelled {
                        phase: InferencePhase::DomainComparison,
                        at: 0,
                        polls: *polls,
                        progress: InferenceProgress {
                            steps: *steps,
                            ..InferenceProgress::default()
                        },
                    });
                }
                stop.is_some()
            };
            let a = self.equiv.intern_arc(left, &mut poll);
            let b = a.and_then(|_| self.equiv.intern_arc(right, &mut poll));
            (a, b)
        };
        if let Some(s) = stop.take() {
            return Err(Box::new(InferenceOutcome::Inconclusive(s)));
        }
        let (Some(a), Some(b)) = (a, b) else {
            return Ok(false);
        };
        let mut tick = || -> Result<()> {
            if let Some(s) = stop.take() {
                return Err(Box::new(InferenceOutcome::Inconclusive(s)));
            }
            *polls = polls.saturating_add(1);
            if (*cancelled)() {
                let s = InferenceStop::Cancelled {
                    phase: InferencePhase::DomainComparison,
                    at: 0,
                    polls: *polls,
                    progress: InferenceProgress {
                        steps: *steps,
                        ..InferenceProgress::default()
                    },
                };
                return Err(Box::new(InferenceOutcome::Inconclusive(s)));
            }
            *steps = steps.saturating_add(1);
            if *steps > max_steps {
                let s = InferenceStop::Resource {
                    limit: InferenceLimit::Steps,
                    allowed: max_steps,
                    observed: *steps,
                    phase: InferencePhase::DomainComparison,
                    at: 0,
                    progress: InferenceProgress {
                        steps: *steps,
                        ..InferenceProgress::default()
                    },
                };
                return Err(Box::new(InferenceOutcome::Inconclusive(s)));
            }
            Ok(())
        };
        self.equiv.is_equiv_ids(a, b, &mut tick)
    }
    fn fault(&self, fault: InferenceFault) -> Box<InferenceOutcome> {
        Box::new(InferenceOutcome::InternalFault {
            fault,
            progress: self.progress(),
        })
    }
    fn term(&mut self, result: TermOutcome<WireExpr>) -> Result<WireExpr> {
        self.check_stop()?;
        match result {
            TermOutcome::Complete(term) => Ok(term),
            TermOutcome::Inconclusive(stop) => Err(Box::new(InferenceOutcome::Inconclusive(
                InferenceStop::Materialization {
                    phase: InferencePhase::DomainComparison,
                    stop,
                    progress: self.progress(),
                },
            ))),
            TermOutcome::InternalFault(fault) => Err(self.fault(InferenceFault::Materialization {
                phase: InferencePhase::DomainComparison,
                fault,
            })),
        }
    }
    fn piece(&mut self, term: &WireExpr, root: ExprId) -> Result<WireExpr> {
        let budget = self.budget.materialization;
        let result = crate::term::copy_subterm_with(term, root, budget, &mut || self.poll());
        self.term(result)
    }
    fn comparison_subterm(&mut self, term: &WireExpr, root: ExprId) -> Result<Term> {
        let piece = self.piece(term, root)?;
        // `piece` uses the same copier as WHNF's initial materialization.
        // Keep the ordinary reducer copy when its budget can differ.
        let copied = self.budget.materialization == self.budget.whnf.materialization;
        Ok(Term::with_copy_status(piece, copied))
    }
    fn open(&mut self, term: &WireExpr, body: ExprId, local: &WireExpr) -> Result<WireExpr> {
        let budget = self.budget.materialization;
        let result =
            substitute_bound_subterms_with(term, body, 0, local, local.root(), budget, &mut || {
                self.poll()
            });
        self.term(result)
    }
    fn reserve(&mut self, term: &WireExpr) -> Result<()> {
        for node in term.nodes() {
            self.tick()?;
            if let ExprNode::Free { name } = node
                && matches!(
                    name.parts().first(),
                    Some(NamePart::Text(prefix)) if prefix == "_fln_proof_conversion"
                )
                && let Some(reserved) = self.reserved.as_mut()
            {
                reserved.insert(name.clone());
            }
        }
        Ok(())
    }
    /// Seed `self.reserved` lazily on the first fresh-local request, mirroring
    /// `InferenceEngine::initialize_reserved_names`. Local declarations (types
    /// and `let` values) are already indexed once in
    /// `self.root_context.has_reserved_local_name`, so repeated `proof_conversion`
    /// calls under large `let`-bound local contexts do not re-walk and re-bill
    /// every `local.value()` node on every binder opening
    /// (`exists_analyticFamily_positiveBall`).
    fn ensure_reserved(&mut self) -> Result<()> {
        if self.reserved.is_some() {
            return Ok(());
        }
        self.reserved = Some(BTreeSet::new());
        self.reserve(self.root_left)?;
        self.reserve(self.root_right)?;
        for (nested_left, nested_right) in std::mem::take(&mut self.unreserved_nested) {
            self.reserve(&nested_left)?;
            self.reserve(&nested_right)?;
        }
        Ok(())
    }
    fn local(&mut self) -> Result<(WireName, WireExpr)> {
        self.ensure_reserved()?;
        loop {
            self.tick()?;
            let name = WireName::from_parts(vec![
                NamePart::Text("_fln_proof_conversion".into()),
                NamePart::Numeric {
                    value: self.next,
                    overflowed: false,
                },
            ]);
            self.next = self
                .next
                .checked_add(1)
                .ok_or_else(|| self.fault(InferenceFault::FreshLocalIdentityExhausted))?;
            if !self.root_context.has_reserved_local_name(&name)
                && self
                    .reserved
                    .as_mut()
                    .is_some_and(|reserved| reserved.insert(name.clone()))
            {
                let local = self.free_local(&name)?;
                return Ok((name, local));
            }
        }
    }
    fn free_local(&self, name: &WireName) -> Result<WireExpr> {
        let root = ExprId::from_index(0)
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        Ok(WireExpr::from_parts(
            vec![ExprNode::Free { name: name.clone() }],
            vec![],
            root,
        ))
    }
    /// The local to open the binder or eta task `(kind, left, right)` at, and
    /// `context` extended by it as an assumption of type `domain`: the local the
    /// task opened before, unless `context` holds it (see `OpenedLocals`), else
    /// a fresh one.
    fn open_local(
        &mut self,
        kind: Taken,
        left: &WireExpr,
        right: &WireExpr,
        domain: WireExpr,
        context: &InferenceContext,
    ) -> Result<(WireName, WireExpr, InferenceContext)> {
        let fingerprint = PairSet::fingerprint(left, right);
        let (name, local) = match self.opened.get(fingerprint, kind, left, right) {
            Some(name) if context.local(name).is_none() => {
                let name = name.clone();
                self.tick()?;
                let local = self.free_local(&name)?;
                (name, local)
            }
            _ => {
                let (name, local) = self.local()?;
                self.opened
                    .insert(fingerprint, kind, left, right, name.clone());
                (name, local)
            }
        };
        let context = context
            .push_assumption(name.clone(), domain)
            .map_err(|_| self.fault(InferenceFault::ScopedLocalCollision { name: name.clone() }))?;
        Ok((name, local, context))
    }
    fn try_fast_nondep_const_app_type(
        &mut self,
        term: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<WireExpr>> {
        if !term.is_compact() {
            return Ok(None);
        }
        let node_count = u64::try_from(term.nodes().len()).unwrap_or(u64::MAX);
        if node_count > self.budget.inspection.max_steps
            || node_count > self.budget.inspection.max_arena_nodes
        {
            return Ok(None);
        }
        let mut cursor = term.root();
        let mut arity = 0usize;
        let name = loop {
            match term.node(cursor) {
                Some(ExprNode::Apply { function, .. }) => {
                    arity += 1;
                    cursor = *function;
                }
                Some(ExprNode::Metadata { expression, .. }) => {
                    cursor = *expression;
                }
                Some(ExprNode::Constant { name, levels }) if levels.is_empty() => break name,
                _ => return Ok(None),
            }
        };
        let Some(constant) = self.constant_lookup.find_cloned(context.constants(), name) else {
            return Ok(None);
        };
        if !constant.level_parameters().is_empty()
            || constant.safety() != crate::environment::ConstantSafety::Safe
        {
            return Ok(None);
        }
        let ty = constant.type_();
        let mut ty_cursor = ty.root();
        for _ in 0..arity {
            loop {
                match ty.node(ty_cursor) {
                    Some(ExprNode::Metadata { expression, .. }) => ty_cursor = *expression,
                    Some(ExprNode::Forall { body, .. }) => {
                        ty_cursor = *body;
                        break;
                    }
                    _ => return Ok(None),
                }
            }
        }
        loop {
            match ty.node(ty_cursor) {
                Some(ExprNode::Metadata { expression, .. }) => ty_cursor = *expression,
                Some(ExprNode::Constant {
                    name: ret_name,
                    levels,
                }) if levels.is_empty() => {
                    self.tick()?;
                    if self.budget.materialization.max_steps < 1
                        || self.budget.materialization.max_arena_nodes < 1
                    {
                        return Ok(None);
                    }
                    return Ok(Some(WireExpr::from_compact_parts(
                        vec![ExprNode::Constant {
                            name: ret_name.clone(),
                            levels: crate::wire::SmallLevels::new(),
                        }],
                        Vec::new(),
                        ExprId::ZERO,
                    )));
                }
                Some(ExprNode::Sort { level }) => {
                    // Only handle concrete zero/succ level chains without level params.
                    let mut depth = 0usize;
                    let mut lv = *level;
                    let concrete = loop {
                        match ty.level(lv) {
                            Some(crate::wire::LevelNode::Zero) => break true,
                            Some(crate::wire::LevelNode::Succ(inner)) if depth < 16 => {
                                depth += 1;
                                lv = *inner;
                            }
                            _ => break false,
                        }
                    };
                    if !concrete {
                        return Ok(None);
                    }
                    self.tick()?;
                    if self.budget.materialization.max_steps < (depth as u64 + 2)
                        || self.budget.materialization.max_arena_nodes < (depth as u64 + 2)
                    {
                        return Ok(None);
                    }
                    let mut levels = Vec::with_capacity(depth + 1);
                    levels.push(crate::wire::LevelNode::Zero);
                    for i in 0..depth {
                        let prev = crate::wire::LevelId::from_index(i).expect("small depth");
                        levels.push(crate::wire::LevelNode::Succ(prev));
                    }
                    let root_level = crate::wire::LevelId::from_index(depth).expect("small depth");
                    return Ok(Some(WireExpr::from_compact_parts(
                        vec![ExprNode::Sort { level: root_level }],
                        levels,
                        ExprId::ZERO,
                    )));
                }
                _ => return Ok(None),
            }
        }
    }
    fn infer(&mut self, term: &WireExpr, context: &InferenceContext) -> Result<Option<WireExpr>> {
        let fingerprint = InferredTypes::fingerprint(term);
        let remaining_steps = self.budget.max_steps.saturating_sub(self.steps);
        if let Some(entry) = self.caches.inferred.get(fingerprint, term)
            && remaining_steps >= entry.steps_needed
            && (!entry.has_free || all_free_locals_in_context(term, context))
        {
            let answer = entry.answer.clone();
            self.tick()?;
            return Ok(answer);
        }
        if let Some(entry) = self.local_infer_refused.get(fingerprint, term)
            && (!entry.has_free || all_free_locals_in_context(term, context))
        {
            self.tick()?;
            return Ok(None);
        }
        let steps_before = self.steps;
        if let Some(fast) = self.try_fast_nondep_const_app_type(term, context)? {
            if let Some(has_free) = scan_free_locals_in_context(term, context) {
                let steps_needed = self.steps.saturating_sub(steps_before);
                self.caches.inferred.insert(
                    fingerprint,
                    term,
                    Some(fast.clone()),
                    has_free,
                    steps_needed,
                );
            }
            return Ok(Some(fast));
        }
        let budget = self.budget;
        let mode = InferenceMode::InferOnly;
        let result =
            infer_without_proof_conversion(term, context, mode, budget, &mut || self.poll());
        self.check_stop()?;
        let answer = match result {
            InferenceOutcome::Complete(result) => Some(result.type_),
            InferenceOutcome::Refused { .. } | InferenceOutcome::Deferred { .. } => None,
            halt => return Err(Box::new(halt)),
        };
        if let Some(has_free) = scan_free_locals_in_context(term, context) {
            let steps_needed = self.steps.saturating_sub(steps_before);
            if answer.is_some() {
                self.caches.inferred.insert(
                    fingerprint,
                    term,
                    answer.clone(),
                    has_free,
                    steps_needed,
                );
            } else {
                self.local_infer_refused
                    .insert(fingerprint, term, None, has_free, steps_needed);
            }
        }
        Ok(answer)
    }
    fn whnf(&mut self, term: &WireExpr, context: &InferenceContext) -> Result<Option<WireExpr>> {
        let budget = self.budget.whnf;
        let fingerprint = WhnfTermCache::fingerprint(term);
        if let Some(entry) = self.caches.whnf.get(fingerprint, term)
            && entry.steps <= budget.max_steps
            && entry.reductions <= budget.max_reductions
            && (term.nodes().len() as u64 <= budget.materialization.max_steps
                && term.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                && term.owned_units() <= budget.materialization.max_output_units
                && entry.reduced.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                && entry.reduced.owned_units() <= budget.materialization.max_output_units)
            && (!entry.has_free || all_free_locals_in_context(term, context))
        {
            let reduced = entry.reduced.clone();
            self.tick()?;
            return Ok(Some(reduced));
        }
        let result = whnf_with(term, context.reduction(), budget, &mut || self.poll());
        self.check_stop()?;
        match result {
            WhnfOutcome::Complete(result) => {
                if let Some(has_free) = scan_free_locals_in_context(term, context) {
                    self.caches.whnf.insert(
                        fingerprint,
                        term,
                        result.term.clone(),
                        has_free,
                        result.steps,
                        result.reductions,
                    );
                }
                Ok(Some(result.term))
            }
            WhnfOutcome::Refused(_) => Ok(None),
            WhnfOutcome::Inconclusive(stop) => Err(Box::new(InferenceOutcome::Inconclusive(
                InferenceStop::Whnf {
                    argument: 0,
                    stop: Box::new(stop),
                    progress: self.progress(),
                },
            ))),
            WhnfOutcome::InternalFault(fault) => {
                Err(self.fault(InferenceFault::Whnf { argument: 0, fault }))
            }
        }
    }
    /// Core normalization (`DeltaMode::Disabled`, `ClosedPair`) for comparands
    /// in typed lazy delta. Returns `Ok(Some(None))` when already in `whnf_core`
    /// (zero allocation), `Ok(Some(Some(term)))` when reduced, and `Ok(None)`
    /// when WHNF refused the term.
    fn whnf_comparand_core(
        &mut self,
        term: &Term,
        context: &InferenceContext,
    ) -> Result<Option<Option<Term>>> {
        let budget = self.budget.whnf;
        let fingerprint = WhnfCoreTermCache::fingerprint(&term.expr);
        if let Some(entry) = self.caches.whnf_core.get(fingerprint, &term.expr)
            && entry.steps <= budget.max_steps
            && entry.reductions <= budget.max_reductions
            && (term.copied
                || (term.expr.nodes().len() as u64 <= budget.materialization.max_steps
                    && term.expr.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                    && term.expr.owned_units() <= budget.materialization.max_output_units))
            && entry.reduced.as_ref().is_none_or(|r| {
                r.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                    && r.owned_units() <= budget.materialization.max_output_units
            })
            && (!entry.has_free || all_free_locals_in_context(&term.expr, context))
        {
            let reduced = entry.reduced.clone();
            self.tick()?;
            return Ok(Some(reduced.map(|r| {
                let copied = r.is_compact()
                    && self.budget.materialization == self.budget.whnf.materialization;
                Term::with_copy_status(r, copied)
            })));
        }
        let result = crate::whnf::whnf_comparand_core_of_with(
            term.as_whnf_input(),
            term.root(),
            context.reduction(),
            budget,
            &mut || self.poll(),
        );
        self.check_stop()?;
        match result {
            crate::whnf::WhnfCoreOutcome::Unchanged {
                steps, reductions, ..
            } => {
                if let Some(has_free) = scan_free_locals_in_context(&term.expr, context) {
                    self.caches.whnf_core.insert(
                        fingerprint,
                        &term.expr,
                        None,
                        has_free,
                        steps,
                        reductions,
                    );
                }
                Ok(Some(None))
            }
            crate::whnf::WhnfCoreOutcome::Complete { result, copied } => {
                if let Some(has_free) = scan_free_locals_in_context(&term.expr, context) {
                    self.caches.whnf_core.insert(
                        fingerprint,
                        &term.expr,
                        Some(result.term.clone()),
                        has_free,
                        result.steps,
                        result.reductions,
                    );
                }
                Ok(Some(Some(Term::with_copy_status(result.term, copied))))
            }
            crate::whnf::WhnfCoreOutcome::Refused(_) => Ok(None),
            crate::whnf::WhnfCoreOutcome::Inconclusive(stop) => Err(Box::new(
                InferenceOutcome::Inconclusive(InferenceStop::Whnf {
                    argument: 0,
                    stop: Box::new(stop),
                    progress: self.progress(),
                }),
            )),
            crate::whnf::WhnfCoreOutcome::InternalFault(fault) => {
                Err(self.fault(InferenceFault::Whnf { argument: 0, fault }))
            }
        }
    }
    /// Core normalization with eager projection scrutinees (`DeltaMode::ProjCore`,
    /// `ClosedPair`), matching pinned `whnf_core(e, false, false)` and
    /// `try_unfold_proj_app` (`type_checker.cpp:420, 887, 1139`). Returns
    /// `Ok(Some(None))` when stuck/unchanged (zero allocation), `Ok(Some(Some(term)))`
    /// when reduced, and `Ok(None)` when WHNF refused the term.
    fn whnf_comparand_proj_core(
        &mut self,
        term: &Term,
        context: &InferenceContext,
    ) -> Result<Option<Option<Term>>> {
        let budget = self.budget.whnf;
        let fingerprint = WhnfCoreTermCache::fingerprint(&term.expr);
        if let Some(entry) = self.caches.whnf_proj_core.get(fingerprint, &term.expr)
            && entry.steps <= budget.max_steps
            && entry.reductions <= budget.max_reductions
            && (term.copied
                || (term.expr.nodes().len() as u64 <= budget.materialization.max_steps
                    && term.expr.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                    && term.expr.owned_units() <= budget.materialization.max_output_units))
            && entry.reduced.as_ref().is_none_or(|r| {
                r.nodes().len() as u64 <= budget.materialization.max_arena_nodes
                    && r.owned_units() <= budget.materialization.max_output_units
            })
            && (!entry.has_free || all_free_locals_in_context(&term.expr, context))
        {
            let reduced = entry.reduced.clone();
            self.tick()?;
            return Ok(Some(reduced.map(|r| {
                let copied = r.is_compact()
                    && self.budget.materialization == self.budget.whnf.materialization;
                Term::with_copy_status(r, copied)
            })));
        }
        let result = crate::whnf::whnf_comparand_proj_core_of_with(
            term.as_whnf_input(),
            term.root(),
            context.reduction(),
            budget,
            &mut || self.poll(),
        );
        self.check_stop()?;
        match result {
            crate::whnf::WhnfCoreOutcome::Unchanged {
                steps, reductions, ..
            } => {
                if let Some(has_free) = scan_free_locals_in_context(&term.expr, context) {
                    self.caches.whnf_proj_core.insert(
                        fingerprint,
                        &term.expr,
                        None,
                        has_free,
                        steps,
                        reductions,
                    );
                }
                Ok(Some(None))
            }
            crate::whnf::WhnfCoreOutcome::Complete { result, copied } => {
                if let Some(has_free) = scan_free_locals_in_context(&term.expr, context) {
                    self.caches.whnf_proj_core.insert(
                        fingerprint,
                        &term.expr,
                        Some(result.term.clone()),
                        has_free,
                        result.steps,
                        result.reductions,
                    );
                }
                Ok(Some(Some(Term::with_copy_status(result.term, copied))))
            }
            crate::whnf::WhnfCoreOutcome::Refused(_) => Ok(None),
            crate::whnf::WhnfCoreOutcome::Inconclusive(stop) => Err(Box::new(
                InferenceOutcome::Inconclusive(InferenceStop::Whnf {
                    argument: 0,
                    stop: Box::new(stop),
                    progress: self.progress(),
                }),
            )),
            crate::whnf::WhnfCoreOutcome::InternalFault(fault) => {
                Err(self.fault(InferenceFault::Whnf { argument: 0, fault }))
            }
        }
    }
    /// One lazy delta step (`DeltaMode::Once`, `ClosedPair`) for comparands in
    /// typed conversion, matching the pin's `lazy_delta_reduction_step` and
    /// preserving `WhnfInput::Copied` so consecutive steps skip input recopying.
    fn whnf_comparand_delta_for_priority(
        &mut self,
        term: &Term,
        priority: (u8, u32),
        context: &InferenceContext,
    ) -> Result<Option<Term>> {
        let budget = self.budget.whnf;
        let (result, copied) = if priority == (2, 0) {
            crate::whnf::whnf_comparand_delta_abbrev_of_with(
                term.as_whnf_input(),
                term.root(),
                context.reduction(),
                budget,
                &mut || self.poll(),
            )
        } else {
            crate::whnf::whnf_comparand_delta_once_and_proj_of_with(
                term.as_whnf_input(),
                term.root(),
                context.reduction(),
                budget,
                &mut || self.poll(),
            )
        };
        Ok(self
            .whnf_result(result)?
            .map(|reduced| Term::with_copy_status(reduced, copied)))
    }
    fn is_theorem_head_cached(&mut self, term: &WireExpr, context: &InferenceContext) -> bool {
        head_constant(term)
            .and_then(|name| self.constant_lookup.find(context.constants(), name))
            .is_some_and(|decl| decl.kind() == crate::environment::ConstantKind::Theorem)
    }

    /// Direct spine-head classification matching pinned `is_delta`
    /// (`type_checker.cpp:506`) and `try_unfold_proj_app` (`type_checker.cpp:887`):
    /// uses the arena's immutable `Apply` and `Metadata` heads when indexed.
    fn spine_head(&mut self, term: &WireExpr, context: &InferenceContext) -> Result<SpineHead> {
        let (id, wrapped) = if let Some(heads) = term.spine_heads_if_indexed(term.root()) {
            self.tick()?;
            (heads.unwrapped, heads.direct != heads.unwrapped)
        } else {
            self.tick()?;
            let mut id = term.root();
            let mut wrapped = false;
            let mut hops = 0usize;
            let max_hops = term.nodes().len();
            loop {
                match term.node(id) {
                    Some(ExprNode::Apply { function, .. }) => id = *function,
                    Some(ExprNode::Metadata { expression, .. }) => {
                        wrapped = true;
                        id = *expression;
                    }
                    _ => break (id, wrapped),
                }
                hops += 1;
                if hops & 63 == 0 {
                    self.tick()?;
                }
                if hops > max_hops {
                    self.tick()?;
                }
            }
        };
        Ok(match term.node(id) {
            Some(ExprNode::Projection { expression, .. }) => SpineHead {
                is_projection: true,
                unwrapped_projection: (!wrapped).then_some(*expression),
                ..SpineHead::default()
            },
            Some(ExprNode::Constant { name, .. }) => {
                let reduction = context.reduction();
                let constant = self.constant_lookup.find(reduction.constants(), name);
                let delta_priority = constant
                    .and_then(|constant| reduction.delta_body(constant))
                    .map(|definition| definition.hint().delta_priority());
                let is_concrete_terminal = delta_priority.is_none()
                    && constant.is_some_and(|c| c.constructor_metadata().is_some());
                SpineHead {
                    delta_priority,
                    is_concrete_terminal,
                    ..SpineHead::default()
                }
            }
            Some(
                ExprNode::NatLiteral { .. } | ExprNode::StringLiteral(_) | ExprNode::Sort { .. },
            ) => SpineHead {
                is_concrete_terminal: true,
                ..SpineHead::default()
            },
            _ => SpineHead::default(),
        })
    }
    fn whnf_result(&mut self, result: WhnfOutcome) -> Result<Option<WireExpr>> {
        self.check_stop()?;
        match result {
            WhnfOutcome::Complete(result) => Ok(Some(result.term)),
            WhnfOutcome::Refused(_) => Ok(None),
            WhnfOutcome::Inconclusive(stop) => Err(Box::new(InferenceOutcome::Inconclusive(
                InferenceStop::Whnf {
                    argument: 0,
                    stop: Box::new(stop),
                    progress: self.progress(),
                },
            ))),
            WhnfOutcome::InternalFault(fault) => {
                Err(self.fault(InferenceFault::Whnf { argument: 0, fault }))
            }
        }
    }
    fn equal(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        record_cache: bool,
    ) -> Result<Option<bool>> {
        let fingerprint = if record_cache {
            let fp = PairSet::fingerprint(left, right);
            if let Some(answer) = self.answers.get(fp, left, right) {
                return Ok(answer);
            }
            Some(fp)
        } else {
            None
        };
        // `Probe::run` owns typed lazy delta, congruence, eta, K-reduction,
        // Nat offset peeling, String literal expansion, and closed-pair Nat
        // reduction. Running untyped `run_slow` here (even on Nat/String heads)
        // would discard `Probe`'s `EquivManager`, `proven`/`disproven` caches,
        // and proof irrelevance and re-walk regular-head spines with a fresh
        // empty `ArgumentMemo`. Use quick alpha/metadata/universe equality only;
        // a literal/sort mismatch is final only at the undecomposed root pair.
        let result =
            crate::defeq::quick_def_eq_with(left, right, self.budget.defeq.quick, &mut || {
                self.poll()
            });
        self.check_stop()?;
        let answer = match result {
            crate::defeq::QuickDefEqOutcome::Equal(_) => Some(true),
            crate::defeq::QuickDefEqOutcome::NotEqual { mismatch, .. } => {
                let (ml, mr) = match mismatch {
                    crate::defeq::QuickDefEqMismatch::SortLevels { left, right }
                    | crate::defeq::QuickDefEqMismatch::NatLiterals { left, right }
                    | crate::defeq::QuickDefEqMismatch::StringLiterals { left, right } => {
                        (left, right)
                    }
                };
                if ml == left.root().index() && mr == right.root().index() {
                    Some(false)
                } else {
                    None
                }
            }
            crate::defeq::QuickDefEqOutcome::Deferred { .. } => None,
            crate::defeq::QuickDefEqOutcome::Inconclusive(stop) => {
                return Err(Box::new(InferenceOutcome::Inconclusive(
                    InferenceStop::DefEq {
                        argument: 0,
                        stop: Box::new(DefEqStop::Quick(stop)),
                        progress: self.progress(),
                    },
                )));
            }
            crate::defeq::QuickDefEqOutcome::InternalFault(fault) => {
                return Err(self.fault(InferenceFault::DefEq {
                    argument: 0,
                    fault: crate::defeq::DefEqFault::Quick(fault),
                }));
            }
        };
        if let Some(fingerprint) = fingerprint {
            self.answers.insert(fingerprint, left, right, answer);
        }
        Ok(answer)
    }

    /// Native KR-313 Nat offset peeling (`type_checker.cpp:740`): settles
    /// `Nat.zero` ↔ `0`, constructor/literal mismatches (`0` vs `Nat.succ _`),
    /// and peels contiguous `Nat.succ^k(e)` against a `NatLiteral(n)` in one
    /// step (`e` vs `n - k`, or `NotEqual` if `n < k`).
    fn nat_offset_step(&mut self, left: &WireExpr, right: &WireExpr) -> Result<NatOffsetStep> {
        let l_shape = classify_nat_shape(left, left.root());
        let r_shape = classify_nat_shape(right, right.root());
        match (l_shape, r_shape) {
            (NatShape::Zero, NatShape::Zero) => Ok(NatOffsetStep::Equal),
            (NatShape::Zero, NatShape::SuccLiteral(_) | NatShape::SuccApp(_))
            | (NatShape::SuccLiteral(_) | NatShape::SuccApp(_), NatShape::Zero) => {
                Ok(NatOffsetStep::NotEqual)
            }
            (NatShape::SuccLiteral(ll), NatShape::SuccLiteral(rl)) => Ok(if ll == rl {
                NatOffsetStep::Equal
            } else {
                NatOffsetStep::NotEqual
            }),
            (NatShape::SuccApp(la), NatShape::SuccApp(ra)) => Ok(NatOffsetStep::PeelArgs(la, ra)),
            (NatShape::SuccApp(la), NatShape::SuccLiteral(rl)) => {
                let (inner, k) = peel_nat_succ_chain(left, la);
                let Some(rem) = sub_u64_limbs(rl, k) else {
                    return Ok(NatOffsetStep::NotEqual);
                };
                let pred_left = self.comparison_subterm(left, inner)?;
                let pred_right = Term::new(nat_literal_wire(rem));
                Ok(NatOffsetStep::PeelTerms(pred_left, pred_right))
            }
            (NatShape::SuccLiteral(ll), NatShape::SuccApp(ra)) => {
                let (inner, k) = peel_nat_succ_chain(right, ra);
                let Some(rem) = sub_u64_limbs(ll, k) else {
                    return Ok(NatOffsetStep::NotEqual);
                };
                let pred_left = Term::new(nat_literal_wire(rem));
                let pred_right = self.comparison_subterm(right, inner)?;
                Ok(NatOffsetStep::PeelTerms(pred_left, pred_right))
            }
            _ => Ok(NatOffsetStep::NoMatch),
        }
    }

    /// Native KR-314 String literal expansion when one side is a `StringLiteral`
    /// and the companion is `String.ofList _` or a `String` constructor.
    fn try_string_expansion(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<(DefEqSide, WireExpr)>> {
        let constants = context.constants();
        let left_root = peel_meta_id(left, left.root());
        if let Some(ExprNode::StringLiteral(value)) = left.node(left_root)
            && is_string_of_list_or_ctor(right, constants)
        {
            return self
                .expand_string_literal(value, DefEqSide::Left)
                .map(|expanded| Some((DefEqSide::Left, expanded)));
        }
        let right_root = peel_meta_id(right, right.root());
        if let Some(ExprNode::StringLiteral(value)) = right.node(right_root)
            && is_string_of_list_or_ctor(left, constants)
        {
            return self
                .expand_string_literal(value, DefEqSide::Right)
                .map(|expanded| Some((DefEqSide::Right, expanded)));
        }
        Ok(None)
    }

    fn expand_string_literal(&mut self, value: &str, side: DefEqSide) -> Result<WireExpr> {
        let outcome = crate::string_reduce::expand_string_literal_with(
            value,
            self.budget.defeq.string,
            &mut || self.poll(),
        );
        self.check_stop()?;
        match outcome {
            crate::string_reduce::StringExpansionOutcome::Expanded(result) => Ok(result.term),
            crate::string_reduce::StringExpansionOutcome::Inconclusive(stop) => Err(Box::new(
                InferenceOutcome::Inconclusive(InferenceStop::DefEq {
                    argument: 0,
                    stop: Box::new(DefEqStop::StringExpansion {
                        side,
                        stop,
                        progress: crate::defeq::DefEqProgress::default(),
                    }),
                    progress: self.progress(),
                }),
            )),
            crate::string_reduce::StringExpansionOutcome::InternalFault { fault, .. } => Err(self
                .fault(InferenceFault::DefEq {
                    argument: 0,
                    fault: DefEqFault::StringExpansion { side, fault },
                })),
        }
    }

    /// Native KR-313 closed-pair Nat arithmetic reduction (`type_checker.cpp:1007`)
    /// run directly in `Probe::run` before lazy delta unfolding.
    fn try_reduce_nat(
        &mut self,
        candidate: &WireExpr,
        companion: &WireExpr,
        side: DefEqSide,
        context: &InferenceContext,
        stuck: &mut bool,
    ) -> Result<Option<WireExpr>> {
        if *stuck || !crate::nat_reduce::is_potential_nat_reduction(candidate, candidate.root()) {
            return Ok(None);
        }
        let outcome = crate::nat_reduce::reduce_nat_at_with(
            crate::nat_reduce::NatReductionQuery::new(
                candidate,
                candidate.root(),
                companion,
                companion.root(),
                context.reduction(),
            ),
            self.budget.defeq.nat,
            crate::nat_reduce::NatReductionScope::ClosedPair,
            &mut || self.poll(),
        );
        self.check_stop()?;
        match outcome {
            crate::nat_reduce::NatReductionOutcome::Reduced(result) => Ok(Some(result.term)),
            crate::nat_reduce::NatReductionOutcome::NotReduced { reason, .. } => {
                if !matches!(
                    reason,
                    crate::nat_reduce::NatNotReduced::OpenPair {
                        input: crate::nat_reduce::NatReductionInput::Companion
                    }
                ) {
                    *stuck = true;
                }
                Ok(None)
            }
            crate::nat_reduce::NatReductionOutcome::Refused { .. } => {
                *stuck = true;
                Ok(None)
            }
            crate::nat_reduce::NatReductionOutcome::Inconclusive(stop)
                if stop.missing_theorem_body().is_some() =>
            {
                *stuck = true;
                Ok(None)
            }
            crate::nat_reduce::NatReductionOutcome::Inconclusive(stop) => Err(Box::new(
                InferenceOutcome::Inconclusive(InferenceStop::DefEq {
                    argument: 0,
                    stop: Box::new(DefEqStop::NatReduction {
                        side,
                        stop,
                        progress: crate::defeq::DefEqProgress::default(),
                    }),
                    progress: self.progress(),
                }),
            )),
            crate::nat_reduce::NatReductionOutcome::InternalFault(fault) => {
                Err(self.fault(InferenceFault::DefEq {
                    argument: 0,
                    fault: DefEqFault::NatReduction { side, fault },
                }))
            }
        }
    }
    /// Classify two applications of one matching constant head (at equal
    /// universe levels and arity):
    /// - `SameHeadMatch::Speculative` for applications of `Regular(_)` delta
    ///   definitions, matching pinned `type_checker.cpp:936`.
    /// - `SameHeadMatch::Exact` for direct (unprojected) applications of
    ///   injective non-delta, non-`Prop`, non-unit-like heads (`Inductive`, or
    ///   a `Constructor` with `num_fields > 0` whose inductive lives in a
    ///   statically nonzero `Sort`).
    /// - `None` for `Abbrev` definitions, `Free` variables, `Axiom`/`Opaque`/
    ///   `Theorem`/`Recursor`/`Quot`, `Prop`/0-field constructors, and
    ///   projections. Projection reduction compares the requested field;
    ///   structural fallback can still compare the scrutinees when stuck.
    fn peel_rigid_exact_app(
        &mut self,
        left: &WireExpr,
        left_root: ExprId,
        right: &WireExpr,
        right_root: ExprId,
        context: &InferenceContext,
    ) -> Result<Option<Vec<(ExprId, ExprId)>>> {
        let mut l_args = Vec::new();
        let mut l_id = left_root;
        while let Some(ExprNode::Apply { function, argument }) = left.node(l_id) {
            l_args.push(*argument);
            l_id = *function;
        }
        if l_args.is_empty() {
            return Ok(None);
        }
        let mut r_args = Vec::new();
        let mut r_id = right_root;
        while let Some(ExprNode::Apply { function, argument }) = right.node(r_id) {
            r_args.push(*argument);
            r_id = *function;
        }
        if l_args.len() != r_args.len() {
            return Ok(None);
        }
        let (
            Some(ExprNode::Constant {
                name: left_name,
                levels: left_levels,
            }),
            Some(ExprNode::Constant {
                name: right_name,
                levels: right_levels,
            }),
        ) = (left.node(l_id), right.node(r_id))
        else {
            return Ok(None);
        };
        if left_name != right_name
            || left_levels.len() != right_levels.len()
            || !left_levels.iter().zip(right_levels).all(|(a, b)| {
                level_roots_equal(left.levels(), *a, right.levels(), *b).unwrap_or(false)
            })
        {
            return Ok(None);
        }
        let constants = context.constants();
        let rigid = is_exact_injective_head(constants, left_name)
            || is_rigid_non_proof_non_eta_axiom(constants, left_name, l_args.len());
        if !rigid {
            return Ok(None);
        }
        self.tick()?;
        // Keep outermost-first order so pushing onto the LIFO worklist compares
        // arguments left-to-right (matching `type_checker.cpp:1148` and K1's
        // `open_app_congruence`): data fields (`Subtype.mk.val`, `Finset.mk.val`)
        // are settled and merged into `equiv` before dependent proof fields.
        Ok(Some(l_args.into_iter().zip(r_args).collect()))
    }
    fn same_head_arguments(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<SameHeadMatch>> {
        self.tick()?;
        let spine = |term: &WireExpr| {
            let mut arguments = Vec::new();
            let mut id = term.root();
            while let Some(ExprNode::Apply { function, argument }) = term.node(id) {
                arguments.push(*argument);
                id = *function;
            }
            arguments.reverse();
            (id, arguments)
        };
        let (left_head, left_arguments) = spine(left);
        let (right_head, right_arguments) = spine(right);
        if left_arguments.is_empty() || left_arguments.len() != right_arguments.len() {
            return Ok(None);
        }
        let (
            Some(ExprNode::Constant {
                name: left_name,
                levels: left_levels,
            }),
            Some(ExprNode::Constant {
                name: right_name,
                levels: right_levels,
            }),
        ) = (left.node(left_head), right.node(right_head))
        else {
            return Ok(None);
        };
        if left_name != right_name
            || left_levels.len() != right_levels.len()
            || !left_levels.iter().zip(right_levels).all(|(l, r)| {
                level_roots_equal(left.levels(), *l, right.levels(), *r).unwrap_or(false)
            })
        {
            return Ok(None);
        }
        let reduction = context.reduction();
        let constants = reduction.constants();
        let Some(constant) = self.constant_lookup.find(constants, left_name) else {
            return Ok(None);
        };
        let pairs = || left_arguments.into_iter().zip(right_arguments).collect();
        if reduction.delta_body(constant).is_some_and(|def| {
            matches!(def.hint(), crate::environment::ReducibilityHint::Regular(_))
        }) {
            return Ok(Some(SameHeadMatch::Speculative(pairs())));
        }
        let is_exact = if constant.inductive_metadata().is_some() {
            true
        } else if let Some(ctor) = constant.constructor_metadata()
            && ctor.num_fields() > 0
        {
            let inductive = ctor.inductive().clone();
            self.constant_lookup
                .find(constants, &inductive)
                .is_some_and(
                    crate::environment::ConstantDeclaration::inductive_result_sort_is_nonzero,
                )
        } else {
            false
        };
        if is_exact {
            return Ok(Some(SameHeadMatch::Exact(pairs())));
        }
        Ok(None)
    }
    fn proof_status(&mut self, term: &WireExpr, context: &InferenceContext) -> Result<ProofStatus> {
        // A type constructor, Sort, Forall, or constructor of a statically
        // non-Prop inductive cannot itself be a proof. Avoid expensive failed
        // inference queries while descending outer telescopes and towers.
        if matches!(
            term.node(term.root()),
            Some(ExprNode::Sort { .. } | ExprNode::Forall { .. })
        ) || head_constant(term)
            .is_some_and(|name| is_statically_non_proof_head(context.constants(), name))
        {
            return Ok(ProofStatus::NotProof);
        }
        let Some(type_) = self.infer(term, context)? else {
            return Ok(ProofStatus::Unknown);
        };
        let Some(sort) = self.infer(&type_, context)? else {
            return Ok(ProofStatus::Unknown);
        };
        let Some(sort) = self.whnf(&sort, context)? else {
            return Ok(ProofStatus::Unknown);
        };
        let Some(ExprNode::Sort { level }) = sort.node(sort.root()) else {
            return Ok(ProofStatus::Unknown);
        };
        self.tick()?;
        match normalize(&WireLevel::from_parts(sort.levels().to_vec(), *level)) {
            Ok(n) if matches!(n.nodes().get(n.root().index()), Some(NormalNode::Zero)) => {
                Ok(ProofStatus::Proof(type_))
            }
            Ok(_) => Ok(ProofStatus::NotProof),
            Err(_) => Ok(ProofStatus::Unknown),
        }
    }
    /// Try KR-311 proof irrelevance (`type_checker.cpp:1117`). When either side
    /// is definitively non-`Prop` (`ProofStatus::NotProof`), clear
    /// `*check_proof`: by subject reduction, subsequent core/K/delta steps on
    /// this pair cannot turn a non-proof into a proof.
    fn try_proof_irrelevance(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        context: &InferenceContext,
        check_proof: &mut bool,
    ) -> Result<Option<(WireExpr, WireExpr)>> {
        if !*check_proof {
            return Ok(None);
        }
        match self.proof_status(left, context)? {
            ProofStatus::Proof(lt) => match self.proof_status(right, context)? {
                ProofStatus::Proof(rt) => Ok(Some((lt, rt))),
                ProofStatus::NotProof => {
                    *check_proof = false;
                    Ok(None)
                }
                ProofStatus::Unknown => Ok(None),
            },
            ProofStatus::NotProof => {
                *check_proof = false;
                Ok(None)
            }
            ProofStatus::Unknown => Ok(None),
        }
    }
    /// KR-315, the pin's `is_def_eq_unit_like` (type_checker.cpp:1073): when
    /// `left`'s type normalizes to a non-recursive, index-free, one-constructor
    /// inductive whose constructor has no fields, the two sides are convertible
    /// exactly when their types are. Like the pin, only `left`'s type is
    /// examined. `None` means the rule does not apply.
    fn unit_like_obligation(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<(WireExpr, WireExpr)>> {
        if matches!(
            left.node(left.root()),
            Some(ExprNode::Sort { .. } | ExprNode::Forall { .. })
        ) || head_constant(left).is_some_and(|name| {
            self.constant_lookup
                .find(context.constants(), name)
                .is_some_and(|constant| {
                    constant.inductive_metadata().is_some()
                        || constant
                            .constructor_metadata()
                            .is_some_and(|ctor| ctor.num_fields() > 0)
                })
        }) {
            return Ok(None);
        }
        let Some(left_type) = self.infer(left, context)? else {
            return Ok(None);
        };
        let Some(left_type) = self.whnf(&left_type, context)? else {
            return Ok(None);
        };
        let Some(head) = head_constant(&left_type) else {
            return Ok(None);
        };
        let constants = context.constants();
        let Some(inductive) = constants.find(head).and_then(|d| d.inductive_metadata()) else {
            return Ok(None);
        };
        let [constructor] = inductive.constructors() else {
            return Ok(None);
        };
        if inductive.num_indices() != 0 || inductive.is_recursive() {
            return Ok(None);
        }
        let Some(fields) = constants
            .find(constructor)
            .and_then(|d| d.constructor_metadata())
            .map(|c| c.num_fields())
        else {
            return Ok(None);
        };
        if fields != 0 {
            return Ok(None);
        }
        let Some(right_type) = self.infer(right, context)? else {
            return Ok(None);
        };
        Ok(Some((left_type, right_type)))
    }
    /// KR-312 structure eta, the pin's `try_eta_struct_core`
    /// (type_checker.cpp:812): when `s` is a full application of the only
    /// constructor of a non-recursive, index-free inductive and `t`'s head is
    /// not that constructor, `s ≟ t` holds exactly when their types do and
    /// every field argument of `s` converts with the matching projection of
    /// `t`. Returns those obligations as (from `s`, from `t`) pairs, types
    /// first; `None` means the rule does not apply.
    fn structure_eta(
        &mut self,
        s: &WireExpr,
        t: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<Vec<(WireExpr, WireExpr)>>> {
        let Some(head) = head_constant(s) else {
            return Ok(None);
        };
        if head_constant(t) == Some(head) {
            return Ok(None);
        }
        let constants = context.constants();
        let Some(constructor) = constants.find(head).and_then(|d| d.constructor_metadata()) else {
            return Ok(None);
        };
        let (inductive_name, parameters, fields) = (
            constructor.inductive().clone(),
            constructor.num_parameters() as usize,
            constructor.num_fields() as usize,
        );
        let Some(inductive) = constants
            .find(&inductive_name)
            .and_then(|d| d.inductive_metadata())
        else {
            return Ok(None);
        };
        if inductive.constructors().len() != 1
            || inductive.num_indices() != 0
            || inductive.is_recursive()
        {
            return Ok(None);
        }
        let mut arguments = Vec::new();
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, argument }) = s.node(id) {
            self.tick()?;
            arguments.push(*argument);
            id = *function;
        }
        arguments.reverse();
        if arguments.len() != parameters + fields {
            return Ok(None);
        }
        let Some(s_type) = self.infer(s, context)? else {
            return Ok(None);
        };
        let Some(t_type) = self.infer(t, context)? else {
            return Ok(None);
        };
        let mut obligations = vec![(s_type, t_type)];
        for (field, argument) in arguments[parameters..].iter().enumerate() {
            let argument = self.piece(s, *argument)?;
            let projection = self.project(t, &inductive_name, field as u64)?;
            obligations.push((argument, projection));
        }
        Ok(Some(obligations))
    }
    /// KR-317 in the typed lane, the pin's `to_cnstr_when_K` (inductive.h:31):
    /// a K recursor application `s` stuck on a major premise that is not a
    /// constructor application reduces as if that major were the inductive's
    /// nullary constructor, applied to the parameters of the major's type,
    /// whenever the major's type is definitionally equal to that constructor's.
    /// whnf applies the rule too, but gates it on a structural comparison with
    /// no typing, so it misses a type pair that only eta or proof irrelevance
    /// closes (`Fin.addCases_left`: `castLT (castAdd n i) h ≟ i`). Returns the
    /// (major type, constructor type) pair, which the caller must prove before
    /// using the rule, and `s` with the major replaced, which whnf's iota then
    /// reduces; `None` means the rule does not apply.
    fn k_reduction(
        &mut self,
        s: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<((WireExpr, WireExpr), WireExpr)>> {
        let Some(head) = head_constant(s) else {
            return Ok(None);
        };
        let constants = context.constants();
        let Some(recursor) = constants.find(head).and_then(|d| d.recursor_metadata()) else {
            return Ok(None);
        };
        if !recursor.k() {
            return Ok(None);
        }
        let major_index = [
            recursor.num_parameters(),
            recursor.num_motives(),
            recursor.num_minors(),
            recursor.num_indices(),
        ]
        .into_iter()
        .map(|count| count as usize)
        .sum::<usize>();
        // The spine as (application node, argument), innermost first.
        let mut spine = Vec::new();
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, argument }) = s.node(id) {
            self.tick()?;
            spine.push((id, *argument));
            id = *function;
        }
        spine.reverse();
        let Some(&(major_application, major_id)) = spine.get(major_index) else {
            return Ok(None);
        };
        let Some(ExprNode::Apply {
            function: before_major,
            ..
        }) = s.node(major_application)
        else {
            return Ok(None);
        };
        let before_major = *before_major;
        let major = self.piece(s, major_id)?;
        let Some(reduced_major) = self.whnf(&major, context)? else {
            return Ok(None);
        };
        if head_constant(&reduced_major)
            .and_then(|name| constants.find(name))
            .is_some_and(|declaration| declaration.constructor_metadata().is_some())
        {
            return Ok(None);
        }
        let Some(major_type) = self.infer(&major, context)? else {
            return Ok(None);
        };
        let Some(major_type) = self.whnf(&major_type, context)? else {
            return Ok(None);
        };
        // The major's type must be an application of the recursor's inductive.
        let mut type_arguments = Vec::new();
        let mut type_head = major_type.root();
        while let Some(ExprNode::Apply { function, argument }) = major_type.node(type_head) {
            self.tick()?;
            type_arguments.push(*argument);
            type_head = *function;
        }
        type_arguments.reverse();
        let Some(ExprNode::Constant {
            name: inductive_name,
            levels: inductive_levels,
        }) = major_type.node(type_head)
        else {
            return Ok(None);
        };
        if !recursor.mutual().contains(inductive_name) {
            return Ok(None);
        }
        let Some(inductive) = constants
            .find(inductive_name)
            .and_then(|d| d.inductive_metadata())
        else {
            return Ok(None);
        };
        let [constructor_name] = inductive.constructors() else {
            return Ok(None);
        };
        let parameters = inductive.num_parameters() as usize;
        if type_arguments.len() < parameters
            || constants
                .find(constructor_name)
                .and_then(|d| d.constructor_metadata())
                .is_none_or(|c| c.num_fields() != 0)
        {
            return Ok(None);
        }
        // The constructor applied to the major type's parameters, built by
        // extending a copy of the type's own arena.
        let mut nodes = major_type.nodes().to_vec();
        let mut constructor = push_node(
            &mut nodes,
            ExprNode::Constant {
                name: constructor_name.clone(),
                levels: inductive_levels.clone(),
            },
        )
        .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        for argument in &type_arguments[..parameters] {
            self.tick()?;
            constructor = push_node(
                &mut nodes,
                ExprNode::Apply {
                    function: constructor,
                    argument: *argument,
                },
            )
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        }
        let constructor = WireExpr::from_parts(nodes, major_type.levels().to_vec(), constructor);
        let Some(constructor_type) = self.infer(&constructor, context)? else {
            return Ok(None);
        };
        // `s` with the major replaced, built by extending a copy of `s`'s arena.
        let mut nodes = s.nodes().to_vec();
        let mut levels = s.levels().to_vec();
        let replacement = append_arena(&mut nodes, &mut levels, &constructor)
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        let mut root = push_node(
            &mut nodes,
            ExprNode::Apply {
                function: before_major,
                argument: replacement,
            },
        )
        .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        for &(_, argument) in &spine[major_index + 1..] {
            self.tick()?;
            root = push_node(
                &mut nodes,
                ExprNode::Apply {
                    function: root,
                    argument,
                },
            )
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        }
        Ok(Some((
            (major_type, constructor_type),
            WireExpr::from_parts(nodes, levels, root),
        )))
    }
    /// KR-317 below the head. The pin's `whnf` normalizes a recursor's major with
    /// K conversion available (`inductive_reduce_rec` whnfs the major, and the
    /// recursor steps inside that whnf call `to_cnstr_when_K`), so a K recursor
    /// stuck inside another recursor's major still reduces. Untyped reduction
    /// has no types for the K gate, and `k_reduction` examines only the head:
    /// `decide` on a `Rat` equality stuck as `Decidable.rec … (Eq.rec … h)`
    /// was deferred. A projection is reduced the same way: the pin's
    /// `whnf_core` reduces a projection's structure before projecting, with K
    /// available to the recursor steps there. Structure eta splits a
    /// constructor against a stuck cast into its fields against projections
    /// of the cast, `(Eq.rec … h).1`, which `k_reduction` alone cannot see
    /// (fln-4o0g: `CategoryTheory.Cat.bicategory.strict`). Follow the chain of
    /// stuck majors and projected structures down to the first K recursor
    /// `k_reduction` accepts, and rebuild the chain around it. The gate is the
    /// caller's, exactly as for `k_reduction`.
    fn nested_k_reduction(
        &mut self,
        s: &WireExpr,
        context: &InferenceContext,
        reach: Reach,
        depth: usize,
    ) -> Result<Option<((WireExpr, WireExpr), WireExpr)>> {
        let mut chain: Vec<(WireExpr, Descent)> = Vec::new();
        let mut current = s.clone();
        let mut chain_nodes = 0_u64;
        for _ in 0..depth {
            let (descent, inner) =
                if let Some((index, major)) = self.recursor_major(&current, context)? {
                    (Descent::Major(index), major)
                } else if reach == Reach::MajorsAndProjections
                    && let Some(structure) = self.projected_structure(&current)?
                {
                    (Descent::Projection, structure)
                } else {
                    return Ok(None);
                };
            if depth > SPECULATIVE_K_DEPTH {
                let allowed = self.budget.materialization.max_arena_nodes;
                chain_nodes = chain_nodes.saturating_add(current.nodes().len() as u64);
                if chain_nodes > allowed {
                    return Err(Box::new(InferenceOutcome::Inconclusive(
                        InferenceStop::Materialization {
                            phase: InferencePhase::DomainComparison,
                            stop: TermStop::Resource {
                                limit: crate::term::TermLimit::ArenaNodes,
                                allowed,
                                observed: chain_nodes,
                                at: current.root().index(),
                                completed_steps: self.steps,
                            },
                            progress: self.progress(),
                        },
                    )));
                }
                self.tick()?;
            }
            let inner = self.piece(&current, inner)?;
            let Some(inner) = self.whnf(&inner, context)? else {
                return Ok(None);
            };
            chain.push((current, descent));
            if let Some((gate, reduced)) = self.k_reduction(&inner, context)? {
                let mut rebuilt = reduced;
                for (term, descent) in chain.into_iter().rev() {
                    rebuilt = match descent {
                        Descent::Major(index) => self.with_argument(&term, index, &rebuilt)?,
                        Descent::Projection => self.with_projected_structure(&term, &rebuilt)?,
                    };
                }
                return Ok(Some((gate, rebuilt)));
            }
            current = inner;
        }
        Ok(None)
    }
    /// The depth of a K-like recursor below a projection:
    /// through the structure of a projection head and the major of a recursor
    /// head, read in place, with no whnf and no copy. The comparands reaching
    /// the KR-317 rules are already in whnf, so a stuck cast is already at the
    /// head of its projection's structure; a chain that does not end at one
    /// cannot fire, and skipping it spares the projected structure's whnf
    /// (BVDecide's `Udiv` lemmas paid 8.7% for it without this check).
    fn projection_k_depth(
        &mut self,
        s: &WireExpr,
        mut id: ExprId,
        context: &InferenceContext,
    ) -> Result<Option<usize>> {
        let constants = context.constants();
        // The outer projection is already known. Each next head is visited
        // under the existing inference step and cancellation limits.
        for depth in 1..=s.nodes().len() {
            self.tick()?;
            let mut arguments = Vec::new();
            let mut head = id;
            let heads = s.spine_heads_if_indexed(id);
            if let Some(heads) = heads {
                head = heads.direct;
            } else {
                while let Some(ExprNode::Apply { function, argument }) = s.node(head) {
                    self.tick()?;
                    arguments.push(*argument);
                    head = *function;
                }
            }
            match s.node(head) {
                Some(ExprNode::Projection { expression, .. }) => id = *expression,
                Some(ExprNode::Constant { name, .. }) => {
                    let Some(recursor) = constants.find(name).and_then(|d| d.recursor_metadata())
                    else {
                        return Ok(None);
                    };
                    if recursor.k() {
                        return Ok(Some(depth));
                    }
                    let major = [
                        recursor.num_parameters(),
                        recursor.num_motives(),
                        recursor.num_minors(),
                        recursor.num_indices(),
                    ]
                    .into_iter()
                    .map(|count| count as usize)
                    .sum::<usize>();
                    if heads.is_some() {
                        let mut cursor = id;
                        while let Some(ExprNode::Apply { function, argument }) = s.node(cursor) {
                            self.tick()?;
                            arguments.push(*argument);
                            cursor = *function;
                        }
                    }
                    let Some(&next) = arguments.iter().rev().nth(major) else {
                        return Ok(None);
                    };
                    id = next;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }
    /// The structure of the projection at the head of `s`'s spine, when that
    /// head is a projection.
    fn projected_structure(&mut self, s: &WireExpr) -> Result<Option<ExprId>> {
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, .. }) = s.node(id) {
            self.tick()?;
            id = *function;
        }
        Ok(match s.node(id) {
            Some(ExprNode::Projection { expression, .. }) => Some(*expression),
            _ => None,
        })
    }
    /// `s` with the structure of the projection at the head of its spine
    /// replaced by `replacement`, built by extending a copy of `s`'s arena.
    fn with_projected_structure(
        &mut self,
        s: &WireExpr,
        replacement: &WireExpr,
    ) -> Result<WireExpr> {
        let mut arguments = Vec::new();
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, argument }) = s.node(id) {
            self.tick()?;
            arguments.push(*argument);
            id = *function;
        }
        let Some(ExprNode::Projection {
            structure_name,
            index,
            ..
        }) = s.node(id)
        else {
            return Err(self.fault(InferenceFault::LiteralTypeAllocation));
        };
        let (structure_name, index) = (structure_name.clone(), *index);
        let mut nodes = s.nodes().to_vec();
        let mut levels = s.levels().to_vec();
        let replacement = append_arena(&mut nodes, &mut levels, replacement)
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        let mut root = push_node(
            &mut nodes,
            ExprNode::Projection {
                structure_name,
                index,
                expression: replacement,
            },
        )
        .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        for &argument in arguments.iter().rev() {
            self.tick()?;
            root = push_node(
                &mut nodes,
                ExprNode::Apply {
                    function: root,
                    argument,
                },
            )
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        }
        Ok(WireExpr::from_parts(nodes, levels, root))
    }
    /// The position and node of `s`'s major premise, when `s`'s head is a
    /// recursor applied far enough to have one.
    fn recursor_major(
        &mut self,
        s: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<(usize, ExprId)>> {
        let Some(head) = head_constant(s) else {
            return Ok(None);
        };
        let Some(recursor) = context
            .constants()
            .find(head)
            .and_then(|d| d.recursor_metadata())
        else {
            return Ok(None);
        };
        let index = [
            recursor.num_parameters(),
            recursor.num_motives(),
            recursor.num_minors(),
            recursor.num_indices(),
        ]
        .into_iter()
        .map(|count| count as usize)
        .sum::<usize>();
        let mut arguments = Vec::new();
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, argument }) = s.node(id) {
            self.tick()?;
            arguments.push(*argument);
            id = *function;
        }
        arguments.reverse();
        Ok(arguments.get(index).map(|&major| (index, major)))
    }
    /// `s` with its argument at `index` replaced, built by extending a copy of
    /// `s`'s arena.
    fn with_argument(
        &mut self,
        s: &WireExpr,
        index: usize,
        replacement: &WireExpr,
    ) -> Result<WireExpr> {
        let mut spine = Vec::new();
        let mut id = s.root();
        while let Some(ExprNode::Apply { function, argument }) = s.node(id) {
            self.tick()?;
            spine.push((*function, *argument));
            id = *function;
        }
        spine.reverse();
        let Some(&(before, _)) = spine.get(index) else {
            return Err(self.fault(InferenceFault::LiteralTypeAllocation));
        };
        let mut nodes = s.nodes().to_vec();
        let mut levels = s.levels().to_vec();
        let replacement = append_arena(&mut nodes, &mut levels, replacement)
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        let mut root = push_node(
            &mut nodes,
            ExprNode::Apply {
                function: before,
                argument: replacement,
            },
        )
        .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        for &(_, argument) in &spine[index + 1..] {
            self.tick()?;
            root = push_node(
                &mut nodes,
                ExprNode::Apply {
                    function: root,
                    argument,
                },
            )
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        }
        Ok(WireExpr::from_parts(nodes, levels, root))
    }
    /// `term.index` of structure `name`, built by extending a copy of `term`'s
    /// own arena, so no subterm is re-copied.
    fn project(&mut self, term: &WireExpr, name: &WireName, index: u64) -> Result<WireExpr> {
        self.tick()?;
        let mut nodes = term.nodes().to_vec();
        let root = ExprId::from_index(nodes.len())
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        nodes.push(ExprNode::Projection {
            structure_name: name.clone(),
            index,
            expression: term.root(),
        });
        Ok(WireExpr::from_parts(nodes, term.levels().to_vec(), root))
    }
    /// The domain of `term`'s type when that type normalizes to a Π, which is
    /// what eta expansion through the type needs. `None` means it does not.
    fn pi_domain(
        &mut self,
        term: &WireExpr,
        context: &InferenceContext,
    ) -> Result<Option<WireExpr>> {
        let Some(type_) = self.infer(term, context)? else {
            return Ok(None);
        };
        let Some(type_) = self.whnf(&type_, context)? else {
            return Ok(None);
        };
        let Some(ExprNode::Forall { binder_type, .. }) = type_.node(type_.root()) else {
            return Ok(None);
        };
        let binder_type = *binder_type;
        Ok(Some(self.piece(&type_, binder_type)?))
    }
    /// `term x` for the fresh local `x`, built by extending a copy of `term`'s
    /// own arena, so no subterm is re-copied.
    fn apply_to_free(&mut self, term: &WireExpr, name: WireName) -> Result<WireExpr> {
        self.tick()?;
        let mut nodes = term.nodes().to_vec();
        let local = ExprId::from_index(nodes.len())
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        nodes.push(ExprNode::Free { name });
        let root = ExprId::from_index(nodes.len())
            .ok_or_else(|| self.fault(InferenceFault::LiteralTypeAllocation))?;
        nodes.push(ExprNode::Apply {
            function: term.root(),
            argument: local,
        });
        Ok(WireExpr::from_parts(nodes, term.levels().to_vec(), root))
    }
    /// `root_deferred`: untyped conversion has just deferred this exact root
    /// pair, so asking it again would repeat that whole search for the same
    /// answer. Only the root is skipped; every derived pair is asked as usual.
    fn run(
        &mut self,
        left: &WireExpr,
        right: &WireExpr,
        context: &InferenceContext,
        root_deferred: bool,
    ) -> Result<bool> {
        #[derive(Clone, Copy)]
        struct PairState {
            /// True until either side is inferred to have a non-Prop type.
            check_proof: bool,
            /// True for logical subgoals (`Work::Pair`), false for intermediate
            /// core/K/delta steps inside one pair's lazy-delta chain (matching
            /// `type_checker.cpp:1117-1157`: intermediate delta states do not
            /// populate `taken`, `proven`/`disproven`, or `PairAnswers`).
            record_pair: bool,
            /// Per-side invariants preserved across single-sided `Work::DeltaStep`
            /// transitions: when side `s` and `context` are unchanged, repeating
            /// `whnf_comparand_core`, KR-317 checks, or `whnf_comparand_proj_core`
            /// on `s` is guaranteed to return the same no-op result.
            left_core_done: bool,
            right_core_done: bool,
            left_k_done: bool,
            right_k_done: bool,
            left_proj_stuck: bool,
            right_proj_stuck: bool,
            left_nat_stuck: bool,
            right_nat_stuck: bool,
        }
        impl PairState {
            const FRESH: Self = Self {
                check_proof: true,
                record_pair: true,
                left_core_done: false,
                right_core_done: false,
                left_k_done: false,
                right_k_done: false,
                left_proj_stuck: false,
                right_proj_stuck: false,
                left_nat_stuck: false,
                right_nat_stuck: false,
            };
            const fn after_left_step(self) -> Self {
                Self {
                    check_proof: self.check_proof,
                    record_pair: false,
                    left_core_done: false,
                    right_core_done: self.right_core_done,
                    left_k_done: false,
                    right_k_done: self.right_k_done,
                    left_proj_stuck: false,
                    right_proj_stuck: self.right_proj_stuck,
                    left_nat_stuck: false,
                    right_nat_stuck: self.right_nat_stuck,
                }
            }
            const fn after_right_step(self) -> Self {
                Self {
                    check_proof: self.check_proof,
                    record_pair: false,
                    left_core_done: self.left_core_done,
                    right_core_done: false,
                    left_k_done: self.left_k_done,
                    right_k_done: false,
                    left_proj_stuck: self.left_proj_stuck,
                    right_proj_stuck: false,
                    left_nat_stuck: self.left_nat_stuck,
                    right_nat_stuck: false,
                }
            }
            const fn after_both_steps(self) -> Self {
                Self {
                    check_proof: self.check_proof,
                    record_pair: false,
                    left_core_done: false,
                    right_core_done: false,
                    left_k_done: false,
                    right_k_done: false,
                    left_proj_stuck: false,
                    right_proj_stuck: false,
                    left_nat_stuck: false,
                    right_nat_stuck: false,
                }
            }
            const fn after_attempt_rollback(self) -> Self {
                Self {
                    left_k_done: false,
                    right_k_done: false,
                    ..self
                }
            }
        }
        enum Work {
            Pair(Term, Term, InferenceContext),
            /// Materialize a speculative argument only if the attempt reaches it.
            Argument(
                Arc<WireExpr>,
                ExprId,
                Arc<WireExpr>,
                ExprId,
                InferenceContext,
            ),
            /// Intermediate core, K-reduction, or single-step lazy-delta state
            /// of an already-entered pair.
            DeltaStep(Term, Term, InferenceContext, PairState),
            /// A pair whose congruence attempt failed, taking the other rules;
            /// the flag is the root's `root_deferred`.
            Rules(Term, Term, InferenceContext, bool, PairState),
            /// Marker sitting below a pair's sub-obligations (and below any
            /// `Work::Attempt` for that pair): reaching it records the pair in
            /// `self.proven` if no unproven `taken` skip occurred beneath it;
            /// unwinding past it on `fail!()` records it in `self.disproven`.
            Established(Arc<WireExpr>, Arc<WireExpr>, u64),
            /// Every task above this one is an argument obligation of a
            /// congruence attempt on the pair, so reaching it means they all
            /// held. `trail` records the memo generation and trail offset at
            /// the start of this attempt.
            Attempt {
                left: Term,
                right: Term,
                context: InferenceContext,
                skip_untyped: bool,
                state: PairState,
                trail: (u64, usize),
            },
            Binders(Term, Term, ExprId, ExprId, WireExpr, InferenceContext),
            /// KR-312: open `lambda`'s body at a fresh local `x : domain` and
            /// compare it with `other x`, keeping the original sides.
            Eta {
                lambda: Term,
                body: ExprId,
                other: Term,
                domain: WireExpr,
                lambda_on_left: bool,
                context: InferenceContext,
            },
        }
        if !root_deferred {
            if self.reserved.is_some() {
                self.reserve(left)?;
                self.reserve(right)?;
            } else {
                self.unreserved_nested.push((left.clone(), right.clone()));
            }
        }
        let mut work = vec![Work::Pair(
            Term::new(left.clone()),
            Term::new(right.clone()),
            context.clone(),
        )];
        let mut skip_untyped = root_deferred;
        // Every task is an obligation of one conjunction: the run succeeds only
        // if each holds, and returns false at the first that does not. A task
        // already taken on therefore never needs taking on again, and the same
        // obligations recur heavily, reached from different decompositions. On
        // `Rat.ceil_add_intCast_le_ceil_add`, 1,242 distinct pairs were asked
        // 11,186 times. Local names are fresh and bound once, so a pair of
        // terms means the same thing in every context of one run. Binder and
        // eta tasks are keyed before they open a fresh local, since the pairs
        // they produce then differ in that local's name.
        // A retained pair starts pending. A clean establishment marks it
        // proven even if the separate bounded proof cache later evicts it.
        #[derive(Clone)]
        struct AlphaArc(Arc<WireExpr>);
        impl PartialEq for AlphaArc {
            #[inline]
            fn eq(&self, other: &Self) -> bool {
                Arc::ptr_eq(&self.0, &other.0) || self.0.alpha_eq(&other.0)
            }
        }
        impl Eq for AlphaArc {}
        impl std::hash::Hash for AlphaArc {
            #[inline]
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                state.write_u64(self.0.alpha_cached_hash());
            }
        }
        #[allow(clippy::mutable_key_type)]
        let mut taken: crate::whnf::memo::FastHashMap<(Taken, AlphaArc, AlphaArc), bool> =
            crate::whnf::memo::FastHashMap::default();
        let max_taken_nodes = self.budget.max_proof_conversion_memo_nodes;
        let mut taken_nodes: usize = 0;
        let mut taken_generation = 0_u64;
        let mut taken_skips: u64 = 0;
        // A congruence attempt only proposes obligations: when one fails, the
        // attempt is abandoned and the tasks it took on are not established.
        // `trail` records what was taken while an attempt is open, so that
        // abandoning it can give those tasks back. If the memo rotates during
        // an attempt, all entries retained in the new trail were added after
        // that attempt began.
        let mut trail: Vec<(Taken, AlphaArc, AlphaArc)> = Vec::new();
        let mut attempts = 0_usize;
        'work: while let Some(task) = work.pop() {
            // A task that does not hold fails the innermost open congruence
            // attempt, whose pair then takes the other rules; outside every
            // attempt it fails the run.
            macro_rules! fail {
                () => {{
                    let Some(marker) = work
                        .iter()
                        .rposition(|task| matches!(task, Work::Attempt { .. }))
                    else {
                        return Ok(false);
                    };
                    for abandoned in work.drain(marker + 1..) {
                        if let Work::Established(a, b, _) = abandoned {
                            self.disproven.insert(a, b);
                        }
                    }
                    if let Some(Work::Attempt {
                        left,
                        right,
                        context,
                        skip_untyped,
                        state,
                        trail: (generation, mark),
                    }) = work.pop()
                    {
                        attempts -= 1;
                        let mark = if generation == taken_generation {
                            mark
                        } else {
                            0
                        };
                        for entry in trail.drain(mark..) {
                            let entry_nodes = entry
                                .1
                                .0
                                .nodes()
                                .len()
                                .saturating_add(entry.2.0.nodes().len());
                            if taken.remove(&entry).is_some() {
                                taken_nodes = taken_nodes.saturating_sub(entry_nodes);
                            }
                        }
                        self.incongruent
                            .insert(Arc::clone(&left.expr), Arc::clone(&right.expr));
                        work.push(Work::Rules(
                            left,
                            right,
                            context,
                            skip_untyped,
                            state.after_attempt_rollback(),
                        ));
                    }
                    continue 'work;
                }};
            }
            // The copier polls cancellation. The resulting pair pays its
            // ordinary comparison step when it is taken from the worklist.
            if !matches!(task, Work::Argument(..)) {
                self.tick()?;
            }
            match &task {
                Work::Pair(left, right, _) => {
                    if left.expr.alpha_eq(&right.expr)
                        || self.proven.contains(left, right)
                        || self.equiv_is_equiv(&left.expr, &right.expr)?
                    {
                        continue;
                    }
                    if self.disproven.contains(left, right) {
                        fail!();
                    }
                }
                Work::DeltaStep(left, right, ..) => {
                    if left.expr.alpha_eq(&right.expr) || self.proven.contains(left, right) {
                        continue;
                    }
                    if self.disproven.contains(left, right) {
                        fail!();
                    }
                    if self.equiv.has_merges()
                        && roots_may_be_congruent(&left.expr, &right.expr)
                        && self.equiv_is_equiv(&left.expr, &right.expr)?
                    {
                        continue;
                    }
                }
                _ => {}
            }
            let key = match &task {
                Work::Pair(left, right, _) => Some((Taken::Pair, &left.expr, &right.expr)),
                Work::Binders(left, right, ..) => Some((Taken::Binders, &left.expr, &right.expr)),
                Work::Eta {
                    lambda,
                    other,
                    lambda_on_left,
                    ..
                } => Some((Taken::Eta(*lambda_on_left), &lambda.expr, &other.expr)),
                Work::DeltaStep(..)
                | Work::Argument(..)
                | Work::Rules(..)
                | Work::Attempt { .. }
                | Work::Established(..) => None,
            };
            if let Some((kind, a, b)) = key {
                let entry_nodes = a.nodes().len().saturating_add(b.nodes().len());
                let entry = (kind, AlphaArc(Arc::clone(a)), AlphaArc(Arc::clone(b)));
                if let Some(&proven) = taken.get(&entry) {
                    if !proven {
                        taken_skips = taken_skips.saturating_add(1);
                    }
                    continue;
                }
                if entry_nodes <= max_taken_nodes
                    && taken_nodes.saturating_add(entry_nodes) > max_taken_nodes
                {
                    taken.clear();
                    trail.clear();
                    taken_nodes = 0;
                    taken_generation += 1;
                }
                if taken_nodes.saturating_add(entry_nodes) <= max_taken_nodes {
                    if attempts > 0 {
                        trail.push(entry.clone());
                    }
                    taken.insert(entry, false);
                    taken_nodes = taken_nodes.saturating_add(entry_nodes);
                }
            }
            let (left, right, context, try_congruence, skip, mut state) = match task {
                Work::Pair(left, right, context) => {
                    // Record an establishment marker BELOW any `Work::Attempt`
                    // or sub-obligations for this pair so proven sub-pairs
                    // survive sibling attempt rollbacks and fully failed pairs
                    // enter `self.disproven`.
                    work.push(Work::Established(
                        Arc::clone(&left.expr),
                        Arc::clone(&right.expr),
                        taken_skips,
                    ));
                    (
                        left,
                        right,
                        context,
                        true,
                        std::mem::take(&mut skip_untyped),
                        PairState::FRESH,
                    )
                }
                Work::DeltaStep(left, right, context, state) => {
                    (left, right, context, true, false, state)
                }
                Work::Argument(left, left_id, right, right_id, context) => {
                    if subterm_leaves_equal(&left, left_id, &right, right_id) {
                        continue;
                    }
                    if let Some(arg_pairs) =
                        self.peel_rigid_exact_app(&left, left_id, &right, right_id, &context)?
                    {
                        for (la, ra) in arg_pairs {
                            work.push(Work::Argument(
                                Arc::clone(&left),
                                la,
                                Arc::clone(&right),
                                ra,
                                context.clone(),
                            ));
                        }
                        continue;
                    }
                    let left = self.comparison_subterm(&left, left_id)?;
                    let right = self.comparison_subterm(&right, right_id)?;
                    work.push(Work::Pair(left, right, context));
                    continue;
                }
                Work::Rules(left, right, context, skip, state) => {
                    (left, right, context, false, skip, state)
                }
                Work::Established(a, b, start_skips) => {
                    if taken_skips == start_skips {
                        if let Some(proven) = taken.get_mut(&(
                            Taken::Pair,
                            AlphaArc(Arc::clone(&a)),
                            AlphaArc(Arc::clone(&b)),
                        )) {
                            *proven = true;
                        }
                        self.equiv_add(&a, &b)?;
                        self.proven.insert(a, b);
                    }
                    continue;
                }
                Work::Attempt { .. } => {
                    attempts -= 1;
                    if attempts == 0 {
                        trail.clear();
                    }
                    continue;
                }
                Work::Binders(left, right, lb, rb, domain, context) => {
                    let (_, local, context) =
                        self.open_local(Taken::Binders, &left, &right, domain, &context)?;
                    let left = Term::new(self.open(&left, lb, &local)?);
                    let right = Term::new(self.open(&right, rb, &local)?);
                    work.push(Work::Pair(left, right, context));
                    continue;
                }
                Work::Eta {
                    lambda,
                    body,
                    other,
                    domain,
                    lambda_on_left,
                    context,
                } => {
                    let (name, local, context) = self.open_local(
                        Taken::Eta(lambda_on_left),
                        &lambda,
                        &other,
                        domain,
                        &context,
                    )?;
                    let opened = Term::new(self.open(&lambda, body, &local)?);
                    let applied = Term::new(self.apply_to_free(&other, name)?);
                    let (left, right) = if lambda_on_left {
                        (opened, applied)
                    } else {
                        (applied, opened)
                    };
                    work.push(Work::Pair(left, right, context));
                    continue;
                }
            };
            if left.expr.alpha_eq(&right.expr) {
                continue;
            }
            // KR-301/KR-302: the pin's `quick_is_def_eq` sends matching
            // lambda/Pi heads directly to `is_def_eq_binding`, before lazy
            // delta. Open them in this typed worklist as well: an untyped
            // descent loses the local types needed to identify proof arguments
            // and can exhaust its budget unfolding their producers. The domain
            // obligation runs before the bodies are opened, and both remain
            // ordinary obligations of any enclosing congruence attempt.
            if let (
                Some(ExprNode::Lambda {
                    binder_type: lt,
                    body: lb,
                    ..
                }),
                Some(ExprNode::Lambda {
                    binder_type: rt,
                    body: rb,
                    ..
                }),
            )
            | (
                Some(ExprNode::Forall {
                    binder_type: lt,
                    body: lb,
                    ..
                }),
                Some(ExprNode::Forall {
                    binder_type: rt,
                    body: rb,
                    ..
                }),
            ) = (left.node(left.root()), right.node(right.root()))
            {
                let domain = self.piece(&left, *lt)?;
                let other = self.piece(&right, *rt)?;
                let (lb, rb) = (*lb, *rb);
                work.push(Work::Binders(
                    left,
                    right,
                    lb,
                    rb,
                    domain.clone(),
                    context.clone(),
                ));
                work.push(Work::Pair(Term::new(domain), Term::new(other), context));
                continue;
            }
            // If either side is headed by a theorem constant, try proof
            // irrelevance before congruence so differing proof combinators
            // (`Eq.trans`, `congrArg`, etc.) equate their proposition types
            // immediately without comparing proof subterms.
            if state.check_proof
                && (self.is_theorem_head_cached(&left, &context)
                    || self.is_theorem_head_cached(&right, &context))
                && let Some((lt, rt)) =
                    self.try_proof_irrelevance(&left, &right, &context, &mut state.check_proof)?
            {
                work.push(Work::Pair(Term::new(lt), Term::new(rt), context));
                continue;
            }
            // Congruence first, with each argument pair decided by this lane.
            // The pin tries congruence before unfolding two applications of one
            // regular definition (`lazy_delta_reduction_step`), comparing the
            // arguments with the full conversion. The untyped converter makes
            // that attempt without types, so it cannot equate proofs: a pair
            // differing only in a proof argument, such as
            // `parseFirstByte (b[0]'h₁)` against `parseFirstByte (b[0]'h₂)`,
            // unfolds on both sides until it defers, and cost
            // `utf8DecodeChar?_eq_assemble₄` its whole budget. Congruence is
            // sufficient, so a pair it cannot establish goes on to the rules
            // below unchanged.
            if try_congruence
                && !self.incongruent.contains(&left, &right)
                && let Some(matched) = self.same_head_arguments(&left, &right, &context)?
            {
                let (is_speculative, arguments) = match matched {
                    SameHeadMatch::Speculative(arguments) => (true, arguments),
                    SameHeadMatch::Exact(arguments) => (false, arguments),
                };
                // Push in forward order so the LIFO stack compares trailing
                // arguments first, as in `type_checker.cpp:786`.
                if is_speculative {
                    let left_parent = Arc::clone(&left.expr);
                    let right_parent = Arc::clone(&right.expr);
                    work.push(Work::Attempt {
                        left,
                        right,
                        context: context.clone(),
                        skip_untyped: skip,
                        state,
                        trail: (taken_generation, trail.len()),
                    });
                    attempts += 1;
                    work.extend(arguments.into_iter().map(|(left_id, right_id)| {
                        Work::Argument(
                            Arc::clone(&left_parent),
                            left_id,
                            Arc::clone(&right_parent),
                            right_id,
                            context.clone(),
                        )
                    }));
                } else {
                    // Exact (non-delta inductive/constructor) applications compare
                    // arguments left-to-right (`type_checker.cpp:1148`), so data
                    // fields precede dependent proof fields. Push reversed for LIFO.
                    let left_parent = Arc::clone(&left.expr);
                    let right_parent = Arc::clone(&right.expr);
                    for (left_id, right_id) in arguments.into_iter().rev() {
                        work.push(Work::Argument(
                            Arc::clone(&left_parent),
                            left_id,
                            Arc::clone(&right_parent),
                            right_id,
                            context.clone(),
                        ));
                    }
                }
                continue;
            }
            // Both witnesses must independently type-check as proofs. The two
            // proposition types become a further conversion obligation; merely
            // inhabiting Prop never equates distinct propositions. This runs
            // once per logical pair before lazy delta, as the pin's
            // `is_def_eq_core` runs `is_def_eq_proof_irrel` before
            // `lazy_delta_reduction` (vendored type_checker.cpp:1117, 1121),
            // and is skipped on intermediate delta steps once either side is
            // known to have a non-Prop type.
            if let Some((lt, rt)) =
                self.try_proof_irrelevance(&left, &right, &context, &mut state.check_proof)?
            {
                work.push(Work::Pair(Term::new(lt), Term::new(rt), context));
                continue;
            }
            if !skip {
                match self.equal(&left, &right, state.record_pair)? {
                    Some(true) => continue,
                    Some(false) => fail!(),
                    None => {}
                }
            }
            match self.nat_offset_step(&left, &right)? {
                NatOffsetStep::NoMatch => {}
                NatOffsetStep::Equal => continue,
                NatOffsetStep::NotEqual => fail!(),
                NatOffsetStep::PeelArgs(la, ra) => {
                    work.push(Work::Argument(
                        Arc::clone(&left.expr),
                        la,
                        Arc::clone(&right.expr),
                        ra,
                        context,
                    ));
                    continue;
                }
                NatOffsetStep::PeelTerms(next_l, next_r) => {
                    work.push(Work::Pair(next_l, next_r, context));
                    continue;
                }
            }
            let l_core = if state.left_core_done {
                None
            } else {
                let Some(reduced) = self.whnf_comparand_core(&left, &context)? else {
                    fail!()
                };
                reduced
            };
            let r_core = if state.right_core_done {
                None
            } else {
                let Some(reduced) = self.whnf_comparand_core(&right, &context)? else {
                    fail!()
                };
                reduced
            };
            // Core beta/zeta/iota/projection reduction may expose matching
            // binders, matching heads for typed congruence, or proofs without
            // eagerly unfolding any regular definition.
            let l_changed = l_core
                .as_ref()
                .is_some_and(|reduced| reduced.expr != left.expr);
            let r_changed = r_core
                .as_ref()
                .is_some_and(|reduced| reduced.expr != right.expr);
            if l_changed || r_changed {
                let next_state = match (l_changed, r_changed) {
                    (true, true) => state.after_both_steps(),
                    (true, false) => {
                        state.right_core_done = true;
                        state.after_left_step()
                    }
                    (false, true) => {
                        state.left_core_done = true;
                        state.after_right_step()
                    }
                    (false, false) => unreachable!(),
                };
                let next_l = l_core.unwrap_or(left);
                let next_r = r_core.unwrap_or(right);
                work.push(Work::DeltaStep(next_l, next_r, context, next_state));
                continue;
            }
            state.left_core_done = true;
            state.right_core_done = true;
            let (l, r) = (left, right);
            if let Some((side, expanded)) = self.try_string_expansion(&l, &r, &context)? {
                let (next_l, next_r, next_state) = match side {
                    DefEqSide::Left => (Term::new(expanded), r, state.after_left_step()),
                    DefEqSide::Right => (l, Term::new(expanded), state.after_right_step()),
                };
                work.push(Work::DeltaStep(next_l, next_r, context, next_state));
                continue 'work;
            }
            if let Some(reduced) =
                self.try_reduce_nat(&l, &r, DefEqSide::Left, &context, &mut state.left_nat_stuck)?
            {
                work.push(Work::DeltaStep(
                    Term::new(reduced),
                    r,
                    context,
                    state.after_left_step(),
                ));
                continue 'work;
            }
            if let Some(reduced) = self.try_reduce_nat(
                &r,
                &l,
                DefEqSide::Right,
                &context,
                &mut state.right_nat_stuck,
            )? {
                work.push(Work::DeltaStep(
                    l,
                    Term::new(reduced),
                    context,
                    state.after_right_step(),
                ));
                continue 'work;
            }
            // KR-317: a K recursor stuck on a non-constructor major. Like the pin,
            // reduce only once the gate is established, so an unmet gate leaves
            // the pair to lazy delta, structure eta, and congruence instead of
            // failing it.
            for (s, t, s_on_left, k_done) in [
                (&l, &r, true, state.left_k_done),
                (&r, &l, false, state.right_k_done),
            ] {
                if k_done {
                    continue;
                }
                if let Some(((major_type, constructor_type), reduced)) =
                    self.k_reduction(s, &context)?
                    && self.run(&major_type, &constructor_type, &context, false)?
                {
                    let reduced = Term::new(reduced);
                    let (a, b, next_state) = if s_on_left {
                        (reduced, t.clone(), state.after_left_step())
                    } else {
                        (t.clone(), reduced, state.after_right_step())
                    };
                    work.push(Work::DeltaStep(a, b, context.clone(), next_state));
                    continue 'work;
                }
            }
            // KR-317 below the head, under the same gate: see
            // `nested_k_reduction`.
            for (s, t, s_on_left, k_done) in [
                (&l, &r, true, state.left_k_done),
                (&r, &l, false, state.right_k_done),
            ] {
                if k_done {
                    continue;
                }
                if let Some(((major_type, constructor_type), reduced)) =
                    self.nested_k_reduction(s, &context, Reach::Majors, SPECULATIVE_K_DEPTH)?
                    && self.run(&major_type, &constructor_type, &context, false)?
                {
                    let reduced = Term::new(reduced);
                    let (a, b, next_state) = if s_on_left {
                        (reduced, t.clone(), state.after_left_step())
                    } else {
                        (t.clone(), reduced, state.after_right_step())
                    };
                    work.push(Work::DeltaStep(a, b, context.clone(), next_state));
                    continue 'work;
                }
            }
            // KR-317 through a projection (see `Reach`): reduce a K recursor
            // stuck beneath a projection before lazy delta or projection
            // congruence, as the pin's `reduce_proj` normalizes the projected
            // structure with `to_cnstr_when_K`.
            let left_head = self.spine_head(&l, &context)?;
            let right_head = self.spine_head(&r, &context)?;
            for (s, t, structure, s_on_left, k_done) in [
                (
                    &l,
                    &r,
                    left_head.unwrapped_projection,
                    true,
                    state.left_k_done,
                ),
                (
                    &r,
                    &l,
                    right_head.unwrapped_projection,
                    false,
                    state.right_k_done,
                ),
            ] {
                if k_done {
                    continue;
                }
                let Some(structure) = structure else {
                    continue;
                };
                let Some(depth) = self.projection_k_depth(s, structure, &context)? else {
                    continue;
                };
                if let Some(((major_type, constructor_type), reduced)) = self.nested_k_reduction(
                    s,
                    &context,
                    Reach::MajorsAndProjections,
                    depth.max(SPECULATIVE_K_DEPTH),
                )? && self.run(&major_type, &constructor_type, &context, false)?
                {
                    let reduced = Term::new(reduced);
                    let (a, b, next_state) = if s_on_left {
                        (reduced, t.clone(), state.after_left_step())
                    } else {
                        (t.clone(), reduced, state.after_right_step())
                    };
                    work.push(Work::DeltaStep(a, b, context.clone(), next_state));
                    continue 'work;
                }
            }
            state.left_k_done = true;
            state.right_k_done = true;
            // Pin-aligned height-ordered lazy delta (`type_checker.cpp:903-953`)
            // followed by eager-projection `whnf_core` (`type_checker.cpp:1139`):
            // - Only direct constant heads participate in delta height ordering
            //   (`is_delta`, `type_checker.cpp:506`).
            // - When one side has a delta head and the other has a projection
            //   head, reduce the projection first (`try_unfold_proj_app`,
            //   `type_checker.cpp:917, 924`) in-place via `DeltaMode::ProjCore`,
            //   remembering `*_proj_stuck` so a stuck projection is not re-walked
            //   on every step of the opposite side's delta chain.
            // - When neither side has a direct delta head (`DefUnknown`), reduce
            //   any projection head via `DeltaMode::ProjCore` (`whnf_core(e, false, false)`,
            //   `type_checker.cpp:1139`) before structural decomposition.
            let (left_is_proj, right_is_proj) = (left_head.is_projection, right_head.is_projection);
            match (left_head.delta_priority, right_head.delta_priority) {
                (Some(lh), Some(rh)) => {
                    let (next_l, next_r, l_stepped, r_stepped) = if lh > rh {
                        let Some(reduced) =
                            self.whnf_comparand_delta_for_priority(&l, lh, &context)?
                        else {
                            fail!()
                        };
                        let ch = reduced.expr != l.expr;
                        (reduced, r.clone(), ch, false)
                    } else if rh > lh {
                        let Some(reduced) =
                            self.whnf_comparand_delta_for_priority(&r, rh, &context)?
                        else {
                            fail!()
                        };
                        let ch = reduced.expr != r.expr;
                        (l.clone(), reduced, false, ch)
                    } else {
                        let Some(reduced_l) =
                            self.whnf_comparand_delta_for_priority(&l, lh, &context)?
                        else {
                            fail!()
                        };
                        let Some(reduced_r) =
                            self.whnf_comparand_delta_for_priority(&r, rh, &context)?
                        else {
                            fail!()
                        };
                        let chl = reduced_l.expr != l.expr;
                        let chr = reduced_r.expr != r.expr;
                        (reduced_l, reduced_r, chl, chr)
                    };
                    if l_stepped || r_stepped {
                        let next_state = match (l_stepped, r_stepped) {
                            (true, true) => state.after_both_steps(),
                            (true, false) => state.after_left_step(),
                            (false, true) => state.after_right_step(),
                            (false, false) => unreachable!(),
                        };
                        work.push(Work::DeltaStep(next_l, next_r, context, next_state));
                        continue 'work;
                    }
                }
                (Some(lh), None) => {
                    if right_is_proj && !state.right_proj_stuck {
                        let Some(r_proj) = self.whnf_comparand_proj_core(&r, &context)? else {
                            fail!()
                        };
                        if let Some(reduced) = r_proj
                            && reduced.expr != r.expr
                        {
                            work.push(Work::DeltaStep(
                                l,
                                reduced,
                                context,
                                state.after_right_step(),
                            ));
                            continue 'work;
                        }
                        state.right_proj_stuck = true;
                    }
                    let Some(reduced) = (if right_head.is_concrete_terminal {
                        self.whnf(&l.expr, &context)?.map(Term::new)
                    } else {
                        self.whnf_comparand_delta_for_priority(&l, lh, &context)?
                    }) else {
                        fail!()
                    };
                    if reduced.expr != l.expr {
                        work.push(Work::DeltaStep(
                            reduced,
                            r,
                            context,
                            state.after_left_step(),
                        ));
                        continue 'work;
                    }
                }
                (None, Some(rh)) => {
                    if left_is_proj && !state.left_proj_stuck {
                        let Some(l_proj) = self.whnf_comparand_proj_core(&l, &context)? else {
                            fail!()
                        };
                        if let Some(reduced) = l_proj
                            && reduced.expr != l.expr
                        {
                            work.push(Work::DeltaStep(
                                reduced,
                                r,
                                context,
                                state.after_left_step(),
                            ));
                            continue 'work;
                        }
                        state.left_proj_stuck = true;
                    }
                    let Some(reduced) = (if left_head.is_concrete_terminal {
                        self.whnf(&r.expr, &context)?.map(Term::new)
                    } else {
                        self.whnf_comparand_delta_for_priority(&r, rh, &context)?
                    }) else {
                        fail!()
                    };
                    if reduced.expr != r.expr {
                        work.push(Work::DeltaStep(
                            l,
                            reduced,
                            context,
                            state.after_right_step(),
                        ));
                        continue 'work;
                    }
                }
                (None, None) => {
                    if (left_is_proj && !state.left_proj_stuck)
                        || (right_is_proj && !state.right_proj_stuck)
                    {
                        let l_proj = if left_is_proj && !state.left_proj_stuck {
                            let Some(reduced) = self.whnf_comparand_proj_core(&l, &context)? else {
                                fail!()
                            };
                            reduced
                        } else {
                            None
                        };
                        let r_proj = if right_is_proj && !state.right_proj_stuck {
                            let Some(reduced) = self.whnf_comparand_proj_core(&r, &context)? else {
                                fail!()
                            };
                            reduced
                        } else {
                            None
                        };
                        let l_changed = l_proj.as_ref().is_some_and(|t| t.expr != l.expr);
                        let r_changed = r_proj.as_ref().is_some_and(|t| t.expr != r.expr);
                        if l_changed || r_changed {
                            let next_state = match (l_changed, r_changed) {
                                (true, true) => state.after_both_steps(),
                                (true, false) => {
                                    if right_is_proj {
                                        state.right_proj_stuck = true;
                                    }
                                    state.after_left_step()
                                }
                                (false, true) => {
                                    if left_is_proj {
                                        state.left_proj_stuck = true;
                                    }
                                    state.after_right_step()
                                }
                                (false, false) => unreachable!(),
                            };
                            let next_l = l_proj.unwrap_or(l);
                            let next_r = r_proj.unwrap_or(r);
                            work.push(Work::DeltaStep(next_l, next_r, context, next_state));
                            continue 'work;
                        }
                    }
                }
            }
            // Once lazy delta terminates on a `DeltaStep`, consult `equiv` /
            // `proven` / `disproven` once before structural decomposition so
            // delta-reduced pairs still benefit from transitivity without
            // interning every intermediate delta step.
            if !state.record_pair {
                if self.proven.contains(&l, &r) || self.equiv_is_equiv(&l.expr, &r.expr)? {
                    continue;
                }
                if self.disproven.contains(&l, &r) {
                    fail!();
                }
            }
            // KR-315 unit-like conversion (`type_checker.cpp:1157`) runs once
            // lazy delta stops (and before non-backtracking structural
            // decomposition), avoiding `whnf(infer_type(left))` on pairs
            // settled by quick equality, congruence, or lazy delta.
            if let Some((lt, rt)) = self.unit_like_obligation(&l, &r, &context)? {
                work.push(Work::Pair(Term::new(lt), Term::new(rt), context));
                continue;
            }
            // KR-312 structure eta runs once neither side can delta-unfold
            // further (pin `type_checker.cpp:1049`): a constructor application
            // against a stuck term compares types and fields against projections.
            for (s, t, s_on_left) in [(&l, &r, true), (&r, &l, false)] {
                if let Some(obligations) = self.structure_eta(s, t, &context)? {
                    for (s_part, t_part) in obligations.into_iter().rev() {
                        let (a, b) = if s_on_left {
                            (Term::new(s_part), Term::new(t_part))
                        } else {
                            (Term::new(t_part), Term::new(s_part))
                        };
                        work.push(Work::Pair(a, b, context.clone()));
                    }
                    continue 'work;
                }
            }
            match (l.node(l.root()), r.node(r.root())) {
                (Some(ExprNode::Apply { .. }), Some(ExprNode::Apply { .. })) => {
                    if self.incongruent.contains(&l, &r) {
                        fail!();
                    }
                    // Peel all matching outer Apply layers in one shot to avoid
                    // O(n^2) prefix WireExpr materializations and `taken` clones.
                    let mut l_cursor = l.root();
                    let mut r_cursor = r.root();
                    let mut arg_pairs = Vec::new();
                    while let (
                        Some(ExprNode::Apply {
                            function: lf,
                            argument: la,
                        }),
                        Some(ExprNode::Apply {
                            function: rf,
                            argument: ra,
                        }),
                    ) = (l.node(l_cursor), r.node(r_cursor))
                    {
                        self.tick()?;
                        arg_pairs.push((*la, *ra));
                        l_cursor = *lf;
                        r_cursor = *rf;
                    }
                    // `arg_pairs` is already outermost-first (m-1..0); pushing it
                    // as-is (with `heads` on top) makes the LIFO stack compare the
                    // head first, then arguments left-to-right (0..m-1), matching
                    // `type_checker.cpp:1148` (`is_def_eq(app_fn, app_fn) && is_def_eq(app_arg, app_arg)`).
                    let same_leaf = |la: ExprId, ra: ExprId| -> bool {
                        match (l.node(la), r.node(ra)) {
                            (
                                Some(ExprNode::Constant {
                                    name: ln,
                                    levels: ll,
                                }),
                                Some(ExprNode::Constant {
                                    name: rn,
                                    levels: rl,
                                }),
                            ) => {
                                ln == rn
                                    && ll.len() == rl.len()
                                    && ll.iter().zip(rl).all(|(a, b)| {
                                        level_roots_equal(l.levels(), *a, r.levels(), *b)
                                            .unwrap_or(false)
                                    })
                            }
                            (
                                Some(ExprNode::Free { name: ln }),
                                Some(ExprNode::Free { name: rn }),
                            ) => ln == rn,
                            (
                                Some(ExprNode::NatLiteral { limbs_le: ll }),
                                Some(ExprNode::NatLiteral { limbs_le: rl }),
                            ) => ll == rl,
                            (
                                Some(ExprNode::StringLiteral(ls)),
                                Some(ExprNode::StringLiteral(rs)),
                            ) => ls == rs,
                            (
                                Some(ExprNode::Sort { level: ll }),
                                Some(ExprNode::Sort { level: rl }),
                            ) => {
                                level_roots_equal(l.levels(), *ll, r.levels(), *rl).unwrap_or(false)
                            }
                            _ => false,
                        }
                    };
                    let head_equal = same_leaf(l_cursor, r_cursor);
                    let heads = if head_equal {
                        None
                    } else {
                        Some((
                            self.comparison_subterm(&l, l_cursor)?,
                            self.comparison_subterm(&r, r_cursor)?,
                        ))
                    };
                    let l_parent = Arc::clone(&l.expr);
                    let r_parent = Arc::clone(&r.expr);
                    for (la, ra) in arg_pairs {
                        if subterm_leaves_equal(&l_parent, la, &r_parent, ra) {
                            continue;
                        }
                        work.push(Work::Argument(
                            Arc::clone(&l_parent),
                            la,
                            Arc::clone(&r_parent),
                            ra,
                            context.clone(),
                        ));
                    }
                    if let Some((l_head, r_head)) = heads {
                        work.push(Work::Pair(l_head, r_head, context));
                    }
                }
                (
                    Some(ExprNode::Projection {
                        structure_name: ls,
                        index: li,
                        expression: le,
                    }),
                    Some(ExprNode::Projection {
                        structure_name: rs,
                        index: ri,
                        expression: re,
                    }),
                ) if ls == rs && li == ri => {
                    let le = self.comparison_subterm(&l, *le)?;
                    let re = self.comparison_subterm(&r, *re)?;
                    work.push(Work::Pair(le, re, context));
                }
                (Some(ExprNode::Metadata { expression: le, .. }), _) => {
                    let le = self.comparison_subterm(&l, *le)?;
                    work.push(Work::Pair(le, r, context));
                }
                (_, Some(ExprNode::Metadata { expression: re, .. })) => {
                    let re = self.comparison_subterm(&r, *re)?;
                    work.push(Work::Pair(l, re, context));
                }
                // KR-312, the pin's `try_eta_expansion_core` (type_checker.cpp:797):
                // a lambda against a non-lambda compares with the latter's eta
                // expansion through its Π-type, in either direction.
                (
                    Some(ExprNode::Lambda {
                        binder_type, body, ..
                    }),
                    _,
                ) => {
                    let (binder_type, body) = (*binder_type, *body);
                    let Some(other_domain) = self.pi_domain(&r, &context)? else {
                        fail!()
                    };
                    let domain = self.piece(&l, binder_type)?;
                    work.push(Work::Eta {
                        lambda: l,
                        body,
                        other: r,
                        domain: domain.clone(),
                        lambda_on_left: true,
                        context: context.clone(),
                    });
                    work.push(Work::Pair(
                        Term::new(domain),
                        Term::new(other_domain),
                        context,
                    ));
                }
                (
                    _,
                    Some(ExprNode::Lambda {
                        binder_type, body, ..
                    }),
                ) => {
                    let (binder_type, body) = (*binder_type, *body);
                    let Some(other_domain) = self.pi_domain(&l, &context)? else {
                        fail!()
                    };
                    let domain = self.piece(&r, binder_type)?;
                    work.push(Work::Eta {
                        lambda: r,
                        body,
                        other: l,
                        domain: domain.clone(),
                        lambda_on_left: false,
                        context: context.clone(),
                    });
                    work.push(Work::Pair(
                        Term::new(other_domain),
                        Term::new(domain),
                        context,
                    ));
                }
                _ => fail!(),
            }
        }
        Ok(true)
    }
}

/// Push `node` onto an arena under construction and return its id.
fn push_node(nodes: &mut Vec<ExprNode>, node: ExprNode) -> Option<ExprId> {
    let id = ExprId::from_index(nodes.len())?;
    nodes.push(node);
    Some(id)
}

/// Append `other`'s whole arena to one under construction, shifting every
/// reference, and return the id `other`'s root now has.
fn append_arena(
    nodes: &mut Vec<ExprNode>,
    levels: &mut Vec<LevelNode>,
    other: &WireExpr,
) -> Option<ExprId> {
    let (node_offset, level_offset) = (nodes.len(), levels.len());
    let e = |id: &ExprId| ExprId::from_index(id.index() + node_offset);
    let l = |id: &LevelId| LevelId::from_index(id.index() + level_offset);
    for level in other.levels() {
        levels.push(match level {
            LevelNode::Succ(a) => LevelNode::Succ(l(a)?),
            LevelNode::Max(a, b) => LevelNode::Max(l(a)?, l(b)?),
            LevelNode::IMax(a, b) => LevelNode::IMax(l(a)?, l(b)?),
            LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => level.clone(),
        });
    }
    for node in other.nodes() {
        nodes.push(match node {
            ExprNode::Sort { level } => ExprNode::Sort { level: l(level)? },
            ExprNode::Constant { name, levels } => ExprNode::Constant {
                name: name.clone(),
                levels: levels.iter().map(l).collect::<Option<_>>()?,
            },
            ExprNode::Apply { function, argument } => ExprNode::Apply {
                function: e(function)?,
                argument: e(argument)?,
            },
            ExprNode::Lambda {
                binder_name,
                binder_type,
                body,
                style,
            } => ExprNode::Lambda {
                binder_name: binder_name.clone(),
                binder_type: e(binder_type)?,
                body: e(body)?,
                style: *style,
            },
            ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            } => ExprNode::Forall {
                binder_name: binder_name.clone(),
                binder_type: e(binder_type)?,
                body: e(body)?,
                style: *style,
            },
            ExprNode::Let {
                declaration_name,
                type_,
                value,
                body,
                non_dependent,
            } => ExprNode::Let {
                declaration_name: declaration_name.clone(),
                type_: e(type_)?,
                value: e(value)?,
                body: e(body)?,
                non_dependent: *non_dependent,
            },
            ExprNode::Metadata {
                entries,
                expression,
            } => ExprNode::Metadata {
                entries: entries.clone(),
                expression: e(expression)?,
            },
            ExprNode::Projection {
                structure_name,
                index,
                expression,
            } => ExprNode::Projection {
                structure_name: structure_name.clone(),
                index: *index,
                expression: e(expression)?,
            },
            ExprNode::Bound { .. }
            | ExprNode::Free { .. }
            | ExprNode::Meta { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_) => node.clone(),
        });
    }
    e(&other.root())
}

/// The constant at the head of `term`'s application spine, if there is one.
fn head_constant(term: &WireExpr) -> Option<&WireName> {
    let mut id = term.root();
    loop {
        match term.node(id)? {
            ExprNode::Apply { function, .. } => id = *function,
            ExprNode::Constant { name, .. } => return Some(name),
            _ => return None,
        }
    }
}

/// Whether an application headed by `name` is statically guaranteed NOT to be
/// a proof (`Inductive` type constructors and constructors of statically
/// non-`Prop` inductives).
fn is_statically_non_proof_head(
    constants: &crate::environment::ConstantEnvironment,
    name: &WireName,
) -> bool {
    let Some(constant) = constants.find(name) else {
        return false;
    };
    if constant.inductive_metadata().is_some() {
        return true;
    }
    constant
        .constructor_metadata()
        .and_then(|ctor| constants.find(ctor.inductive()))
        .is_some_and(crate::environment::ConstantDeclaration::inductive_result_sort_is_nonzero)
}

/// Whether direct applications of `name` obey exact (iff) structural
/// congruence: non-delta, non-`Prop`, non-unit-like injective heads
/// (`Inductive`, or a `Constructor` with `num_fields > 0` whose inductive lives
/// in a statically nonzero `Sort`).
fn subterm_leaves_equal(
    left: &WireExpr,
    left_id: ExprId,
    right: &WireExpr,
    right_id: ExprId,
) -> bool {
    match (left.node(left_id), right.node(right_id)) {
        (
            Some(ExprNode::Constant {
                name: ln,
                levels: ll,
            }),
            Some(ExprNode::Constant {
                name: rn,
                levels: rl,
            }),
        ) => {
            ln == rn
                && ll.len() == rl.len()
                && ll.iter().zip(rl).all(|(a, b)| {
                    level_roots_equal(left.levels(), *a, right.levels(), *b).unwrap_or(false)
                })
        }
        (Some(ExprNode::Free { name: ln }), Some(ExprNode::Free { name: rn })) => ln == rn,
        (
            Some(ExprNode::NatLiteral { limbs_le: ll }),
            Some(ExprNode::NatLiteral { limbs_le: rl }),
        ) => ll == rl,
        (Some(ExprNode::StringLiteral(ls)), Some(ExprNode::StringLiteral(rs))) => ls == rs,
        (Some(ExprNode::Sort { level: ll }), Some(ExprNode::Sort { level: rl })) => {
            level_roots_equal(left.levels(), *ll, right.levels(), *rl).unwrap_or(false)
        }
        _ => false,
    }
}

/// Whether `name` applied to `arity` arguments is a safe monomorphic axiom whose
/// return type is guaranteed to be neither `Prop`, nor a `Forall`, nor an
/// `Inductive` (so neither proof irrelevance, unit-like conversion, structure
/// eta, function eta, nor any head reduction can ever apply to it).
fn is_rigid_non_proof_non_eta_axiom(
    constants: &crate::environment::ConstantEnvironment,
    name: &WireName,
    arity: usize,
) -> bool {
    let Some(constant) = constants.find(name) else {
        return false;
    };
    if constant.kind() != crate::environment::ConstantKind::Axiom
        || !constant.level_parameters().is_empty()
        || constant.safety() != crate::environment::ConstantSafety::Safe
    {
        return false;
    }
    let ty = constant.type_();
    let mut cursor = ty.root();
    for _ in 0..arity {
        loop {
            match ty.node(cursor) {
                Some(ExprNode::Metadata { expression, .. }) => cursor = *expression,
                Some(ExprNode::Forall { body, .. }) => {
                    cursor = *body;
                    break;
                }
                _ => return false,
            }
        }
    }
    loop {
        match ty.node(cursor) {
            Some(ExprNode::Metadata { expression, .. }) => cursor = *expression,
            Some(ExprNode::Sort { .. }) => return true,
            Some(ExprNode::Constant {
                name: ret_name,
                levels,
            }) if levels.is_empty() => {
                let Some(ret_const) = constants.find(ret_name) else {
                    return false;
                };
                if ret_const.kind() != crate::environment::ConstantKind::Axiom
                    || !ret_const.level_parameters().is_empty()
                    || ret_const.safety() != crate::environment::ConstantSafety::Safe
                {
                    return false;
                }
                let ret_ty = ret_const.type_();
                let mut rc = ret_ty.root();
                while let Some(ExprNode::Metadata { expression, .. }) = ret_ty.node(rc) {
                    rc = *expression;
                }
                return matches!(
                    ret_ty.node(rc),
                    Some(ExprNode::Sort { level })
                        if matches!(ret_ty.level(*level), Some(crate::wire::LevelNode::Succ(_)))
                );
            }
            _ => return false,
        }
    }
}

fn is_exact_injective_head(
    constants: &crate::environment::ConstantEnvironment,
    name: &WireName,
) -> bool {
    let Some(constant) = constants.find(name) else {
        return false;
    };
    if constant.inductive_metadata().is_some() {
        return true;
    }
    let Some(ctor) = constant.constructor_metadata() else {
        return false;
    };
    if ctor.num_fields() == 0 {
        return false;
    }
    constants
        .find(ctor.inductive())
        .is_some_and(crate::environment::ConstantDeclaration::inductive_result_sort_is_nonzero)
}

enum NatShape<'a> {
    Zero,
    SuccLiteral(&'a [u64]),
    SuccApp(ExprId),
    Other,
}

fn peel_meta_id(term: &WireExpr, mut id: ExprId) -> ExprId {
    while let Some(ExprNode::Metadata { expression, .. }) = term.node(id)
        && expression.index() < id.index()
    {
        id = *expression;
    }
    id
}

fn is_nat_const_id(term: &WireExpr, id: ExprId, leaf: &str) -> bool {
    let id = peel_meta_id(term, id);
    matches!(
        term.node(id),
        Some(ExprNode::Constant { name, levels })
            if levels.is_empty()
                && matches!(
                    name.parts(),
                    [NamePart::Text(ns), NamePart::Text(l)]
                        if ns == "Nat" && l == leaf
                )
    )
}

fn classify_nat_shape<'a>(term: &'a WireExpr, root: ExprId) -> NatShape<'a> {
    let id = peel_meta_id(term, root);
    match term.node(id) {
        Some(ExprNode::NatLiteral { limbs_le }) => {
            if limbs_le.is_empty() {
                NatShape::Zero
            } else if limbs_le.last() == Some(&0) {
                NatShape::Other
            } else {
                NatShape::SuccLiteral(limbs_le.as_slice())
            }
        }
        Some(ExprNode::Constant { name, levels })
            if levels.is_empty()
                && matches!(
                    name.parts(),
                    [NamePart::Text(ns), NamePart::Text(l)]
                        if ns == "Nat" && l == "zero"
                ) =>
        {
            NatShape::Zero
        }
        Some(ExprNode::Apply { function, argument })
            if is_nat_const_id(term, *function, "succ") =>
        {
            NatShape::SuccApp(*argument)
        }
        _ => NatShape::Other,
    }
}

fn peel_nat_succ_chain(term: &WireExpr, mut arg: ExprId) -> (ExprId, u64) {
    let mut k = 1_u64;
    loop {
        let id = peel_meta_id(term, arg);
        if let Some(ExprNode::Apply { function, argument }) = term.node(id)
            && argument.index() < id.index()
            && is_nat_const_id(term, *function, "succ")
            && let Some(next_k) = k.checked_add(1)
        {
            arg = *argument;
            k = next_k;
        } else {
            break (id, k);
        }
    }
}

enum NatOffsetStep {
    NoMatch,
    Equal,
    NotEqual,
    PeelArgs(ExprId, ExprId),
    PeelTerms(Term, Term),
}

fn sub_u64_limbs(limbs: &[u64], mut borrow: u64) -> Option<Vec<u64>> {
    let mut out = Vec::with_capacity(limbs.len());
    for &limb in limbs {
        let (diff, underflow) = limb.overflowing_sub(borrow);
        out.push(diff);
        borrow = u64::from(underflow);
    }
    if borrow != 0 {
        return None;
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    Some(out)
}

fn nat_literal_wire(limbs_le: Vec<u64>) -> WireExpr {
    WireExpr::from_parts(
        vec![ExprNode::NatLiteral {
            limbs_le: limbs_le.into(),
        }],
        Vec::new(),
        ExprId::ZERO,
    )
}

fn is_string_of_list_or_ctor(
    term: &WireExpr,
    constants: &crate::environment::ConstantEnvironment,
) -> bool {
    let id = peel_meta_id(term, term.root());
    let Some(ExprNode::Apply { function, .. }) = term.node(id) else {
        return false;
    };
    let fn_id = peel_meta_id(term, *function);
    match term.node(fn_id) {
        Some(ExprNode::Constant { name, levels }) if levels.is_empty() => matches!(
            name.parts(),
            [NamePart::Text(ns), NamePart::Text(leaf)] if ns == "String" && leaf == "ofList"
        ) || constants
            .find(name)
            .and_then(|decl| decl.constructor_metadata())
            .is_some_and(
                |ctor| matches!(ctor.inductive().parts(), [NamePart::Text(ns)] if ns == "String"),
            ),
        _ => false,
    }
}

/// The typed lane for a pair untyped conversion has just DEFERRED, under an
/// equivalent context: both callers reach it only on that outcome, so the root's
/// untyped query is not repeated.
/// Fast O(spine-depth) filter for checking `EquivManager` on an intermediate
/// `Work::DeltaStep`: returns `true` only when both unwrapped roots share a
/// congruence-eligible constructor (and, for `Apply`, the same head leaf),
/// preventing thousands of delta-vs-projection steps from interning whole
/// multi-kilobyte arenas into `EquivManager` only to fail on the root tag.
fn roots_may_be_congruent(left: &WireExpr, right: &WireExpr) -> bool {
    fn peel(term: &WireExpr) -> (ExprId, usize) {
        let mut id = term.root();
        let mut args = 0usize;
        loop {
            match term.node(id) {
                Some(ExprNode::Metadata { expression, .. }) if expression.index() < id.index() => {
                    id = *expression;
                }
                Some(ExprNode::Apply { function, .. }) if function.index() < id.index() => {
                    args += 1;
                    id = *function;
                }
                _ => return (id, args),
            }
        }
    }
    let (lh, la) = peel(left);
    let (rh, ra) = peel(right);
    if la != ra {
        return false;
    }
    match (left.node(lh), right.node(rh)) {
        (Some(ExprNode::Constant { name: a, .. }), Some(ExprNode::Constant { name: b, .. })) => {
            a == b
        }
        (Some(ExprNode::Free { name: a }), Some(ExprNode::Free { name: b })) => a == b,
        (Some(ExprNode::Bound { index: a }), Some(ExprNode::Bound { index: b })) => a == b,
        (
            Some(ExprNode::Projection {
                structure_name: sa,
                index: ia,
                ..
            }),
            Some(ExprNode::Projection {
                structure_name: sb,
                index: ib,
                ..
            }),
        ) => sa == sb && ia == ib,
        (Some(ExprNode::Lambda { .. }), Some(ExprNode::Lambda { .. }))
        | (Some(ExprNode::Forall { .. }), Some(ExprNode::Forall { .. }))
        | (Some(ExprNode::Sort { .. }), Some(ExprNode::Sort { .. })) => true,
        (
            Some(ExprNode::Let {
                non_dependent: a, ..
            }),
            Some(ExprNode::Let {
                non_dependent: b, ..
            }),
        ) => a == b,
        _ => false,
    }
}

pub(crate) fn proof_conversion_with(
    left: &WireExpr,
    right: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> ProofConversionOutcome {
    let mut equiv = EquivManager::new(budget.max_proof_conversion_memo_nodes);
    let mut next_local = 0_u64;
    proof_conversion_with_equiv(
        left,
        right,
        context,
        mode,
        budget,
        &mut equiv,
        &mut next_local,
        cancelled,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn proof_conversion_with_equiv(
    left: &WireExpr,
    right: &WireExpr,
    context: &InferenceContext,
    mode: InferenceMode,
    budget: InferenceBudget,
    equiv: &mut EquivManager,
    next_local: &mut u64,
    cancelled: &mut dyn FnMut() -> bool,
) -> ProofConversionOutcome {
    let mut caches = ProofConvCaches::default();
    let mut constant_lookup = crate::environment::ConstantLookupCache::default();
    proof_conversion_with_caches(
        left,
        right,
        context,
        mode,
        budget,
        equiv,
        next_local,
        &mut caches,
        &mut constant_lookup,
        cancelled,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn proof_conversion_with_caches(
    left: &WireExpr,
    right: &WireExpr,
    context: &InferenceContext,
    _mode: InferenceMode,
    budget: InferenceBudget,
    equiv: &mut EquivManager,
    next_local: &mut u64,
    caches: &mut ProofConvCaches,
    constant_lookup: &mut crate::environment::ConstantLookupCache,
    cancelled: &mut dyn FnMut() -> bool,
) -> ProofConversionOutcome {
    let mut probe = Probe {
        budget,
        steps: 0,
        polls: 0,
        cancelled,
        stop: None,
        root_left: left,
        root_right: right,
        root_context: context,
        reserved: None,
        unreserved_nested: Vec::new(),
        next: *next_local,
        constant_lookup,
        incongruent: PairSet::default(),
        proven: PairSet::default(),
        equiv,
        disproven: PairSet::default(),
        answers: PairAnswers::default(),
        caches,
        local_infer_refused: InferredTypes::default(),
        opened: OpenedLocals::default(),
    };
    let outcome = match probe.run(left, right, context, true) {
        Ok(equal) => ProofConversionOutcome::Complete {
            equal,
            polls: probe.steps,
        },
        Err(halt) => ProofConversionOutcome::Halted(halt),
    };
    *next_local = probe.next;
    outcome
}

#[cfg(test)]
mod tests {
    use super::*;

    fn constant(text: &str) -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: WireName::from_parts(vec![NamePart::Text(text.into())]),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::from_index(0).expect("the first expression id"),
        )
    }

    /// A recorded local belongs to exactly its task's key: the kind and both
    /// terms. The fingerprint normally separates two keys before they are
    /// compared, so each lookup here passes the SAME fingerprint, standing for
    /// a collision; only the exact comparison can then tell the keys apart. A
    /// key missing the second term would reopen an eta task at the local of
    /// another with the same lambda, and one missing the kind would open a
    /// binder pair at an eta task's local.
    #[test]
    fn an_opened_local_is_found_only_for_its_exact_key() {
        let mut opened = OpenedLocals::default();
        let (lambda, other, different) = (constant("lambda"), constant("a"), constant("b"));
        let name = WireName::from_parts(vec![NamePart::Text("x".into())]);
        let bucket = 7;
        opened.insert(bucket, Taken::Eta(false), &lambda, &other, name.clone());
        assert_eq!(
            opened.get(bucket, Taken::Eta(false), &lambda, &other),
            Some(&name)
        );
        assert_eq!(
            opened.get(bucket, Taken::Eta(false), &lambda, &different),
            None,
            "the second term is part of the key"
        );
        assert_eq!(
            opened.get(bucket, Taken::Eta(false), &different, &other),
            None,
            "the first term is part of the key"
        );
        assert_eq!(
            opened.get(bucket, Taken::Eta(true), &lambda, &other),
            None,
            "the eta side is part of the key"
        );
        assert_eq!(
            opened.get(bucket, Taken::Binders, &lambda, &other),
            None,
            "the task kind is part of the key"
        );
    }

    #[test]
    fn lazy_reservation_prevents_variable_capture_from_terms_and_let_local_values() {
        let colliding = WireName::from_parts(vec![
            NamePart::Text("_fln_proof_conversion".into()),
            NamePart::Numeric {
                value: 0,
                overflowed: false,
            },
        ]);
        let binder = WireName::from_parts(vec![NamePart::Text("x".into())]);
        let let_name = WireName::from_parts(vec![NamePart::Text("let_k".into())]);
        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(0).expect("level 0"),
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(0).expect("expr 0"),
        );
        let free_colliding = WireExpr::from_parts(
            vec![ExprNode::Free {
                name: colliding.clone(),
            }],
            Vec::new(),
            ExprId::from_index(0).expect("expr 0"),
        );
        // `fun x : Prop => _fln_proof_conversion.0` must NOT equal `fun x : Prop => x`.
        let lam_const_free = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::from_index(0).expect("level 0"),
                },
                ExprNode::Free { name: colliding },
                ExprNode::Lambda {
                    binder_name: binder.clone(),
                    binder_type: ExprId::from_index(0).expect("domain"),
                    body: ExprId::from_index(1).expect("free body"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lambda root"),
        );
        // `fun x : Prop => let_k`, where `let_k := _fln_proof_conversion.0`,
        // must ALSO NOT equal `fun x : Prop => x` after `let_k` unfolds.
        let lam_let_ref = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::from_index(0).expect("level 0"),
                },
                ExprNode::Free {
                    name: let_name.clone(),
                },
                ExprNode::Lambda {
                    binder_name: binder.clone(),
                    binder_type: ExprId::from_index(0).expect("domain"),
                    body: ExprId::from_index(1).expect("let body"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lambda root"),
        );
        let lam_identity = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::from_index(0).expect("level 0"),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: binder,
                    binder_type: ExprId::from_index(0).expect("domain"),
                    body: ExprId::from_index(1).expect("bound body"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lambda root"),
        );
        let constants = match crate::environment::ConstantEnvironment::build(
            Vec::new(),
            crate::environment::EnvironmentBudget::unlimited(),
        ) {
            crate::environment::EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("empty constant environment must build: {other:?}"),
        };
        let context = InferenceContext::new(
            vec![LocalDeclaration::definition(
                let_name,
                sort0,
                free_colliding,
            )],
            Vec::new(),
            constants,
        )
        .expect("context with let local must build");

        let direct = proof_conversion_with(
            &lam_const_free,
            &lam_identity,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                direct,
                ProofConversionOutcome::Complete { equal: false, .. }
            ),
            "direct free-name collision would capture the binder local: {direct:?}"
        );

        let via_let = proof_conversion_with(
            &lam_let_ref,
            &lam_identity,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                via_let,
                ProofConversionOutcome::Complete { equal: false, .. }
            ),
            "let-value free-name collision would capture the binder local after zeta: {via_let:?}"
        );
    }

    #[test]
    fn domain_equality_cache_separates_pairs_and_records_steps_needed() {
        let mut cache = DomainEqualityCache::default();
        let (a, b, c) = (constant("a"), constant("b"), constant("c"));
        let fp = PairSet::fingerprint(&a, &b);
        assert_eq!(cache.get(fp, &a, &b), None);
        cache.insert(fp, &a, &b, 42);
        assert_eq!(cache.get(fp, &a, &b), Some(42));
        assert_eq!(cache.get(PairSet::fingerprint(&b, &a), &b, &a), None);
        assert_eq!(cache.get(fp, &a, &c), None);
    }

    #[test]
    fn quick_subterm_literal_mismatch_does_not_reject_reducible_application() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let nat_to_nat = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Nat"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("n"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("forall"),
        );
        let ignore_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Nat"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::NatLiteral {
                    limbs_le: crate::wire::SmallLimbs::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("n"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("zero"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("lambda"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("Nat"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("ignore"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    nat_to_nat,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        ignore_body,
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let app_lit = |v: u64| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("ignore"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::NatLiteral {
                        limbs_le: crate::wire::SmallLimbs::from_slice(&[v]),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("lit"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("apply"),
            )
        };
        // `ignore 1 ≟ ignore 2`: quick conversion sees a subterm NatLiteral
        // mismatch beneath `ignore`, which must defer (not falsely reject) so
        // lazy delta unfolds `ignore` to `0 ≟ 0`.
        let outcome = proof_conversion_with(
            &app_lit(1),
            &app_lit(2),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                outcome,
                ProofConversionOutcome::Complete { equal: true, .. }
            ),
            "subterm literal mismatch under reducible head must not falsely reject: {outcome:?}"
        );
    }

    #[test]
    fn typed_lazy_delta_matches_shared_head_before_unfolding_it() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::ZERO,
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        // `P : Prop`, `p1 p2 : P`, `T : Type`, `t0 : T`.
        // `shared : P -> T := fun _ => t0` (Regular height 1).
        // `wrap : P -> T := fun h => shared h` (Regular height 2).
        // Comparing `wrap p1` vs `shared p2`: lazy delta unfolds `wrap` (height 2)
        // to `shared p1`, matches shared head `shared` (height 1), and settles
        // `p1 ≟ p2` by proof irrelevance without unfolding `shared`.
        let p_const = constant("P");
        let t_const = constant("T");
        let p_to_t = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("P"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("h"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("body"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("root"),
        );
        let shared_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("P"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("t0"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("h"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("t0"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(3).expect("root"),
        );
        let wrap_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("P"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("shared"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("shared"),
                    argument: ExprId::from_index(2).expect("bvar"),
                },
                ExprNode::Lambda {
                    binder_name: name("h"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(3).expect("apply"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(4).expect("root"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("P"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_prop,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p1"),
                ConstantDeclaration::header(
                    Vec::new(),
                    p_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p2"),
                ConstantDeclaration::header(
                    Vec::new(),
                    p_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("T"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("t0"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("shared"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    p_to_t.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        shared_body,
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("wrap"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    p_to_t,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        wrap_body,
                        ReducibilityHint::Regular(2),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let apply = |f: &str, a: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(a),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("arg"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("apply"),
            )
        };
        let outcome = proof_conversion_with(
            &apply("wrap", "p1"),
            &apply("shared", "p2"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                outcome,
                ProofConversionOutcome::Complete { equal: true, .. }
            ),
            "height-ordered lazy delta must unfold wrap to shared and prove p1 ≟ p2: {outcome:?}"
        );
    }

    #[test]
    fn typed_lazy_delta_skips_proof_type_and_pair_set_on_intermediate_steps() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        assert!(
            ReducibilityHint::Regular(0).delta_priority()
                > ReducibilityHint::Opaque.delta_priority()
        );
        assert!(
            ReducibilityHint::Abbrev.delta_priority()
                > ReducibilityHint::Regular(u32::MAX).delta_priority()
        );
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let t_const = constant("T");
        let mut entries = vec![
            ConstantEntry::new(
                name("T"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("d0"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
        ];
        // Build a 12-step regular delta chain `d12 -> d11 -> ... -> d0 : T`
        // over a non-Prop carrier `T : Type`.
        for i in 1_u32..=12 {
            let prev = format!("d{}", i - 1);
            let cur = format!("d{i}");
            entries.push(ConstantEntry::new(
                name(&cur),
                ConstantDeclaration::definition(
                    Vec::new(),
                    t_const.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        constant(&prev),
                        ReducibilityHint::Regular(i),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ));
        }
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let left = constant("d12");
        let right = constant("d0");
        let mut cancelled = || false;
        let mut probe = Probe {
            budget: InferenceBudget::unlimited(),
            steps: 0,
            polls: 0,
            cancelled: &mut cancelled,
            stop: None,
            root_left: &left,
            root_right: &right,
            root_context: &context,
            reserved: None,
            unreserved_nested: Vec::new(),
            next: 0,
            constant_lookup: &mut crate::environment::ConstantLookupCache::default(),
            incongruent: PairSet::default(),
            proven: PairSet::default(),
            equiv: &mut EquivManager::new(
                InferenceBudget::unlimited().max_proof_conversion_memo_nodes,
            ),
            disproven: PairSet::default(),
            answers: PairAnswers::default(),
            caches: &mut ProofConvCaches::default(),
            local_infer_refused: InferredTypes::default(),
            opened: OpenedLocals::default(),
        };
        let equal = probe
            .run(&left, &right, &context, true)
            .expect("delta chain must succeed");
        assert!(equal);
        // Only the entry term `d12` and its type `T` should have been inferred;
        // intermediate delta states `d11..d1` must not re-run `proof_status`.
        assert!(
            probe.caches.inferred.current.buckets.len() <= 3,
            "intermediate lazy-delta steps must not re-run proof_type inference: inferred_buckets={}",
            probe.caches.inferred.current.buckets.len()
        );
        // Only the logical root pair `(d12, d0)` enters `proven`; intermediate
        // delta pairs `(d11, d0) .. (d1, d0)` must not thrash `PairSet`.
        assert!(
            probe.proven.current.buckets.len() <= 1,
            "intermediate lazy-delta steps must not populate PairSet: proven_buckets={}",
            probe.proven.current.buckets.len()
        );
        // Intermediate delta steps must not clone into `PairAnswers`.
        assert_eq!(
            probe.answers.current.buckets.len(),
            0,
            "intermediate lazy-delta steps must not populate PairAnswers"
        );
    }

    #[test]
    fn abbrev_and_mismatched_projection_heads_skip_speculative_congruence() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let t_const = constant("T");
        let t_to_t = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("forall"),
        );
        // `coe : T -> T := fun _ => t0` with `ReducibilityHint::Abbrev`.
        // Comparing `coe a ≟ coe b` (with distinct axioms `a`, `b : T`) must
        // unfold `coe` directly without pushing a speculative `Work::Attempt`
        // congruence (so `probe.incongruent` stays empty).
        let coe_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("t0"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("t0"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("lambda"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("T"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("t0"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("a"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("b"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("coe"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    t_to_t,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        coe_body,
                        ReducibilityHint::Abbrev,
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let apply = |f: &str, arg: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(arg),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("arg"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("apply"),
            )
        };
        let left = apply("coe", "a");
        let right = apply("coe", "b");
        let mut cancelled = || false;
        let mut probe = Probe {
            budget: InferenceBudget::unlimited(),
            steps: 0,
            polls: 0,
            cancelled: &mut cancelled,
            stop: None,
            root_left: &left,
            root_right: &right,
            root_context: &context,
            reserved: None,
            unreserved_nested: Vec::new(),
            next: 0,
            constant_lookup: &mut crate::environment::ConstantLookupCache::default(),
            incongruent: PairSet::default(),
            proven: PairSet::default(),
            equiv: &mut EquivManager::new(
                InferenceBudget::unlimited().max_proof_conversion_memo_nodes,
            ),
            disproven: PairSet::default(),
            answers: PairAnswers::default(),
            caches: &mut ProofConvCaches::default(),
            local_infer_refused: InferredTypes::default(),
            opened: OpenedLocals::default(),
        };
        assert!(
            probe
                .run(&left, &right, &context, true)
                .expect("abbrev delta must succeed")
        );
        assert!(
            probe.incongruent.current.buckets.is_empty(),
            "Abbrev head must unfold directly without speculative congruence attempts"
        );
        // Distinct heads beneath matching projections must also skip speculative
        // congruence (`a.0` vs `b.0` has `same_head_arguments == None`).
        let proj = |target: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(target),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Projection {
                        structure_name: name("S"),
                        index: 0,
                        expression: ExprId::ZERO,
                    },
                ],
                Vec::new(),
                ExprId::from_index(1).expect("proj"),
            )
        };
        assert_eq!(
            probe
                .same_head_arguments(&proj("a"), &proj("b"), &context)
                .expect("same_head_arguments"),
            None,
            "projections over distinct heads must not trigger speculative congruence"
        );
    }

    #[test]
    fn applied_projection_reduces_without_speculative_congruence_and_pair_set_is_symmetric() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety,
            ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
            EnvironmentOutcome, InductiveDeclaration, ReducibilityHint,
        };
        let mut set = PairSet::default();
        let (x, y) = (Arc::new(constant("x")), Arc::new(constant("y")));
        set.insert(Arc::clone(&x), Arc::clone(&y));
        assert!(set.contains(&x, &y));
        assert!(set.contains(&y, &x), "PairSet must be symmetric");

        // Model `(EquivLike.toFunLike ...).0 e1 x ≟ (EquivLike.toFunLike ...).0 e2 x`
        // where `e1 = Box.mk f u1` and `e2 = Box.mk f u2` share field 0 (`f`)
        // but differ in field 1 (`u1 != u2`). Applied projection must NOT push
        // a speculative `Work::Attempt` comparing `e1 ≟ e2`, and `ProjCore`
        // reduces `(inst).0 e1 x` directly to `f x`.
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let t_const = constant("T");
        let box_const = constant("Box");
        let fl_const = constant("FL");
        let t_to_t = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("t_to_t"),
        );
        // `Box.mk : (T -> T) -> T -> Box`
        let box_mk_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Constant {
                    name: name("Box"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("u"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("box"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("f"),
                    binder_type: ExprId::from_index(1).expect("t_to_t"),
                    body: ExprId::from_index(3).expect("inner"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(4).expect("box_mk_ty"),
        );
        // `FL.mk : (Box -> T -> T) -> FL`
        let fl_mk_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Box"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::from_index(1).expect("T"),
                    body: ExprId::from_index(1).expect("T"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("b"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("t_to_t"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Constant {
                    name: name("FL"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("coe"),
                    binder_type: ExprId::from_index(3).expect("box_to_t_to_t"),
                    body: ExprId::from_index(4).expect("FL"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(5).expect("fl_mk_ty"),
        );
        // `fl_inst_inner : FL := FL.mk (fun b : Box => b.0)`
        let fl_inst_inner_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("FL.mk"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("Box"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Projection {
                    structure_name: name("Box"),
                    index: 0,
                    expression: ExprId::from_index(2).expect("b"),
                },
                ExprNode::Lambda {
                    binder_name: name("b"),
                    binder_type: ExprId::from_index(1).expect("Box"),
                    body: ExprId::from_index(3).expect("proj"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(4).expect("lam"),
                },
            ],
            Vec::new(),
            ExprId::from_index(5).expect("apply"),
        );
        // `fl_inst : FL := fl_inst_inner` (2-layer Regular chain inside Projection!)
        let mk_box = |unused: ExprNode| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("Box.mk"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name("f"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("f"),
                    },
                    unused,
                    ExprNode::Apply {
                        function: ExprId::from_index(2).expect("app1"),
                        argument: ExprId::from_index(3).expect("u"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("box"),
            )
        };
        let field_argument = |unused: &str| ExprNode::Constant {
            name: name(unused),
            levels: crate::wire::SmallLevels::new(),
        };
        let box_factory_type = WireExpr::from_parts(
            vec![
                field_argument("T"),
                field_argument("Box"),
                ExprNode::Forall {
                    binder_name: name("u"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).unwrap(),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).unwrap(),
        );
        let factory_value = mk_box(ExprNode::Bound { index: 0 });
        let mut factory_nodes = factory_value.nodes().to_vec();
        let type_id = ExprId::from_index(factory_nodes.len()).unwrap();
        factory_nodes.push(field_argument("T"));
        let factory_root = ExprId::from_index(factory_nodes.len()).unwrap();
        factory_nodes.push(ExprNode::Lambda {
            binder_name: name("u"),
            binder_type: type_id,
            body: factory_value.root(),
            style: crate::wire::BinderStyle::Default,
        });
        let box_factory_value = WireExpr::from_parts(factory_nodes, Vec::new(), factory_root);
        let entries = vec![
            ConstantEntry::new(
                name("T"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("f"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_to_t,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("u1"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("u2"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("x"),
                ConstantDeclaration::header(
                    Vec::new(),
                    t_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Box"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("Box")],
                        vec![name("Box.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("Box.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    box_mk_ty,
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("Box"), 0, 0, 2),
                ),
            ),
            ConstantEntry::new(
                name("FL"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("FL")],
                        vec![name("FL.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("FL.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    fl_mk_ty,
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("FL"), 0, 0, 1),
                ),
            ),
            ConstantEntry::new(
                name("fl_inst_inner"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    fl_const.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        fl_inst_inner_body,
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("fl_inst"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    fl_const,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        constant("fl_inst_inner"),
                        ReducibilityHint::Regular(2),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("e1"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    box_const.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        mk_box(field_argument("u1")),
                        ReducibilityHint::Regular(3),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("e2"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    box_const,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        mk_box(field_argument("u2")),
                        ReducibilityHint::Regular(3),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("mkBox"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    box_factory_type,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        box_factory_value,
                        ReducibilityHint::Regular(3),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let applied_proj = |e_name: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("fl_inst"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Projection {
                        structure_name: name("FL"),
                        index: 0,
                        expression: ExprId::ZERO,
                    },
                    ExprNode::Constant {
                        name: name(e_name),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(1).expect("proj"),
                        argument: ExprId::from_index(2).expect("e"),
                    },
                    ExprNode::Constant {
                        name: name("x"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(3).expect("app1"),
                        argument: ExprId::from_index(4).expect("x"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(5).expect("app2"),
            )
        };
        let left = applied_proj("e1");
        let right = applied_proj("e2");
        let mut cancelled = || false;
        let mut probe = Probe {
            budget: InferenceBudget::unlimited(),
            steps: 0,
            polls: 0,
            cancelled: &mut cancelled,
            stop: None,
            root_left: &left,
            root_right: &right,
            root_context: &context,
            reserved: None,
            unreserved_nested: Vec::new(),
            next: 0,
            constant_lookup: &mut crate::environment::ConstantLookupCache::default(),
            incongruent: PairSet::default(),
            proven: PairSet::default(),
            equiv: &mut EquivManager::new(
                InferenceBudget::unlimited().max_proof_conversion_memo_nodes,
            ),
            disproven: PairSet::default(),
            answers: PairAnswers::default(),
            caches: &mut ProofConvCaches::default(),
            local_infer_refused: InferredTypes::default(),
            opened: OpenedLocals::default(),
        };
        assert!(
            probe
                .run(&left, &right, &context, true)
                .expect("applied projection reduction must succeed")
        );
        assert!(
            probe.incongruent.current.buckets.is_empty(),
            "applied projection must not push speculative congruence comparing e1 ≟ e2"
        );

        let bare_proj = |argument: &str, field| {
            WireExpr::from_parts(
                vec![
                    field_argument("mkBox"),
                    field_argument(argument),
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).unwrap(),
                    },
                    ExprNode::Projection {
                        structure_name: name("Box"),
                        index: field,
                        expression: ExprId::from_index(2).unwrap(),
                    },
                ],
                Vec::new(),
                ExprId::from_index(3).unwrap(),
            )
        };
        assert!(
            probe
                .run(&bare_proj("u1", 0), &bare_proj("u2", 0), &context, true)
                .expect("a shared field must compare equal")
        );
        assert!(
            probe.incongruent.current.buckets.is_empty(),
            "bare projections should reduce their requested field before comparing arguments"
        );
        assert!(
            !probe
                .run(&bare_proj("u1", 1), &bare_proj("u2", 1), &context, true)
                .expect("a differing field must still compare unequal")
        );

        let direct = probe.spine_head(&left, &context).expect("applied spine");
        assert!(direct.is_projection);
        assert!(direct.unwrapped_projection.is_some());
        assert_eq!(
            direct.unwrapped_projection,
            probe.projected_structure(&left).unwrap()
        );

        // The lazy-delta search sees the projection through metadata, but
        // the K preflight must still require a direct projection spine.
        let mut nodes = left.nodes().to_vec();
        let root = ExprId::from_index(nodes.len()).expect("metadata root");
        nodes.push(ExprNode::Metadata {
            entries: Vec::new(),
            expression: left.root(),
        });
        let wrapped = WireExpr::from_parts(nodes, left.levels().to_vec(), root);
        let head = probe.spine_head(&wrapped, &context).expect("wrapped spine");
        assert!(head.is_projection);
        assert_eq!(head.unwrapped_projection, None);
        assert_eq!(probe.projected_structure(&wrapped).unwrap(), None);

        let reduce = |input, budget| {
            let context = InferenceContext::empty(context.constants().clone());
            let mut polls = 0;
            let outcome = crate::whnf::whnf_comparand_proj_core_of_with(
                input,
                left.root(),
                context.reduction(),
                budget,
                &mut || {
                    polls += 1;
                    false
                },
            );
            (outcome, polls)
        };
        let piece = probe
            .comparison_subterm(&left, left.root())
            .expect("compacted projection");
        assert_eq!(piece.root(), left.root());
        let borrowed = crate::whnf::WhnfInput::Borrowed(&piece);
        let (reference, reference_polls) = reduce(borrowed, probe.budget.whnf);
        let (copied, copied_polls) = reduce(piece.as_whnf_input(), probe.budget.whnf);
        assert_eq!(copied, reference);
        assert!(
            copied_polls < reference_polls,
            "the duplicate copy must be skipped"
        );

        probe.budget.whnf.materialization = TermBudget::new(1, u64::MAX);
        let piece = probe
            .comparison_subterm(&left, left.root())
            .expect("the separate proof materialization budget still allows the copy");
        let input = piece.as_whnf_input();
        assert!(matches!(input, crate::whnf::WhnfInput::Borrowed(_)));
        let (outcome, _) = reduce(input, probe.budget.whnf);
        assert!(matches!(
            outcome,
            crate::whnf::WhnfCoreOutcome::Inconclusive(WhnfStop::Materialization { .. })
        ));
    }

    #[test]
    fn proj_core_preserves_exposed_k_recursor_beneath_projection() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety,
            ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
            EnvironmentOutcome, InductiveDeclaration, RecursorDeclaration, RecursorRule,
            ReducibilityHint,
        };
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::ZERO,
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        // `A : Type`, `a : A`, `P : Prop`, `p1 p2 : P`.
        // `Wrap : Type` with constructor `Wrap.mk : A -> Wrap`.
        // `EqA : A -> A -> Prop` (K-like inductive with 1 param, 1 index, ctor `EqA.refl : EqA a a`),
        // with K-recursor `EqA.rec : (x : A) -> (m : A -> Type) -> m x -> (y : A) -> EqA x y -> m y`.
        // `id_def : A -> A := fun z => z` so `EqA a (id_def a)` requires conversion (or proof-differing
        // `f p1` vs `f p2` where `f : P -> A := fun _ => a`, so `EqA (f p1) (f p2)` only passes the
        // KR-317 gate via typed proof irrelevance, NEVER via untyped `whnf`!).
        // `castWrap : EqA (f p1) (f p2) -> Wrap := fun h => EqA.rec (f p1) (fun _ => Wrap) (Wrap.mk a) (f p2) h`.
        // Compare `(castWrap h).0 ≟ a` where `h : EqA (f p1) (f p2)` is a free axiom:
        // `DeltaMode::ProjCore` unfolds `castWrap h` to the stuck K-recursor `EqA.rec ... h`
        // beneath `.0` and MUST preserve it so `nested_k_reduction` fires on the next step!
        let p_const = constant("P");
        let a_const = constant("A");
        let wrap_const = constant("Wrap");
        let f_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("P"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("p"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("A"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("f_ty"),
        );
        let wrap_mk_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("Wrap"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("Wrap"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("wrap_mk_ty"),
        );
        // `EqA : A -> A -> Prop`
        let eqa_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Sort {
                    level: crate::wire::LevelId::ZERO,
                },
                ExprNode::Forall {
                    binder_name: name("y"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("Prop"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("inner"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(3).expect("eqa_ty"),
        );
        // `EqA.refl : (x : A) -> EqA x x`
        let eqa_refl_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("EqA"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("EqA"),
                    argument: ExprId::from_index(2).expect("x"),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(3).expect("EqA x"),
                    argument: ExprId::from_index(2).expect("x"),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(4).expect("EqA x x"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(5).expect("refl_ty"),
        );
        // `EqA.rec : (x : A) -> (m : A -> Type) -> m x -> (y : A) -> EqA x y -> m y`
        let eqa_rec_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Sort {
                    level: crate::wire::LevelId::from_index(1).expect("1"),
                },
                // 2: A -> Type
                ExprNode::Forall {
                    binder_name: name("_"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("Type"),
                    style: crate::wire::BinderStyle::Default,
                },
                // 3: m x (under x=bvar1, m=bvar0)
                ExprNode::Bound { index: 0 },
                ExprNode::Bound { index: 1 },
                ExprNode::Apply {
                    function: ExprId::from_index(3).expect("m"),
                    argument: ExprId::from_index(4).expect("x"),
                },
                // 6: EqA x y (under x=bvar3, m=bvar2, minor=bvar1, y=bvar0)
                ExprNode::Constant {
                    name: name("EqA"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 3 },
                ExprNode::Apply {
                    function: ExprId::from_index(6).expect("EqA"),
                    argument: ExprId::from_index(7).expect("x"),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(8).expect("EqA x"),
                    argument: ExprId::from_index(3).expect("y=bvar0"),
                },
                // 10: m y (under x=bvar4, m=bvar3, minor=bvar2, y=bvar1, h=bvar0)
                ExprNode::Apply {
                    function: ExprId::from_index(7).expect("m=bvar3"),
                    argument: ExprId::from_index(4).expect("y=bvar1"),
                },
                // 11: EqA x y -> m y
                ExprNode::Forall {
                    binder_name: name("h"),
                    binder_type: ExprId::from_index(9).expect("EqA x y"),
                    body: ExprId::from_index(10).expect("m y"),
                    style: crate::wire::BinderStyle::Default,
                },
                // 12: (y : A) -> EqA x y -> m y
                ExprNode::Forall {
                    binder_name: name("y"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(11).expect("for_h"),
                    style: crate::wire::BinderStyle::Default,
                },
                // 13: m x -> (y : A) -> EqA x y -> m y
                ExprNode::Forall {
                    binder_name: name("minor"),
                    binder_type: ExprId::from_index(5).expect("m x"),
                    body: ExprId::from_index(12).expect("for_y"),
                    style: crate::wire::BinderStyle::Default,
                },
                // 14: (m : A -> Type) -> ...
                ExprNode::Forall {
                    binder_name: name("m"),
                    binder_type: ExprId::from_index(2).expect("A->Type"),
                    body: ExprId::from_index(13).expect("for_minor"),
                    style: crate::wire::BinderStyle::Default,
                },
                // 15: (x : A) -> ...
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(14).expect("for_m"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::from_index(15).expect("rec_ty"),
        );
        // Rule rhs for `EqA.refl`: `fun x m minor => minor` (0 fields, params=1, motives=1, minors=1)
        let eqa_rec_rule_rhs = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: name("minor"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("minor"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Lambda {
                    binder_name: name("m"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("lam_minor"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Lambda {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(3).expect("lam_m"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(4).expect("rhs"),
        );
        // `h : EqA (f p1) (f p2)`
        let h_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("EqA"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("f"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("p1"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("f"),
                    argument: ExprId::from_index(2).expect("p1"),
                },
                ExprNode::Constant {
                    name: name("p2"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("f"),
                    argument: ExprId::from_index(4).expect("p2"),
                },
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(3).expect("f p1"),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(6).expect("EqA (f p1)"),
                    argument: ExprId::from_index(5).expect("f p2"),
                },
            ],
            Vec::new(),
            ExprId::from_index(7).expect("h_ty"),
        );
        // `castWrap : Wrap := EqA.rec (f p1) (fun _ : A => Wrap) (Wrap.mk a) (f p2) h`
        let cast_wrap_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("EqA.rec"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("f"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("p1"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("f"),
                    argument: ExprId::from_index(2).expect("p1"),
                },
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(3).expect("f p1"),
                },
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("Wrap"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("_"),
                    binder_type: ExprId::from_index(5).expect("A"),
                    body: ExprId::from_index(6).expect("Wrap"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Apply {
                    function: ExprId::from_index(4).expect("app1"),
                    argument: ExprId::from_index(7).expect("motive"),
                },
                ExprNode::Constant {
                    name: name("Wrap.mk"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("a"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(9).expect("Wrap.mk"),
                    argument: ExprId::from_index(10).expect("a"),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(8).expect("app2"),
                    argument: ExprId::from_index(11).expect("minor"),
                },
                ExprNode::Constant {
                    name: name("p2"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("f"),
                    argument: ExprId::from_index(13).expect("p2"),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(12).expect("app3"),
                    argument: ExprId::from_index(14).expect("f p2"),
                },
                ExprNode::Constant {
                    name: name("h"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(15).expect("app4"),
                    argument: ExprId::from_index(16).expect("h"),
                },
            ],
            Vec::new(),
            ExprId::from_index(17).expect("cast_wrap_body"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("P"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_prop,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p1"),
                ConstantDeclaration::header(
                    Vec::new(),
                    p_const.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p2"),
                ConstantDeclaration::header(
                    Vec::new(),
                    p_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("A"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("a"),
                ConstantDeclaration::header(
                    Vec::new(),
                    a_const,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("f"),
                ConstantDeclaration::header(
                    Vec::new(),
                    f_ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Wrap"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("Wrap")],
                        vec![name("Wrap.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("Wrap.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    wrap_mk_ty,
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("Wrap"), 0, 0, 1),
                ),
            ),
            ConstantEntry::new(
                name("EqA"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    eqa_ty,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        1,
                        1,
                        vec![name("EqA")],
                        vec![name("EqA.refl")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("EqA.refl"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    eqa_refl_ty,
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("EqA"), 0, 1, 0),
                ),
            ),
            ConstantEntry::new(
                name("EqA.rec"),
                ConstantDeclaration::recursor(
                    Vec::new(),
                    eqa_rec_ty,
                    ConstantSafety::Safe,
                    RecursorDeclaration::new(
                        vec![name("EqA")],
                        1,
                        1,
                        1,
                        1,
                        vec![RecursorRule::new(name("EqA.refl"), 0, eqa_rec_rule_rhs)],
                        true,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("h"),
                ConstantDeclaration::header(
                    Vec::new(),
                    h_ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("castWrap"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    wrap_const,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        cast_wrap_body.clone(),
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let proj_cast = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("castWrap"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Projection {
                    structure_name: name("Wrap"),
                    index: 0,
                    expression: ExprId::ZERO,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("proj"),
        );
        let outcome = proof_conversion_with(
            &proj_cast,
            &constant("a"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                outcome,
                ProofConversionOutcome::Complete { equal: true, .. }
            ),
            "ProjCore must preserve exposed K-recursor beneath projection for typed KR-317: {outcome:?}"
        );

        // Exercise the syntactic preflight separately from the well-typed
        // reduction above. The full descent is longer than the speculative
        // search, and the same projection path without a K head is refused.
        let wrap_tower = |body: &WireExpr| {
            let mut nodes = body.nodes().to_vec();
            let mut root = body.root();
            for _ in 0..(SPECULATIVE_K_DEPTH + 2) {
                root = push_node(
                    &mut nodes,
                    ExprNode::Projection {
                        structure_name: name("Wrap"),
                        index: 0,
                        expression: root,
                    },
                )
                .expect("projection");
            }
            WireExpr::from_parts(nodes, body.levels().to_vec(), root)
        };
        let deep_cast = wrap_tower(&cast_wrap_body);
        let no_cast = wrap_tower(&constant("a"));
        let mut probe = Probe {
            budget: InferenceBudget::unlimited(),
            steps: 0,
            polls: 0,
            cancelled: &mut || false,
            stop: None,
            root_left: &deep_cast,
            root_right: &no_cast,
            root_context: &context,
            reserved: None,
            unreserved_nested: Vec::new(),
            next: 0,
            constant_lookup: &mut crate::environment::ConstantLookupCache::default(),
            incongruent: PairSet::default(),
            proven: PairSet::default(),
            equiv: &mut EquivManager::new(
                InferenceBudget::unlimited().max_proof_conversion_memo_nodes,
            ),
            disproven: PairSet::default(),
            answers: PairAnswers::default(),
            caches: &mut ProofConvCaches::default(),
            local_infer_refused: InferredTypes::default(),
            opened: OpenedLocals::default(),
        };
        let structure = |term: &WireExpr| match term.node(term.root()) {
            Some(ExprNode::Projection { expression, .. }) => *expression,
            _ => panic!("projection tower"),
        };
        assert_eq!(
            probe
                .projection_k_depth(&deep_cast, structure(&deep_cast), &context)
                .expect("preflight finds the K head"),
            Some(SPECULATIVE_K_DEPTH + 2)
        );
        assert_eq!(
            probe
                .projection_k_depth(&no_cast, structure(&no_cast), &context)
                .expect("preflight completes"),
            None
        );
        probe.steps = 0;
        probe.budget.max_steps = SPECULATIVE_K_DEPTH as u64;
        let stop = probe
            .projection_k_depth(&deep_cast, structure(&deep_cast), &context)
            .expect_err("preflight must stop at the configured step bound");
        assert!(matches!(
            *stop,
            InferenceOutcome::Inconclusive(InferenceStop::Resource {
                phase: InferencePhase::DomainComparison,
                limit: InferenceLimit::Steps,
                ..
            })
        ));
    }

    #[test]
    fn nested_constructor_tower_fails_outer_regular_attempt_in_linear_steps_without_retry() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety,
            ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
            EnvironmentOutcome, InductiveDeclaration, ReducibilityHint,
        };
        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::ZERO,
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let arrow = |dom: &str, cod: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(dom),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(cod),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Forall {
                        binder_name: name("x"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(1).expect("cod"),
                        style: crate::wire::BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("forall"),
            )
        };
        let wrap_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Box"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("c"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("_"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("c"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("lambda"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("Box"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("Box")],
                        vec![name("Box.mk")],
                        0,
                        true,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("Box.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    arrow("Box", "Box"),
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("Box"), 0, 0, 1),
                ),
            ),
            ConstantEntry::new(
                name("baseA"),
                ConstantDeclaration::header(
                    Vec::new(),
                    constant("Box"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("baseB"),
                ConstantDeclaration::header(
                    Vec::new(),
                    constant("Box"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("c"),
                ConstantDeclaration::header(
                    Vec::new(),
                    constant("Box"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("wrap"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    arrow("Box", "Box"),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        wrap_body,
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            // Soundness controls: unit-like 0-field structure & Prop inductive.
            ConstantEntry::new(
                name("Unit0"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("Unit0")],
                        vec![name("Unit0.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("Unit0.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    constant("Unit0"),
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("Unit0"), 0, 0, 0),
                ),
            ),
            ConstantEntry::new(
                name("toUnit"),
                ConstantDeclaration::header(
                    Vec::new(),
                    arrow("Box", "Unit0"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("PropBox"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_prop,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("PropBox")],
                        vec![name("PropBox.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("PropBox.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    arrow("Box", "PropBox"),
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("PropBox"), 0, 0, 1),
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);

        let build_wrapped_tower = |leaf: &str, depth: usize| {
            let mut nodes = vec![
                ExprNode::Constant {
                    name: name("Box.mk"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(leaf),
                    levels: crate::wire::SmallLevels::new(),
                },
            ];
            let ctor_id = ExprId::ZERO;
            let mut cur = ExprId::from_index(1).expect("leaf");
            for _ in 0..depth {
                let next = ExprId::from_index(nodes.len()).expect("apply");
                nodes.push(ExprNode::Apply {
                    function: ctor_id,
                    argument: cur,
                });
                cur = next;
            }
            let wrap_id = ExprId::from_index(nodes.len()).expect("wrap");
            nodes.push(ExprNode::Constant {
                name: name("wrap"),
                levels: crate::wire::SmallLevels::new(),
            });
            let root = ExprId::from_index(nodes.len()).expect("wrap app");
            nodes.push(ExprNode::Apply {
                function: wrap_id,
                argument: cur,
            });
            WireExpr::from_parts(nodes, Vec::new(), root)
        };

        let left = build_wrapped_tower("baseA", 16);
        let right = build_wrapped_tower("baseB", 16);
        let mut cancelled = || false;
        let mut probe = Probe {
            budget: InferenceBudget::unlimited(),
            steps: 0,
            polls: 0,
            cancelled: &mut cancelled,
            stop: None,
            root_left: &left,
            root_right: &right,
            root_context: &context,
            reserved: None,
            unreserved_nested: Vec::new(),
            next: 0,
            constant_lookup: &mut crate::environment::ConstantLookupCache::default(),
            incongruent: PairSet::default(),
            proven: PairSet::default(),
            equiv: &mut EquivManager::new(
                InferenceBudget::unlimited().max_proof_conversion_memo_nodes,
            ),
            disproven: PairSet::default(),
            answers: PairAnswers::default(),
            caches: &mut ProofConvCaches::default(),
            local_infer_refused: InferredTypes::default(),
            opened: OpenedLocals::default(),
        };
        assert!(
            probe
                .run(&left, &right, &context, true)
                .expect("outer Regular delta must unfold and succeed")
        );
        let incongruent_entries: usize = probe
            .incongruent
            .current
            .buckets
            .values()
            .map(SmallBucket::len)
            .sum();
        assert_eq!(
            incongruent_entries, 1,
            "only the outer Regular delta `wrap` may record an incongruent attempt; Box.mk towers must decompose directly without Work::Attempt"
        );
        assert!(
            probe.steps < 1_000,
            "depth-16 constructor tower must fail outer attempt in O(depth) steps, got {}",
            probe.steps
        );

        let app1 = |f: &str, arg: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(arg),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("arg"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("app"),
            )
        };
        assert!(matches!(
            proof_conversion_with(
                &app1("toUnit", "baseA"),
                &app1("toUnit", "baseB"),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));
        assert!(matches!(
            proof_conversion_with(
                &app1("PropBox.mk", "baseA"),
                &app1("PropBox.mk", "baseB"),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));
    }

    #[test]
    fn equiv_manager_closes_congruence_transitivity_and_exponential_abbrev_dag() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        use crate::wire::{BinderStyle, LevelId, LevelNode, MetadataValue};

        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::from_index(1).expect("level 1"),
            }],
            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        );
        let t_const = constant("T");
        let arrow = |arity: usize| {
            let mut nodes = vec![ExprNode::Constant {
                name: name("T"),
                levels: crate::wire::SmallLevels::new(),
            }];
            let mut cur = ExprId::ZERO;
            for i in 0..arity {
                let next = ExprId::from_index(nodes.len()).expect("forall");
                nodes.push(ExprNode::Forall {
                    binder_name: name(&format!("x{i}")),
                    binder_type: ExprId::ZERO,
                    body: cur,
                    style: BinderStyle::Default,
                });
                cur = next;
            }
            WireExpr::from_parts(nodes, Vec::new(), cur)
        };
        let t_to_t = arrow(1);
        let t_to_t_to_t = arrow(2);
        let quad_type = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("p"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("a3"),
                    binder_type: ExprId::from_index(1).expect("fn type"),
                    body: ExprId::ZERO,
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("a2"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("f2"),
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("a1"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(3).expect("f3"),
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("a0"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(4).expect("f4"),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(5).expect("quad type"),
        );

        let axiom_entry = |sym: &str, ty: WireExpr| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::header(
                    Vec::new(),
                    ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            )
        };
        let def_entry = |sym: &str, ty: WireExpr, body: WireExpr, hint: ReducibilityHint| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::definition(
                    Vec::new(),
                    ty,
                    ConstantSafety::Safe,
                    DefinitionBody::new(body, hint, DefinitionSafety::Safe, Vec::new()),
                ),
            )
        };

        let mut entries = vec![
            axiom_entry("T", sort_type),
            axiom_entry("base", t_const.clone()),
            axiom_entry("pair", t_to_t_to_t),
            axiom_entry("quad", quad_type),
            // mid := base (Regular 1), a := mid (Regular 2), b := base (Regular 1)
            // Establishing (a ≡ mid) and (mid ≡ b) requires transitivity for (a ≡ b).
            def_entry(
                "mid",
                t_const.clone(),
                constant("base"),
                ReducibilityHint::Regular(1),
            ),
            def_entry(
                "a",
                t_const.clone(),
                constant("mid"),
                ReducibilityHint::Regular(2),
            ),
            def_entry("b", t_const, constant("base"), ReducibilityHint::Regular(1)),
        ];

        // dup_0 := fun x : T => x
        let dup0_body = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("bvar"),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("lam"),
        );
        entries.push(def_entry(
            "dup0",
            t_to_t.clone(),
            dup0_body,
            ReducibilityHint::Abbrev,
        ));

        // dup_{k+1} := fun x : T => pair (dup_k (tag_k x)) (dup_k x)
        // All `dup_k` are Abbrev, so without congruence closure over `a ≡ b`
        // comparing `dup13 a` against `dup13 b` unfolds into 2^13 = 8192
        // distinct subterms (every subset of `tag_k` prefixes is unique).
        const DEPTH: usize = 13;
        for k in 0..DEPTH {
            let tag_name = format!("tag{k}");
            let prev_name = format!("dup{k}");
            let cur_name = format!("dup{}", k + 1);
            entries.push(axiom_entry(&tag_name, t_to_t.clone()));
            let body = WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("T"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name("pair"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(&prev_name),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(&tag_name),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Bound { index: 0 },
                    // 5: tag_k #0
                    ExprNode::Apply {
                        function: ExprId::from_index(3).expect("tag"),
                        argument: ExprId::from_index(4).expect("bvar"),
                    },
                    // 6: dup_k (tag_k #0)
                    ExprNode::Apply {
                        function: ExprId::from_index(2).expect("prev"),
                        argument: ExprId::from_index(5).expect("tag app"),
                    },
                    // 7: dup_k #0
                    ExprNode::Apply {
                        function: ExprId::from_index(2).expect("prev"),
                        argument: ExprId::from_index(4).expect("bvar"),
                    },
                    // 8: pair (dup_k (tag_k #0))
                    ExprNode::Apply {
                        function: ExprId::from_index(1).expect("pair"),
                        argument: ExprId::from_index(6).expect("lhs"),
                    },
                    // 9: pair (dup_k (tag_k #0)) (dup_k #0)
                    ExprNode::Apply {
                        function: ExprId::from_index(8).expect("pair lhs"),
                        argument: ExprId::from_index(7).expect("rhs"),
                    },
                    // 10: fun x : T => ...
                    ExprNode::Lambda {
                        binder_name: name("x"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(9).expect("body"),
                        style: BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(10).expect("lam"),
            );
            entries.push(def_entry(
                &cur_name,
                t_to_t.clone(),
                body,
                ReducibilityHint::Abbrev,
            ));
        }

        let constants = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);

        let top_dup = format!("dup{DEPTH}");
        // Build `quad arg0 arg1 (dup13 leaf) (fun p : T => Projection(Box, 0, pair #0 (dup13 leaf)))`
        // On the right side, wrap with Metadata, rename binder to `q`, and change BinderStyle to Implicit
        // so raw `WireExpr::PartialEq` cannot match.
        let build_quad = |arg0: &str, arg1: &str, leaf: &str, decorated: bool| {
            let mut nodes = vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("quad"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(arg0),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(arg1),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(&top_dup),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(leaf),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("pair"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Bound { index: 0 },
            ];
            let dup_leaf = ExprId::from_index(nodes.len()).expect("dup leaf");
            nodes.push(ExprNode::Apply {
                function: ExprId::from_index(4).expect("dup"),
                argument: ExprId::from_index(5).expect("leaf"),
            });
            let dup_leaf_maybe_meta = if decorated {
                let m = ExprId::from_index(nodes.len()).expect("mdata");
                nodes.push(ExprNode::Metadata {
                    entries: vec![(name("tag"), MetadataValue::Bool(true))],
                    expression: dup_leaf,
                });
                m
            } else {
                dup_leaf
            };
            let pair_bvar = ExprId::from_index(nodes.len()).expect("pair #0");
            nodes.push(ExprNode::Apply {
                function: ExprId::from_index(6).expect("pair"),
                argument: ExprId::from_index(7).expect("bvar"),
            });
            let pair_both = ExprId::from_index(nodes.len()).expect("pair both");
            nodes.push(ExprNode::Apply {
                function: pair_bvar,
                argument: dup_leaf_maybe_meta,
            });
            let proj = ExprId::from_index(nodes.len()).expect("proj");
            nodes.push(ExprNode::Projection {
                structure_name: name("Box"),
                index: 0,
                expression: pair_both,
            });
            let lam = ExprId::from_index(nodes.len()).expect("lam");
            nodes.push(ExprNode::Lambda {
                binder_name: name(if decorated { "q" } else { "p" }),
                binder_type: ExprId::ZERO,
                body: proj,
                style: if decorated {
                    BinderStyle::Implicit
                } else {
                    BinderStyle::Default
                },
            });
            let arg3 = if decorated {
                let m = ExprId::from_index(nodes.len()).expect("lam mdata");
                nodes.push(ExprNode::Metadata {
                    entries: vec![(name("outer"), MetadataValue::Bool(false))],
                    expression: lam,
                });
                m
            } else {
                lam
            };
            let q0 = ExprId::from_index(nodes.len()).expect("q0");
            nodes.push(ExprNode::Apply {
                function: ExprId::from_index(1).expect("quad"),
                argument: ExprId::from_index(2).expect("arg0"),
            });
            let q1 = ExprId::from_index(nodes.len()).expect("q1");
            nodes.push(ExprNode::Apply {
                function: q0,
                argument: ExprId::from_index(3).expect("arg1"),
            });
            let q2 = ExprId::from_index(nodes.len()).expect("q2");
            nodes.push(ExprNode::Apply {
                function: q1,
                argument: dup_leaf,
            });
            let q3 = ExprId::from_index(nodes.len()).expect("q3");
            nodes.push(ExprNode::Apply {
                function: q2,
                argument: arg3,
            });
            WireExpr::from_parts(nodes, Vec::new(), q3)
        };

        // arg0 proves `a ≡ mid`, arg1 proves `mid ≡ b`, so transitivity yields `a ≡ b`.
        // arg2 (`dup13 a` vs `dup13 b`) and arg3 (decorated lambda + projection over `dup13`)
        // must both close in O(1) via EquivManager without unfolding `dup13`.
        let left = build_quad("a", "mid", "a", false);
        let right = build_quad("mid", "b", "b", true);
        let tight_budget = InferenceBudget {
            max_steps: 500,
            ..InferenceBudget::unlimited()
        };
        let outcome = proof_conversion_with(
            &left,
            &right,
            &context,
            InferenceMode::InferOnly,
            tight_budget,
            &mut || false,
        );
        assert!(
            matches!(
                outcome,
                ProofConversionOutcome::Complete { equal: true, .. }
            ),
            "congruent transitive Abbrev DAG must convert within 500 steps, got {outcome:?}"
        );
    }

    #[test]
    fn equiv_manager_preserves_soundness_on_distinct_terms_loose_bvars_levels_and_limits() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        use crate::wire::{BinderStyle, LevelId, LevelNode};

        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::from_index(1).expect("level 1"),
            }],
            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        );
        let t_const = constant("T");
        let t_to_t = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("t->t"),
        );
        let t_to_t_to_t = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("T"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("y"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("x"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("inner"),
                    style: BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("t->t->t"),
        );

        let axiom_entry = |sym: &str, ty: WireExpr| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::header(
                    Vec::new(),
                    ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            )
        };
        let def_entry = |sym: &str, ty: WireExpr, body: WireExpr, hint: ReducibilityHint| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::definition(
                    Vec::new(),
                    ty,
                    ConstantSafety::Safe,
                    DefinitionBody::new(body, hint, DefinitionSafety::Safe, Vec::new()),
                ),
            )
        };

        let entries = vec![
            axiom_entry("T", sort_type),
            axiom_entry("base", t_const.clone()),
            axiom_entry("other", t_const.clone()),
            def_entry(
                "a",
                t_const.clone(),
                constant("base"),
                ReducibilityHint::Regular(1),
            ),
            def_entry("b", t_const, constant("base"), ReducibilityHint::Regular(1)),
            axiom_entry("f", t_to_t),
            axiom_entry("pair", t_to_t_to_t),
        ];
        let constants = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);

        let app1 = |f: &str, x: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(x),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("arg"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("app"),
            )
        };
        let pair2 = |x: &str, y: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("pair"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(x),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(y),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("x"),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(3).expect("px"),
                        argument: ExprId::from_index(2).expect("y"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("pair"),
            )
        };

        // 1. Distinct terms must remain unequal even after `a ≡ b` merges.
        let distinct = proof_conversion_with(
            &pair2("a", "a"),
            &pair2("b", "other"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(matches!(
            distinct,
            ProofConversionOutcome::Complete { equal: false, .. }
        ));

        // 2. Loose bound variables must NEVER be merged by EquivManager, and swapped binders
        // must remain unequal.
        let mut mgr = EquivManager::new(1024);
        let mut no_cancel = || false;
        let bvar0 =
            WireExpr::from_parts(vec![ExprNode::Bound { index: 0 }], Vec::new(), ExprId::ZERO);
        let bvar1 =
            WireExpr::from_parts(vec![ExprNode::Bound { index: 1 }], Vec::new(), ExprId::ZERO);
        mgr.add_equiv(&bvar0, &bvar1, &mut no_cancel);
        assert!(
            !mgr.has_merges(),
            "open terms with loose de Bruijn indices must never be merged"
        );
        mgr.add_equiv(&constant("a"), &constant("b"), &mut no_cancel);
        assert!(mgr.has_merges());

        let lam_pair = |first: u32, second: u32| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("T"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name("pair"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Bound { index: first },
                    ExprNode::Bound { index: second },
                    ExprNode::Apply {
                        function: ExprId::from_index(1).expect("pair"),
                        argument: ExprId::from_index(2).expect("first"),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(4).expect("pf"),
                        argument: ExprId::from_index(3).expect("second"),
                    },
                    ExprNode::Lambda {
                        binder_name: name("y"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(5).expect("body"),
                        style: BinderStyle::Default,
                    },
                    ExprNode::Lambda {
                        binder_name: name("x"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(6).expect("inner"),
                        style: BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(7).expect("outer"),
            )
        };
        let swapped = proof_conversion_with(
            &lam_pair(0, 1),
            &lam_pair(1, 0),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(matches!(
            swapped,
            ProofConversionOutcome::Complete { equal: false, .. }
        ));

        // 3. Differing universe levels, projection fields/structs, and Let non_dependent flags
        // must never be equated by EquivManager.
        let sort_u = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Parameter(name("u"))],
            ExprId::ZERO,
        );
        let sort_v = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Parameter(name("v"))],
            ExprId::ZERO,
        );
        let id_u = mgr.intern_expr(&sort_u, &mut no_cancel).expect("sort_u");
        let id_v = mgr.intern_expr(&sort_v, &mut no_cancel).expect("sort_v");
        assert!(
            !mgr.is_equiv_ids(id_u, id_v, &mut || Ok(()))
                .expect("distinct levels")
        );

        let proj_term = |struct_name: &str, idx: u64, leaf: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(leaf),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Projection {
                        structure_name: name(struct_name),
                        index: idx,
                        expression: ExprId::ZERO,
                    },
                ],
                Vec::new(),
                ExprId::from_index(1).expect("proj"),
            )
        };
        let p_a0 = mgr
            .intern_expr(&proj_term("S1", 0, "a"), &mut no_cancel)
            .expect("p_a0");
        let p_b0 = mgr
            .intern_expr(&proj_term("S1", 0, "b"), &mut no_cancel)
            .expect("p_b0");
        let p_b1 = mgr
            .intern_expr(&proj_term("S1", 1, "b"), &mut no_cancel)
            .expect("p_b1");
        let p_s2 = mgr
            .intern_expr(&proj_term("S2", 0, "b"), &mut no_cancel)
            .expect("p_s2");
        assert!(
            mgr.is_equiv_ids(p_a0, p_b0, &mut || Ok(()))
                .expect("same proj")
        );
        assert!(
            !mgr.is_equiv_ids(p_a0, p_b1, &mut || Ok(()))
                .expect("diff index")
        );
        assert!(
            !mgr.is_equiv_ids(p_a0, p_s2, &mut || Ok(()))
                .expect("diff struct")
        );

        let let_term = |non_dependent: bool, leaf: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("T"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(leaf),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Bound { index: 0 },
                    ExprNode::Let {
                        declaration_name: name("x"),
                        type_: ExprId::ZERO,
                        value: ExprId::from_index(1).expect("val"),
                        body: ExprId::from_index(2).expect("body"),
                        non_dependent,
                    },
                ],
                Vec::new(),
                ExprId::from_index(3).expect("let"),
            )
        };
        let let_dep = mgr
            .intern_expr(&let_term(false, "a"), &mut no_cancel)
            .expect("let_dep");
        let let_nondep = mgr
            .intern_expr(&let_term(true, "b"), &mut no_cancel)
            .expect("let_nondep");
        assert!(
            !mgr.is_equiv_ids(let_dep, let_nondep, &mut || Ok(()))
                .expect("diff non_dependent")
        );

        // 4. Tiny / zero memo caps fall back cleanly without panicking or changing verdicts.
        for cap in [0, 4] {
            let outcome = proof_conversion_with(
                &app1("f", "a"),
                &app1("f", "b"),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget {
                    max_proof_conversion_memo_nodes: cap,
                    ..InferenceBudget::unlimited()
                },
                &mut || false,
            );
            assert!(
                matches!(
                    outcome,
                    ProofConversionOutcome::Complete { equal: true, .. }
                ),
                "cap {cap} must still convert cleanly: {outcome:?}"
            );
        }

        // 5. Cancellation during EquivManager lookup yields None without panicking.
        let mut cancel_now = || true;
        assert_eq!(mgr.intern_expr(&constant("a"), &mut cancel_now), None);

        // 6. Malformed cyclic / out-of-bounds WireExprs return None without panicking (FL-INV-07).
        let cyclic_expr = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: ExprId::ZERO,
                argument: ExprId::ZERO,
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        assert_eq!(mgr.intern_expr(&cyclic_expr, &mut no_cancel), None);

        let oob_expr = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: ExprId::from_index(99).expect("oob"),
                argument: ExprId::ZERO,
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        assert_eq!(mgr.intern_expr(&oob_expr, &mut no_cancel), None);

        let cyclic_level = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        );
        assert_eq!(mgr.intern_expr(&cyclic_level, &mut no_cancel), None);
    }

    #[test]
    fn large_let_local_values_do_not_charge_per_call_reservation_steps_and_prevent_capture() {
        let colliding = WireName::from_parts(vec![
            NamePart::Text("_fln_proof_conversion".into()),
            NamePart::Numeric {
                value: 0,
                overflowed: false,
            },
        ]);
        let binder = WireName::from_parts(vec![NamePart::Text("x".into())]);
        let let_name = WireName::from_parts(vec![NamePart::Text("big_let".into())]);
        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::ZERO,
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::ZERO,
        );
        // Build a large (10,000-node) let-bound value containing `_fln_proof_conversion.0`.
        let mut big_nodes = Vec::with_capacity(10_002);
        big_nodes.push(ExprNode::Free {
            name: colliding.clone(),
        });
        for i in 0..10_000 {
            let prev = ExprId::from_index(i).expect("prev");
            big_nodes.push(ExprNode::Apply {
                function: ExprId::ZERO,
                argument: prev,
            });
        }
        let big_root = ExprId::from_index(10_000).expect("big root");
        let big_val = WireExpr::from_parts(big_nodes, Vec::new(), big_root);

        let lam_id = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::ZERO,
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: binder.clone(),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("bvar"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lam"),
        );
        let lam_id_2 = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::ZERO,
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Lambda {
                    binder_name: WireName::from_parts(vec![NamePart::Text("y".into())]),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("bvar"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lam2"),
        );
        let lam_let_ref = WireExpr::from_parts(
            vec![
                ExprNode::Sort {
                    level: crate::wire::LevelId::ZERO,
                },
                ExprNode::Free {
                    name: let_name.clone(),
                },
                ExprNode::Lambda {
                    binder_name: binder,
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("let ref"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            vec![crate::wire::LevelNode::Zero],
            ExprId::from_index(2).expect("lam let"),
        );
        let constants = match crate::environment::ConstantEnvironment::build(
            Vec::new(),
            crate::environment::EnvironmentBudget::unlimited(),
        ) {
            crate::environment::EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("empty constant environment must build: {other:?}"),
        };
        let context = InferenceContext::new(
            vec![LocalDeclaration::definition(let_name, sort0, big_val)],
            Vec::new(),
            constants,
        )
        .expect("context must build");

        // Opening binders under a 10,000-node let value must take << 1,000 steps,
        // not re-walk all 10,000 nodes of `big_let`.
        let outcome = proof_conversion_with(
            &lam_id,
            &lam_id_2,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        match outcome {
            ProofConversionOutcome::Complete { equal: true, polls } => {
                assert!(
                    polls < 500,
                    "opening binders must not re-walk 10,000-node let value: polls={polls}"
                );
            }
            other => panic!("expected quick alpha equality, got {other:?}"),
        }

        // Capture safety against `_fln_proof_conversion.0` hidden inside `big_let`
        // must still hold without rescanning `big_let`.
        let capture = proof_conversion_with(
            &lam_let_ref,
            &lam_id,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        assert!(
            matches!(
                capture,
                ProofConversionOutcome::Complete { equal: false, .. }
            ),
            "let-value free-name collision must still prevent capture: {capture:?}"
        );
    }

    #[test]
    fn exact_constructor_compares_data_field_left_to_right_before_dependent_proof_field() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety,
            ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
            EnvironmentOutcome, InductiveDeclaration, ReducibilityHint,
        };

        let name =
            |text: &str| WireName::from_parts(vec![crate::wire::NamePart::Text(text.into())]);
        let sort_prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::from_index(1).expect("u1"),
            }],
            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        );
        let const_expr = |label: &str| {
            WireExpr::from_parts(
                vec![ExprNode::Constant {
                    name: name(label),
                    levels: crate::wire::SmallLevels::new(),
                }],
                Vec::new(),
                ExprId::ZERO,
            )
        };
        // `Pair.mk : A -> P -> Pair` (data field first, proof field second).
        let mk_type = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("A"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("P"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("Pair"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("prop"),
                    binder_type: ExprId::from_index(1).expect("P"),
                    body: ExprId::from_index(2).expect("Pair"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("val"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(3).expect("inner"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(4).expect("mk_type"),
        );
        let mut entries = vec![
            ConstantEntry::new(
                name("A"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("P"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_prop,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("a1"),
                ConstantDeclaration::header(
                    Vec::new(),
                    const_expr("A"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("a2"),
                ConstantDeclaration::header(
                    Vec::new(),
                    const_expr("A"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Pair"),
                ConstantDeclaration::inductive(
                    Vec::new(),
                    sort_type,
                    ConstantSafety::Safe,
                    InductiveDeclaration::new(
                        0,
                        0,
                        vec![name("Pair")],
                        vec![name("Pair.mk")],
                        0,
                        false,
                        false,
                    ),
                ),
            ),
            ConstantEntry::new(
                name("Pair.mk"),
                ConstantDeclaration::constructor(
                    Vec::new(),
                    mk_type,
                    ConstantSafety::Safe,
                    ConstructorDeclaration::new(name("Pair"), 0, 0, 2),
                ),
            ),
            ConstantEntry::new(
                name("p_leaf"),
                ConstantDeclaration::header(
                    Vec::new(),
                    const_expr("P"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
        ];
        // Build two 300-deep delta chains in `P`; checking the trailing proof
        // field first would spend >600 steps unfolding them before seeing `a1 ≠ a2`.
        let mut prev_l = "p_leaf".to_owned();
        let mut prev_r = "p_leaf".to_owned();
        for i in 1..=300u32 {
            let nl = format!("pl_{i}");
            let nr = format!("pr_{i}");
            entries.push(ConstantEntry::new(
                name(&nl),
                ConstantDeclaration::definition(
                    Vec::new(),
                    const_expr("P"),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        const_expr(&prev_l),
                        ReducibilityHint::Regular(i),
                        DefinitionSafety::Safe,
                        vec![name(&nl)],
                    ),
                ),
            ));
            entries.push(ConstantEntry::new(
                name(&nr),
                ConstantDeclaration::definition(
                    Vec::new(),
                    const_expr("P"),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        const_expr(&prev_r),
                        ReducibilityHint::Regular(i),
                        DefinitionSafety::Safe,
                        vec![name(&nr)],
                    ),
                ),
            ));
            prev_l = nl;
            prev_r = nr;
        }
        let constants = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);
        let mk_pair = |val: &str, prop: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("Pair.mk"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(val),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("val"),
                    },
                    ExprNode::Constant {
                        name: name(prop),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(2).expect("app1"),
                        argument: ExprId::from_index(3).expect("prop"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("pair"),
            )
        };
        let lhs = mk_pair("a1", &prev_l);
        let rhs = mk_pair("a2", &prev_r);
        let outcome = proof_conversion_with(
            &lhs,
            &rhs,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        match outcome {
            ProofConversionOutcome::Complete {
                equal: false,
                polls,
            } => {
                assert!(
                    polls < 100,
                    "Exact constructor must fail fast on mismatched data field `a1 ≠ a2` \
                     before unfolding trailing proof chains: polls={polls}"
                );
            }
            other => panic!("expected fast unequal verdict, got {other:?}"),
        }
    }

    #[test]
    fn persistent_equiv_manager_shares_congruence_and_isolates_proof_conversion_locals_across_calls()
     {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };

        let name = |s: &str| WireName::from_parts(vec![NamePart::Text(s.into())]);
        let sort0 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::ZERO,
            }],
            vec![crate::wire::LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort1 = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: crate::wire::LevelId::from_index(1).expect("level 1"),
            }],
            vec![
                crate::wire::LevelNode::Zero,
                crate::wire::LevelNode::Succ(crate::wire::LevelId::ZERO),
            ],
            ExprId::ZERO,
        );
        let arrow = |a: &str, b: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(a),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(b),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Forall {
                        binder_name: name("_"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(1).expect("codomain"),
                        style: crate::wire::BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("arrow"),
            )
        };
        let app_const = |f: &str, x: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(x),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("arg"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("app"),
            )
        };
        let deep_chain = |f: &str, leaf: &str, depth: usize| {
            let mut nodes = vec![
                ExprNode::Constant {
                    name: name(f),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(leaf),
                    levels: crate::wire::SmallLevels::new(),
                },
            ];
            let mut cur = ExprId::from_index(1).expect("leaf");
            for _ in 0..depth {
                let next = ExprId::from_index(nodes.len()).expect("node");
                nodes.push(ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: cur,
                });
                cur = next;
            }
            WireExpr::from_parts(nodes, Vec::new(), cur)
        };
        let axiom_entry = |sym: &str, ty: WireExpr| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::header(
                    Vec::new(),
                    ty,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            )
        };
        let def_entry = |sym: &str, ty: WireExpr, body: WireExpr, hint: ReducibilityHint| {
            ConstantEntry::new(
                name(sym),
                ConstantDeclaration::definition(
                    Vec::new(),
                    ty,
                    ConstantSafety::Safe,
                    DefinitionBody::new(body, hint, DefinitionSafety::Safe, Vec::new()),
                ),
            )
        };

        // `alias10` unfolds via a 10-step regular chain to `target`, while `wrap` is an axiom
        // `T -> T`. Once call 1 establishes `alias10 == target` in the shared `EquivManager`,
        // call 2 settles `wrap^20(alias10) == wrap^20(target)` immediately via congruence without
        // unfolding `alias10` again.
        let mut entries = vec![
            axiom_entry("T", sort1),
            axiom_entry("target", constant("T")),
            axiom_entry("wrap", arrow("T", "T")),
            axiom_entry("P", sort0.clone()),
            axiom_entry("p", constant("P")),
            axiom_entry("kp", arrow("P", "T")),
            axiom_entry("Q", sort0),
            axiom_entry("g", arrow("T", "T")),
            axiom_entry("h", arrow("T", "T")),
        ];
        for i in 1..=10_u32 {
            let prev = if i == 1 {
                "target".to_string()
            } else {
                format!("alias{}", i - 1)
            };
            entries.push(def_entry(
                &format!("alias{i}"),
                constant("T"),
                constant(&prev),
                ReducibilityHint::Regular(i),
            ));
        }
        let constants = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context =
            InferenceContext::new(Vec::new(), Vec::new(), constants).expect("context must build");

        let mut shared_equiv =
            EquivManager::new(InferenceBudget::unlimited().max_proof_conversion_memo_nodes);
        let mut next_local = 0_u64;

        // Call 1 establishes `alias10 == target` in `shared_equiv`.
        let first = proof_conversion_with_equiv(
            &constant("alias10"),
            &constant("target"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut shared_equiv,
            &mut next_local,
            &mut || false,
        );
        assert!(
            matches!(first, ProofConversionOutcome::Complete { equal: true, .. }),
            "alias10 must equal target: {first:?}"
        );

        // Call 2 compares `wrap^20(alias10)` vs `wrap^20(target)` using `shared_equiv` vs fresh.
        let deep_l = deep_chain("wrap", "alias10", 20);
        let deep_r = deep_chain("wrap", "target", 20);
        let shared_res = proof_conversion_with_equiv(
            &deep_l,
            &deep_r,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut shared_equiv,
            &mut next_local,
            &mut || false,
        );
        let fresh_res = proof_conversion_with(
            &deep_l,
            &deep_r,
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut || false,
        );
        let (
            ProofConversionOutcome::Complete {
                equal: true,
                polls: shared_polls,
            },
            ProofConversionOutcome::Complete {
                equal: true,
                polls: fresh_polls,
            },
        ) = (&shared_res, &fresh_res)
        else {
            panic!("both must succeed: shared={shared_res:?}, fresh={fresh_res:?}");
        };
        assert!(
            shared_polls < fresh_polls,
            "shared EquivManager must avoid re-unfolding alias10 across calls: shared={shared_polls}, fresh={fresh_polls}"
        );

        // Binder isolation across calls sharing `shared_equiv`:
        // Call A opens `fun x : P => kp x` vs `fun x : P => kp p` (P : Prop, p : P), which
        // establishes `_fln_proof_conversion.0 == p` by proof irrelevance and merges it into
        // `shared_equiv` while advancing `next_local`.
        // Call B then opens `fun x : T => wrap x` vs `fun x : T => wrap p` (and `g x` vs `h x`):
        // because `next_local` advances monotonically, Call B allocates a strictly fresher local
        // name so Call A's `_fln_proof_conversion.0 == p` merge cannot poison Call B!
        let lam_const = |dom: &str, body_fn: &str, body_arg: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(dom),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(body_fn),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(body_arg),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(1).expect("fn"),
                        argument: ExprId::from_index(2).expect("arg"),
                    },
                    ExprNode::Lambda {
                        binder_name: name("x"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(3).expect("app"),
                        style: crate::wire::BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("lam"),
            )
        };
        let lam_bvar_app = |dom: &str, f: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(dom),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(f),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Bound { index: 0 },
                    ExprNode::Apply {
                        function: ExprId::from_index(1).expect("fn"),
                        argument: ExprId::from_index(2).expect("bvar"),
                    },
                    ExprNode::Lambda {
                        binder_name: name("x"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(3).expect("app"),
                        style: crate::wire::BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("lam"),
            )
        };
        let before_next = next_local;
        let call_a = proof_conversion_with_equiv(
            &lam_bvar_app("P", "kp"),
            &lam_const("P", "kp", "p"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut shared_equiv,
            &mut next_local,
            &mut || false,
        );
        assert!(
            matches!(call_a, ProofConversionOutcome::Complete { equal: true, .. }),
            "proof-irrelevant binder call_a must succeed: {call_a:?}"
        );
        assert!(
            next_local > before_next,
            "opening a binder must advance monotonic next_local across calls"
        );
        let after_a = next_local;
        let call_b_poison_guard = proof_conversion_with_equiv(
            &lam_bvar_app("T", "wrap"),
            &lam_const("T", "wrap", "p"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut shared_equiv,
            &mut next_local,
            &mut || false,
        );
        assert!(
            matches!(
                call_b_poison_guard,
                ProofConversionOutcome::Complete { equal: false, .. }
            ),
            "monotonic next_local must prevent prior proof-irrelevant binder merge from poisoning a later non-Prop binder: {call_b_poison_guard:?}"
        );
        assert!(
            next_local > after_a,
            "second binder call must allocate a strictly fresher local id"
        );
        let after_b = next_local;
        let call_c = proof_conversion_with_equiv(
            &lam_bvar_app("T", "g"),
            &lam_bvar_app("T", "h"),
            &context,
            InferenceMode::InferOnly,
            InferenceBudget::unlimited(),
            &mut shared_equiv,
            &mut next_local,
            &mut || false,
        );
        assert!(
            matches!(
                call_c,
                ProofConversionOutcome::Complete { equal: false, .. }
            ),
            "distinct body heads must remain unequal under shared EquivManager: {call_c:?}"
        );
        assert!(
            next_local > after_b,
            "third binder call must allocate a strictly fresher local id"
        );
        // Also verify `add_equiv` ignores trivial alpha-equal pairs without error.
        let before_merges = shared_equiv.merges;
        shared_equiv.add_equiv(
            &app_const("g", "target"),
            &app_const("g", "target"),
            &mut || false,
        );
        assert_eq!(shared_equiv.merges, before_merges);
    }

    #[test]
    fn native_nat_offset_nat_reduce_and_string_expansion_stay_inside_probe() {
        use crate::environment::{
            ConstantDeclaration, ConstantEntry, ConstantKind, ConstantSafety, DefinitionBody,
            DefinitionSafety, EnvironmentBudget, EnvironmentOutcome, ReducibilityHint,
        };
        use crate::wire::{LevelId, LevelNode};

        // Multi-limb subtraction edge cases for Nat offset peeling.
        assert_eq!(sub_u64_limbs(&[5], 2), Some(vec![3]));
        assert_eq!(sub_u64_limbs(&[2], 2), Some(Vec::new()));
        assert_eq!(sub_u64_limbs(&[1], 2), None);
        assert_eq!(sub_u64_limbs(&[0, 1], 1), Some(vec![u64::MAX]));
        assert_eq!(sub_u64_limbs(&[0, 0, 1], 1), Some(vec![u64::MAX, u64::MAX]));
        assert_eq!(sub_u64_limbs(&[], 1), None);

        let name = |s: &str| {
            WireName::from_parts(s.split('.').map(|p| NamePart::Text(p.to_owned())).collect())
        };
        let sort_prop = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        );
        let sort_type = WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::from_index(1).expect("one"),
            }],
            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        );
        let c = |s: &str| {
            WireExpr::from_parts(
                vec![ExprNode::Constant {
                    name: name(s),
                    levels: crate::wire::SmallLevels::new(),
                }],
                Vec::new(),
                ExprId::ZERO,
            )
        };
        let arrow = |dom: &str, cod: &str| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name(dom),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Constant {
                        name: name(cod),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::Forall {
                        binder_name: name("_"),
                        binder_type: ExprId::ZERO,
                        body: ExprId::from_index(1).expect("cod"),
                        style: crate::wire::BinderStyle::Default,
                    },
                ],
                Vec::new(),
                ExprId::from_index(2).expect("arrow"),
            )
        };
        let nat_binop_ty = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Nat"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Forall {
                    binder_name: name("b"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::ZERO,
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Forall {
                    binder_name: name("a"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("inner"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(2).expect("binop"),
        );
        // Stub `Nat.add` body (Regular(1) returning 0) so only closed-pair
        // `try_reduce_nat` can equate `Nat.add 2 3` with `5` and `Nat.add 1 4`.
        let nat_add_stub = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Nat"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::NatLiteral {
                    limbs_le: crate::wire::SmallLimbs::new(),
                },
                ExprNode::Lambda {
                    binder_name: name("b"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(1).expect("zero"),
                    style: crate::wire::BinderStyle::Default,
                },
                ExprNode::Lambda {
                    binder_name: name("a"),
                    binder_type: ExprId::ZERO,
                    body: ExprId::from_index(2).expect("inner"),
                    style: crate::wire::BinderStyle::Default,
                },
            ],
            Vec::new(),
            ExprId::from_index(3).expect("lam"),
        );
        let entries = vec![
            ConstantEntry::new(
                name("Nat"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Nat.zero"),
                ConstantDeclaration::header(
                    Vec::new(),
                    c("Nat"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Nat.succ"),
                ConstantDeclaration::header(
                    Vec::new(),
                    arrow("Nat", "Nat"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Nat.add"),
                ConstantDeclaration::definition(
                    Vec::new(),
                    nat_binop_ty,
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        nat_add_stub,
                        ReducibilityHint::Regular(1),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            ),
            ConstantEntry::new(
                name("P"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_prop,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p1"),
                ConstantDeclaration::header(
                    Vec::new(),
                    c("P"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("p2"),
                ConstantDeclaration::header(
                    Vec::new(),
                    c("P"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("fromProof"),
                ConstantDeclaration::header(
                    Vec::new(),
                    arrow("P", "Nat"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("String"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Char"),
                ConstantDeclaration::header(
                    Vec::new(),
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("Char.ofNat"),
                ConstantDeclaration::header(
                    Vec::new(),
                    arrow("Nat", "Char"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("List"),
                ConstantDeclaration::header(
                    vec![name("u")],
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("List.nil"),
                ConstantDeclaration::header(
                    vec![name("u")],
                    sort_type.clone(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("List.cons"),
                ConstantDeclaration::header(
                    vec![name("u")],
                    sort_type,
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
            ConstantEntry::new(
                name("String.ofList"),
                ConstantDeclaration::header(
                    Vec::new(),
                    arrow("Char", "String"),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ),
        ];
        let constants = match crate::environment::ConstantEnvironment::build(
            entries,
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("environment must build: {other:?}"),
        };
        let context = InferenceContext::empty(constants);

        // 1. Nat.zero ≟ 0 and Nat.succ (Nat.succ Nat.zero) ≟ 2 vs 1.
        let succ2_zero = WireExpr::from_parts(
            vec![
                ExprNode::Constant {
                    name: name("Nat.succ"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("Nat.zero"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(1).expect("zero"),
                },
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(2).expect("s1"),
                },
            ],
            Vec::new(),
            ExprId::from_index(3).expect("s2"),
        );
        let lit = |v: u64| {
            let limbs = if v == 0 {
                crate::wire::SmallLimbs::new()
            } else {
                crate::wire::SmallLimbs::one(v)
            };
            WireExpr::from_parts(
                vec![ExprNode::NatLiteral { limbs_le: limbs }],
                Vec::new(),
                ExprId::ZERO,
            )
        };
        assert!(matches!(
            proof_conversion_with(
                &c("Nat.zero"),
                &lit(0),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));
        assert!(matches!(
            proof_conversion_with(
                &succ2_zero,
                &lit(2),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));
        assert!(matches!(
            proof_conversion_with(
                &succ2_zero,
                &lit(1),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: false, .. }
        ));

        // 2. Closed-pair Nat.add reduction: `Nat.add 2 3 ≟ Nat.add 1 4`.
        let nat_add = |a: u64, b: u64| {
            WireExpr::from_parts(
                vec![
                    ExprNode::Constant {
                        name: name("Nat.add"),
                        levels: crate::wire::SmallLevels::new(),
                    },
                    ExprNode::NatLiteral {
                        limbs_le: crate::wire::SmallLimbs::one(a),
                    },
                    ExprNode::NatLiteral {
                        limbs_le: crate::wire::SmallLimbs::one(b),
                    },
                    ExprNode::Apply {
                        function: ExprId::ZERO,
                        argument: ExprId::from_index(1).expect("a"),
                    },
                    ExprNode::Apply {
                        function: ExprId::from_index(3).expect("fa"),
                        argument: ExprId::from_index(2).expect("b"),
                    },
                ],
                Vec::new(),
                ExprId::from_index(4).expect("fab"),
            )
        };
        assert!(matches!(
            proof_conversion_with(
                &nat_add(2, 3),
                &nat_add(1, 4),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));
        assert!(matches!(
            proof_conversion_with(
                &nat_add(2, 3),
                &lit(5),
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));

        // 3. String literal expansion: `"a" ≟ String.ofList (List.cons Char (Char.ofNat 97) (List.nil Char))`.
        let str_lit = WireExpr::from_parts(
            vec![ExprNode::StringLiteral("a".to_owned())],
            Vec::new(),
            ExprId::ZERO,
        );
        let str_expanded = match crate::string_reduce::expand_string_literal_with(
            "a",
            crate::string_reduce::StringExpansionBudget::unlimited(),
            || false,
        ) {
            crate::string_reduce::StringExpansionOutcome::Expanded(res) => res.term,
            other => panic!("expected expansion: {other:?}"),
        };
        assert!(matches!(
            proof_conversion_with(
                &str_lit,
                &str_expanded,
                &context,
                InferenceMode::InferOnly,
                InferenceBudget::unlimited(),
                &mut || false,
            ),
            ProofConversionOutcome::Complete { equal: true, .. }
        ));

        // 4. Deep nested `Nat.add` DAG with a proof-irrelevant leaf (`fromProof p1`
        //    vs `fromProof p2`) settles directly inside `Probe::run` in bounded
        //    steps without re-entering untyped `defeq` or blowing up exponentially.
        let build_nat_add_dag = |proof_leaf: &str, depth: usize| {
            let mut nodes = vec![
                ExprNode::Constant {
                    name: name("Nat.add"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name("fromProof"),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Constant {
                    name: name(proof_leaf),
                    levels: crate::wire::SmallLevels::new(),
                },
                ExprNode::Apply {
                    function: ExprId::from_index(1).expect("fp"),
                    argument: ExprId::from_index(2).expect("p"),
                },
            ];
            let mut cur = ExprId::from_index(3).expect("leaf");
            for _ in 0..depth {
                let fa = ExprId::from_index(nodes.len()).expect("fa");
                nodes.push(ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: cur,
                });
                let fab = ExprId::from_index(nodes.len()).expect("fab");
                nodes.push(ExprNode::Apply {
                    function: fa,
                    argument: cur,
                });
                cur = fab;
            }
            WireExpr::from_parts(nodes, Vec::new(), cur)
        };
        let dag_l = build_nat_add_dag("p1", 32);
        let dag_r = build_nat_add_dag("p2", 32);
        let mut tight = InferenceBudget::unlimited();
        tight.max_steps = 5_000;
        let dag_out = proof_conversion_with(
            &dag_l,
            &dag_r,
            &context,
            InferenceMode::InferOnly,
            tight,
            &mut || false,
        );
        assert!(
            matches!(
                dag_out,
                ProofConversionOutcome::Complete { equal: true, .. }
            ),
            "deep shared Nat.add DAG with proof-irrelevant leaf must settle in <5k steps inside Probe::run: {dag_out:?}"
        );
    }

    #[test]
    fn malformed_cyclic_metadata_and_apply_edges_never_loop() {
        let self_meta = WireExpr::from_parts(
            vec![ExprNode::Metadata {
                entries: Vec::new(),
                expression: ExprId::ZERO,
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        assert_eq!(peel_meta_id(&self_meta, ExprId::ZERO), ExprId::ZERO);

        let succ_const = ExprNode::Constant {
            name: WireName::from_parts(vec![
                NamePart::Text("Nat".into()),
                NamePart::Text("succ".into()),
            ]),
            levels: crate::wire::SmallLevels::new(),
        };
        let self_succ = WireExpr::from_parts(
            vec![
                succ_const,
                ExprNode::Apply {
                    function: ExprId::ZERO,
                    argument: ExprId::from_index(1).expect("idx 1"),
                },
            ],
            Vec::new(),
            ExprId::from_index(1).expect("idx 1"),
        );
        let (tail, k) = peel_nat_succ_chain(&self_succ, ExprId::from_index(1).expect("idx 1"));
        assert_eq!(tail, ExprId::from_index(1).expect("idx 1"));
        assert_eq!(k, 1);

        let self_app = WireExpr::from_parts(
            vec![ExprNode::Apply {
                function: ExprId::ZERO,
                argument: ExprId::ZERO,
            }],
            Vec::new(),
            ExprId::ZERO,
        );
        assert!(!is_string_of_list_or_ctor(
            &self_meta,
            &ConstantEnvironment::empty()
        ));
        assert!(!roots_may_be_congruent(&self_app, &self_meta));
    }
}
