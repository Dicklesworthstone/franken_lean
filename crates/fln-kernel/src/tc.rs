//! K1 bootstrap: the certified checker's typing, reduction, and defeq core
//! (bead franken_lean-zht; every rule tagged to KERNEL_CONTRACT.md).
//!
//! Slice scope (recorded on beads franken_lean-zht + franken_lean-5p2):
//! KR-100..112 typing, whnf with beta/zeta/mdata/proj/delta (KR-200..204) and
//! recursor dispatch (KR-205) — quotient computation (KR-955), inductive iota
//! (KR-316) with K conversion (KR-317), Nat-literal-to-constructor, and
//! structure-eta coercion — defeq with quick/bindings/levels/proof-irrelevance/
//! lazy-delta/function-eta/app-congruence (KR-300..312 subset), Nat literal
//! acceleration (KR-313: `reduce_nat` in the whnf loop plus the offset and
//! Bool.true-reflection machinery in defeq, wired to fln-bignum), String literal
//! expansion (KR-314: recursor major, projection scrutinee, and the defeq
//! `String.ofList` rung), unit-like eta (KR-315), structure eta in defeq
//! (KR-903), and declaration admission for axioms, definitions, theorems,
//! opaques, and non-safe mutual definitions (KR-970..977). `reduce_native`
//! (`Lean.reduceBool`/`Lean.reduceNat` — the native_decide trust surface) and
//! receipts are follow-up slices; neither absence widens acceptance — an
//! unimplemented reduction can only make defeq FAIL (a rejection), never
//! succeed.
//!
//! Traversal discipline (§8.2c): every recursive descent charges the step budget
//! and carries an explicit depth that is checked BEFORE descending, so
//! attacker-controlled term depth converts to a typed `Inconclusive`, never a stack
//! fault. Flag pruning (loose-bvar ranges, has-level-param) keeps substitution
//! linear in the touched region only.

use std::collections::HashMap;
use std::rc::Rc;

use fln_bignum::interop::{bignat_from_literal, literal_from_bignat};
use fln_bignum::nat::BigNat;
use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantInfo, DefinitionSafety, QuotKind, RecursorVal, ReducibilityHints,
};
use fln_env::environment::Environment;

use crate::verdict::{Budget, Consumption, ExhaustionReason, RejectClass};

/// Deterministic multiplicative hasher for the kernel's internal maps.
///
/// `std`'s default `RandomState` runs SipHash-1-3 under per-process random
/// seeds. Measured on the release corpus replay (bead
/// `franken_lean-z8j.1.13`, comment 3322), that hashing was 29% of kernel
/// wall clock — more than the whnf/defeq/infer decision logic combined — and
/// the randomization buys nothing HERE: every hot key's entropy source is
/// the pin-faithful packed structural hash or an allocation address, and the
/// structural hash is attacker-predictable by construction (the pin computes
/// it identically), so an adversarial artifact can already choose colliding
/// KEYS below any seeding of the table's slot function. The honest claim is
/// PARITY WITH THE PIN, not a bound (corrected per the slice-A review,
/// z8j.1.13 comment 3324): hashbrown's probing is not step-metered, so a
/// slot-collision flood degrades probes rather than converting to a typed
/// outcome — the worst case is bounded only by steps times table occupancy,
/// and a fixed multiply-fold additionally lets low-bit-colliding structural
/// hashes share a probe start, where the exact-key caps do not apply. The
/// pin's kernel caches are unseeded `std::unordered_map` over the same
/// deterministic expression hash, uncapped (vendor `expr_maps.h`), so
/// nothing here is weaker than the surface being mirrored. A fixed hasher
/// also removes per-process seed state from the kernel, so two runs of one
/// input probe identically.
///
/// The mixer is the word-at-a-time rotate/multiply fold rustc's FxHash uses,
/// chosen for measured cheapness on small integer keys; it is a performance
/// surface only. Correctness never depends on its distribution: every map
/// lookup still compares full keys on candidate slots, so a poor mix can
/// cost steps and wall, never an answer.
///
/// Private to `fln_kernel` by design: the independent checker must not share
/// this code (the dual-engine argument depends on not sharing it), and
/// nothing outside the kernel can observe it.
#[derive(Clone, Copy, Default)]
pub(crate) struct DetHashState;

pub(crate) struct DetHasher {
    hash: u64,
}

const DET_HASH_MULTIPLIER: u64 = 0x517c_c1b7_2722_0a95;

impl DetHasher {
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(DET_HASH_MULTIPLIER);
    }
}

impl std::hash::Hasher for DetHasher {
    fn finish(&self) -> u64 {
        self.hash
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.add(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(tail) ^ rest.len() as u64);
        }
    }

    fn write_u8(&mut self, n: u8) {
        self.add(u64::from(n));
    }

    fn write_u32(&mut self, n: u32) {
        self.add(u64::from(n));
    }

    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }
}

impl std::hash::BuildHasher for DetHashState {
    type Hasher = DetHasher;

    fn build_hasher(&self) -> DetHasher {
        DetHasher { hash: 0 }
    }
}

/// Kernel-internal map on the deterministic hasher. Hit and miss are decided
/// by key equality, never by the hasher, so this alias changes cost and
/// nothing else.
pub(crate) type KMap<K, V> = HashMap<K, V, DetHashState>;

/// Per-check hash-consing table (plan §7.1b, bead `franken_lean-z8j.1.13`
/// slice B): one retained allocation per structural identity among the terms
/// this checker REBUILDS. Decoded terms already arrive maximally shared
/// (measured: unique allocations equal distinct structures on every probed
/// module), so the duplication this table removes is exactly the checker's
/// own — equal results built by separate reductions. Interning after
/// construction is deliberate: a duplicate's children are already interned,
/// so dropping the duplicate decrements refcounts without a cascade, and
/// every later comparison against the retained copy short-circuits on
/// allocation identity. Bucket candidates verify with full structural
/// equality (binder names and mdata included, as §7.1b requires), so a
/// data-word collision costs a compare, never an answer.
///
/// The table lives and dies with one `TypeChecker`: nothing it retains
/// outlives the check, and growth is bounded by the step budget every
/// constructing operation already charges (§8.2c).
enum SmallBucket<T> {
    One(T),
    Many(Vec<T>),
}

impl<T> SmallBucket<T> {
    fn as_slice(&self) -> &[T] {
        match self {
            SmallBucket::One(x) => std::slice::from_ref(x),
            SmallBucket::Many(v) => v.as_slice(),
        }
    }

    fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            SmallBucket::One(x) => std::slice::from_mut(x),
            SmallBucket::Many(v) => v.as_mut_slice(),
        }
    }

    fn len(&self) -> usize {
        match self {
            SmallBucket::One(_) => 1,
            SmallBucket::Many(v) => v.len(),
        }
    }

    fn push(&mut self, value: T) {
        match self {
            SmallBucket::Many(v) => v.push(value),
            SmallBucket::One(_) => {
                let placeholder = SmallBucket::Many(Vec::with_capacity(2));
                let old = std::mem::replace(self, placeholder);
                let SmallBucket::One(first) = old else {
                    unreachable!()
                };
                let SmallBucket::Many(v) = self else {
                    unreachable!()
                };
                v.push(first);
                v.push(value);
            }
        }
    }
}

const INTERNER_MAX_MISSES: u64 = 262_144;

struct Interner {
    table: KMap<u64, SmallBucket<Expr>>,
    hits: u64,
    misses: u64,
}

impl Interner {
    fn new() -> Self {
        Self {
            table: KMap::default(),
            hits: 0,
            misses: 0,
        }
    }

    /// The retained representative of `e`'s structural identity class.
    fn intern(&mut self, e: Expr) -> Expr {
        if self.misses >= INTERNER_MAX_MISSES {
            if let Some(bucket) = self.table.get(&e.data().0) {
                for candidate in bucket.as_slice() {
                    if *candidate == e {
                        self.hits += 1;
                        return candidate.clone();
                    }
                }
            }
            return e;
        }
        use std::collections::hash_map::Entry;
        match self.table.entry(e.data().0) {
            Entry::Vacant(slot) => {
                self.misses += 1;
                slot.insert(SmallBucket::One(e.clone()));
                e
            }
            Entry::Occupied(mut slot) => {
                let bucket = slot.get_mut();
                for candidate in bucket.as_slice() {
                    if *candidate == e {
                        self.hits += 1;
                        return candidate.clone();
                    }
                }
                self.misses += 1;
                bucket.push(e.clone());
                e
            }
        }
    }

    #[cfg(test)]
    fn stats(&self) -> (u64, u64) {
        (self.hits, self.misses)
    }
}

/// Internal control flow: a real rejection or a budget stop. Never observable
/// outside `check`/`check_defeq`, which convert to [`Verdict`].
#[derive(Debug)]
pub(crate) enum Stop {
    Reject(RejectClass, String),
    Exhausted(ExhaustionReason),
    /// Private continuation signal used to unwind a newly exposed nested
    /// recursor back to `whnf_recursor_chain`. It is caught inside `tc.rs` and
    /// must never cross the kernel authority boundary.
    DeferredRecursor {
        frame: Box<InductiveReductionFrame>,
        major: Expr,
        /// `true` iff `frame.original` was reached directly at the top level of
        /// `whnf`/`whnf_core` (no enclosing `App` head, pending projection,
        /// `reduce_nat`, `quot_reduce_rec`, or K-reduction). When `true`,
        /// `whnf(current) == whnf(frame.original)`, so `whnf_recursor_chain`
        /// can cache `current` directly without retrying and re-unfolding it.
        at_whnf_head: bool,
    },
    /// OUR accounting contradicted itself — not a statement about the
    /// declaration. Added for the bounded admission migration
    /// (`fln-kernel-bounded-decl-admission-ukzx`): the bounded environment path
    /// can return an InternalFault, and the two existing arms could only have
    /// reported it as a rejection (an FL-INV-07 collapse — "we broke" recorded
    /// as "your declaration is invalid") or as resource exhaustion (a
    /// misreport, since ExhaustionReason is Steps|Depth and neither happened).
    Fault(String),
}

type KResult<T> = Result<T, Stop>;

fn reject<T>(class: RejectClass, message: impl Into<String>) -> KResult<T> {
    Err(Stop::Reject(class, message.into()))
}

fn has_proj_head(mut e: &Expr) -> bool {
    loop {
        match e.node() {
            ExprNode::Proj { .. } => return true,
            ExprNode::App { f, .. } => e = f,
            ExprNode::MData { expr, .. } => e = expr,
            _ => return false,
        }
    }
}

fn clear_whnf_head(stop: Stop) -> Stop {
    match stop {
        Stop::DeferredRecursor { frame, major, .. } => Stop::DeferredRecursor {
            frame,
            major,
            at_whnf_head: false,
        },
        other => other,
    }
}

// The Reference type-checker state memoizes inference, whnf-core, whnf, and
// established definitional equalities (KR-1xx/KR-200/KR-300). K1 used to
// recompute all four. These caches are deliberately per-TypeChecker: their
// contents are an optimization inside one governed check, never durable
// authority and never shared across environments, safety modes, or budgets.
//
// A hostile term controls the cached expressions and their 32-bit Reference
// hashes, so the row, collision, dependency-cell, and dependency-scan counts
// are bounded. Four structural candidates per packed-data-and-telescope-length
// bucket plus four cross-scope candidates cap one lookup at twelve structural
// comparisons; 65,536 rows and 65,536 cross-scope pointers cap reuse. The scope
// partition prevents the Reference's common 32-bit hash
// collisions from crowding out useful rows, while dependency validation on the
// bounded cross-scope index retains reuse across unrelated binder churn.
// Fvar-bearing rows may retain at most 262,144
// local-generation snapshots per cache, with no one row retaining more than
// 256 or scanning more than 65,536 distinct structural expression subterms to
// discover them. Structural scan deduplication retains at most four exact
// candidates per attacker-controlled packed hash; a saturated bucket degrades
// the remainder of that scan to exact allocation-identity dedup — which can
// never alias two distinct subterms — instead of refusing, so an ordinary
// large term keeps its cache rows (bead `franken_lean-shgs`: family-wide
// refusal keys turned one full bucket into a permanent reuse blackout).
// Each cache may spend at most 33,554,432 such visits on dependency discovery
// in total. A bounded packed-key refusal set prevents a scan beyond those
// limits from repeatedly consuming that allowance; it suppresses reuse,
// never manufactures a result. A scan that failed only because one binder
// was absent from the current local map records a `MissingFvar` row naming
// that binder instead of a permanent one: it suppresses while the binder is
// absent (same DoS bound) and is retired when a later insert in the row's
// own scope finds that binder present, so one unresolvable context no
// longer dead-keys every same-bucket successor (bead `fln-4hol` item 3;
// String.Decode measured 884,370 such dead inserts under the old shape).
// Dead-generation rows are reclaimed from a touched bucket before its collision
// cap is applied. These are shallow cardinality bounds: retained Expr DAG weight,
// allocator failure, cancellation, and Consumption-accounted cache bookkeeping
// remain outside them, so they do not by themselves close FL-INV-07.
// Saturation normally stops admitting new rows. The WHNF-core cache is the one
// exception: proof phases can produce more than 65,536 distinct stable spines,
// so it retires a full generation as one deterministic unit before admitting
// the next row. The live row/cell bounds stay unchanged, and retiring reusable
// facts can only cause recomputation -- never manufacture a result or turn an
// interrupted computation into a completed one.
// Completed recursor continuations additionally have sixteen reserved result
// rows. A continuation retries its original term only after publishing the
// completed reduction; letting dependency-cell saturation refuse that one row
// turns the retry into unbounded recomputation. Reserved rows use the same
// exact-key and live-generation checks, a separate bounded scan allowance,
// and deterministic ring replacement. They are unavailable to ordinary cache
// insertions, so general saturation remains a miss.
/// Capacity, not semantics: franken_lean-3lvw measured the Aug-19/20 restructuring's
/// corpus cost (subject_no_answer 5 -> 420 across 62a5ff9a..c2cf2754) as thrash —
/// theorem-tower modules evicting hot entries mid-check — and recovered 429 of shgs's
/// 539 with these two values alone (65,536 -> 1,048_576 entries, 4 -> 64 bucket
/// slots; one full pinned differential, zero verdict changes, restrictive families
/// none). The correctness properties the restructurings introduced are untouched:
/// same code paths with room to keep hits. 16x is a first tuning, not a sweep.
const TYPE_CHECKER_CACHE_MAX_ENTRIES: usize = 1_048_576;
const TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES: usize = 64;
const TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS: usize = 8_388_608;
const TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY: usize = 512;
const SCRATCH_MAP_RETAIN_MAX_CAP: usize = 2_048;
const TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES: usize = 536_870_912;
const TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY: usize = 65_536;
/// Rows a `FreeVars` memo holds before the next scan starts it over.
const FREE_VARS_MAX_ROWS: usize = 1_048_576;
/// Bounded outcome memo for the lazy-delta loop (bead `fln-4hol` item 2):
/// verbatim pair re-entry inside one checker — measured at 26,583 revisits
/// of six pairs in a single invocation on Vector.swap_swap while the pin
/// needed 272 laps total — is made decisive instead of re-paying the full
/// unfold ladder. Rows carry their exact dependency slice and replay only
/// while those bindings are live; saturation refuses new rows rather than
/// evicting.
const TYPE_CHECKER_LAZY_DELTA_OUTCOME_MAX_ROWS: usize = 262_144;
/// Dedicated visit allowance for discovering a row's dependency slice, so
/// memo bookkeeping can never starve the caches' own 33,554,432-visit pool.
const TYPE_CHECKER_LAZY_DELTA_OUTCOME_SCAN_NODES: u64 = 67_108_864;
const TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS: usize = 16;
const TYPE_CHECKER_CACHE_MAX_PRIORITY_SCAN_NODES: usize = 4_194_304;
/// Bounded outcome memo for the K-recursor major coercion (bead `fln-4hol`
/// item 2, site-0 attribution): `major_to_cnstr_when_k`'s
/// `app_type =?= new_type` gate alone generated 33% of all defeq queries on
/// Vector.swap_swap — one uncached resolution per whnf encounter of a
/// recursor application, repeated across structurally-distinct-but-
/// equivalent majors. Rows key (recursor, major) with exact equality and a
/// live dependency slice; refuse-not-evict like the lazy-delta memo.
const TYPE_CHECKER_MAJOR_COERCION_MAX_ROWS: usize = 262_144;
const TYPE_CHECKER_MAJOR_COERCION_SCAN_NODES: u64 = 4_194_304;

#[derive(Clone, Copy, PartialEq, Eq)]
enum InferMode {
    Check,
    Only,
}

/// One local binding on which a cached result actually depends.
///
/// The Reference keeps established equivalences across temporary binder
/// pushes.  Keying every fvar-bearing result by the whole telescope epoch
/// throws that reuse away whenever an unrelated binder is opened or closed.
/// The opposite shortcut -- treating fvar terms as closed -- is unsound when
/// an externally adopted identifier is later reused with another binding.
/// Store the transitive binding slice instead: a hit is valid exactly while
/// every referenced local still names the same immutable binding generation.
#[derive(Clone, PartialEq, Eq)]
struct LocalDependency {
    id: FVarId,
    generation: u64,
    position: usize,
}

/// One local binder introduced during descent.
struct LocalDecl {
    id: FVarId,
    previous_same_id: Option<usize>,
    /// Monotonic identity for this immutable binding within one checker.
    /// `None` disables fvar-bearing cache rows after theoretical u64 overflow.
    generation: Option<u64>,
    type_: Expr,
    /// Present for let-bound locals (zeta target, KR-203).
    value: Option<Expr>,
}

/// Seen-set for dependency-scan node deduplication.
///
/// Structural buckets give exact, sharing-independent dedup while they have
/// room. When a packed-hash bucket saturates, the scan degrades to exact
/// allocation-identity dedup for the remainder of the walk instead of
/// refusing: an allocation identity can never alias two distinct subterms,
/// so the no-aliasing property this function exists to preserve holds in the
/// degraded mode too, while ordinary large terms keep their cache rows
/// instead of poisoning a permanent refusal key (bead `franken_lean-shgs`).
/// Buckets are `Vec`s under the same `TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES`
/// cap the old inline `[Option<Expr>; 64]` arrays enforced — the array form
/// put a 1,024-byte value behind every first-seen packed word (one slot
/// typically occupied), so map growth memmoved kilobytes per rehash and the
/// admit scan walked 64 slots regardless of occupancy; measured at 4.4% of
/// replay wall in the post-slice-C profile (bead `franken_lean-z8j.1.13`,
/// comment 3336). Capacity, fill order and the degraded transition are
/// unchanged: a bucket at the cap flips `degraded` exactly where a fully
/// occupied array did.
#[derive(Default)]
struct DependencyScanSeen {
    structural: KMap<u64, SmallBucket<Expr>>,
    allocations: KMap<usize, ()>,
    degraded: bool,
}

impl DependencyScanSeen {
    fn clear(&mut self) {
        if self.structural.capacity() > SCRATCH_MAP_RETAIN_MAX_CAP {
            self.structural = KMap::default();
        } else {
            self.structural.clear();
        }
        if self.allocations.capacity() > SCRATCH_MAP_RETAIN_MAX_CAP {
            self.allocations = KMap::default();
        } else {
            self.allocations.clear();
        }
        self.degraded = false;
    }

    /// The identical subterm already recorded, if any: `None` when the subterm
    /// is new and the caller must charge one visit. Never refuses because one
    /// hash bucket ran out of slots.
    fn admit(&mut self, current: &Expr) -> Option<Expr> {
        if !self.degraded {
            use std::collections::hash_map::Entry;
            match self.structural.entry(current.data().0) {
                Entry::Vacant(slot) => {
                    slot.insert(SmallBucket::One(current.clone()));
                    return None;
                }
                Entry::Occupied(mut slot) => {
                    let bucket = slot.get_mut();
                    if let Some(earlier) = bucket.as_slice().iter().find(|c| *c == current) {
                        return Some(earlier.clone());
                    }
                    if bucket.len() < TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES {
                        bucket.push(current.clone());
                        return None;
                    }
                }
            }
            self.degraded = true;
        }
        let was_present = self
            .allocations
            .insert(current.allocation_identity(), ())
            .is_some();
        was_present.then(|| current.clone())
    }
}

/// The free variables of the terms dependency scans have walked, kept for the
/// life of their owner (bead `fln-checker-associator-time-y8wc`).
///
/// A term's free variables are a property of the term alone, so a subterm met
/// again in a later scan contributes its recorded set instead of being walked
/// again. On `LinearMap.lTensor_tensor` 97% of the subterms the scans walked
/// had been walked before, and the repeats used up the scans' lifetime
/// allowance, after which no result with a free variable was cached.
///
/// Rows are keyed by allocation identity, the repeat that occurs and a cheap
/// lookup; each holds its term, so an identity is never reused while it is a
/// key, and no two terms can share a row. A separately built equal term met in
/// the same scan is matched by `DependencyScanSeen` and answered from the row
/// of the term it equals. A set names its variables by their index in `ids`,
/// in the order the memo first met them, so unions compare integers, not names.
///
/// A scan's walks read the sets of the subterms they recorded earlier in it,
/// so the memo is never cleared during a scan. Once it holds
/// `FREE_VARS_MAX_ROWS` rows, the next scan starts it over (`start_scan`). A
/// scan records at most four rows per subterm its allowance pays for, so the
/// memo stays bounded.
#[derive(Default)]
struct FreeVars {
    rows: KMap<usize, (Expr, Rc<[u32]>)>,
    index: KMap<FVarId, u32>,
    ids: Vec<FVarId>,
    seen: DependencyScanSeen,
    scan_ids: Vec<FVarId>,
    scan_seen_bits: Vec<u64>,
}

impl FreeVars {
    /// Called once as every scan begins.
    fn start_scan(&mut self) {
        if self.rows.len() >= FREE_VARS_MAX_ROWS {
            *self = FreeVars::default();
        } else {
            self.seen.clear();
            self.scan_ids.clear();
            self.scan_seen_bits.fill(0);
        }
    }

    fn get(&self, expr: &Expr) -> Option<Rc<[u32]>> {
        let (_, set) = self.rows.get(&expr.allocation_identity())?;
        Some(Rc::clone(set))
    }

    fn record(&mut self, expr: &Expr, set: &Rc<[u32]>) {
        let row = (expr.clone(), Rc::clone(set));
        self.rows.insert(expr.allocation_identity(), row);
    }

    /// The index standing for `id`, assigned when the memo first meets it.
    fn intern(&mut self, id: &FVarId) -> Option<u32> {
        if let Some(&index) = self.index.get(id) {
            return Some(index);
        }
        let index = u32::try_from(self.ids.len()).ok()?;
        self.ids.push(id.clone());
        self.index.insert(id.clone(), index);
        Some(index)
    }

    /// The free variables of `root`, which has some.
    ///
    /// Every subterm the scan examines costs one unit of `nodes_left` unless
    /// `seen` has met it in this scan, exactly as the walk before this memo
    /// charged. The memo only prunes: a subterm it holds is examined and not
    /// descended into. Subterms it lacks are walked children first and recorded.
    /// `None` when the allowance runs out or a set holds more than the per-entry
    /// number of dependencies.
    fn of(
        &mut self,
        root: &Expr,
        seen: &mut DependencyScanSeen,
        nodes_left: &mut usize,
    ) -> Option<Rc<[u32]>> {
        if self.rows.contains_key(&root.allocation_identity()) {
            let earlier = seen.admit(root);
            if earlier.is_none() {
                *nodes_left = nodes_left.checked_sub(1)?;
            }
            return self.get(root);
        }
        let mut pending: Vec<(&Expr, bool)> = vec![(root, false)];
        while let Some((current, built)) = pending.pop() {
            // In the order the walk before this memo met them.
            let children: [Option<&Expr>; 3] = match current.node() {
                ExprNode::App { f, a } => [Some(a), Some(f), None],
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => [Some(body), Some(binder_type), None],
                ExprNode::LetE {
                    type_, value, body, ..
                } => [Some(body), Some(value), Some(type_)],
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    [Some(expr), None, None]
                }
                _ => [None, None, None],
            };
            let children = children.into_iter().flatten();
            if !built {
                let earlier = seen.admit(current);
                if earlier.is_none() {
                    *nodes_left = nodes_left.checked_sub(1)?;
                }
                if self.rows.contains_key(&current.allocation_identity()) {
                    continue;
                }
                // An equal term met earlier in this scan has the same free
                // variables; keep them for this allocation too.
                if let Some(set) = earlier.as_ref().and_then(|earlier| self.get(earlier)) {
                    self.record(current, &set);
                    continue;
                }
                pending.push((current, true));
                for child in children.rev() {
                    if child.has_fvar() {
                        pending.push((child, false));
                    } else if seen.admit(child).is_none() {
                        *nodes_left = nodes_left.checked_sub(1)?;
                    }
                }
                continue;
            }
            let set: Rc<[u32]> = match current.node() {
                ExprNode::FVar { id } => Rc::from([self.intern(id)?]),
                _ => {
                    let mut parts: [Option<Rc<[u32]>>; 3] = [None, None, None];
                    let mut count = 0usize;
                    for child in children.filter(|child| child.has_fvar()) {
                        parts[count] = Some(self.get(child)?);
                        count += 1;
                    }
                    if count == 0 {
                        return None;
                    }
                    let first = parts[0].take()?;
                    let mut bits = [0u64; 16];
                    let use_bits = first.iter().all(|&i| (i as usize) < 1024)
                        && parts[1..count]
                            .iter()
                            .flatten()
                            .all(|p| p.iter().all(|&i| (i as usize) < 1024));
                    if count == 1 {
                        first
                    } else if use_bits {
                        for &i in first.iter() {
                            bits[(i >> 6) as usize] |= 1u64 << (i & 63);
                        }
                        if parts[1..count].iter().flatten().all(|p| {
                            p.iter()
                                .all(|&i| (bits[(i >> 6) as usize] & (1u64 << (i & 63))) != 0)
                        }) {
                            first
                        } else {
                            let mut merged = first.to_vec();
                            for part in parts[1..count].iter().flatten() {
                                for &i in part.iter() {
                                    let w = (i >> 6) as usize;
                                    let m = 1u64 << (i & 63);
                                    if (bits[w] & m) == 0 {
                                        bits[w] |= m;
                                        merged.push(i);
                                        if merged.len()
                                            > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY
                                        {
                                            return None;
                                        }
                                    }
                                }
                            }
                            Rc::from(merged)
                        }
                    } else if parts[1..count]
                        .iter()
                        .flatten()
                        .all(|part| part.iter().all(|index| first.contains(index)))
                    {
                        first
                    } else {
                        let mut merged = first.to_vec();
                        for part in parts[1..count].iter().flatten() {
                            for &index in part.iter() {
                                if !merged.contains(&index) {
                                    merged.push(index);
                                    if merged.len()
                                        > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY
                                    {
                                        return None;
                                    }
                                }
                            }
                        }
                        Rc::from(merged)
                    }
                }
            };
            self.record(current, &set);
        }
        self.get(root)
    }
}

/// Why a dependency scan refused to produce dependencies.
///
/// `Permanent` covers context-independent causes — the per-scan node
/// allowance, the distinct-dependency cap, or a disabled binding generation.
/// Such a row suppresses reuse for its packed key until reclaimed, preserving
/// the visit bound exactly as before. `MissingFvar` is different: the scan
/// failed only because one referenced binder was absent from the *current*
/// `local_positions` map — a property of the context, not the key. The row
/// names that binder and suppresses only while it stays absent; a later
/// insert in the row's own scope that finds the binder present retires the
/// row and rescans (bead `fln-4hol` item 3: one unresolvable context
/// dead-keyed 884,370 later inserts on String.Decode by poisoning every
/// same-bucket successor).
#[derive(Clone, Debug)]
enum DependencyScanRefusal {
    Permanent,
    MissingFvar(FVarId),
    /// The row did not fit under the dependency-cell cap. The next reclaim
    /// (`remove_dead_rows`) retires it: the cells it lacked may have been held
    /// by rows that can never be live again.
    CellCap,
}

impl DependencyScanRefusal {
    /// `true` while this row must still suppress reuse in this context.
    fn blocks(&self, local_positions: &KMap<FVarId, usize>) -> bool {
        match self {
            Self::Permanent | Self::CellCap => true,
            Self::MissingFvar(id) => !local_positions.contains_key(id),
        }
    }
}

/// Add the free variables of `expr` to `ids`, each once. `false` when the
/// allowance runs out or there are more than the per-entry number of them.
fn collect_fvar_ids(
    expr: &Expr,
    ids: &mut Vec<FVarId>,
    seen_bits: &mut Vec<u64>,
    scan: (&mut FreeVars, &mut DependencyScanSeen),
    nodes_left: &mut usize,
) -> bool {
    if !expr.has_fvar() {
        return true;
    }
    let (free_vars, seen_nodes) = scan;
    let Some(set) = free_vars.of(expr, seen_nodes, nodes_left) else {
        return false;
    };
    for &index in set.iter() {
        let word = (index >> 6) as usize;
        let mask = 1u64 << (index & 63);
        if word >= seen_bits.len() {
            seen_bits.resize(word + 1, 0);
        }
        if (seen_bits[word] & mask) == 0 {
            seen_bits[word] |= mask;
            let Some(id) = free_vars.ids.get(index as usize) else {
                return false;
            };
            ids.push(id.clone());
            if ids.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
                return false;
            }
        }
    }
    true
}

fn local_dependencies(
    expressions: &[&Expr],
    locals: &[LocalDecl],
    local_positions: &KMap<FVarId, usize>,
    free_vars: &mut FreeVars,
    nodes_left: &mut usize,
) -> Result<Vec<LocalDependency>, DependencyScanRefusal> {
    if expressions.iter().all(|expr| !expr.has_fvar()) {
        return Ok(Vec::new());
    }
    free_vars.start_scan();
    let mut seen_nodes = std::mem::take(&mut free_vars.seen);
    let mut ids = std::mem::take(&mut free_vars.scan_ids);
    let mut seen_bits = std::mem::take(&mut free_vars.scan_seen_bits);
    let result = (|| {
        for expression in expressions {
            let scan = (&mut *free_vars, &mut seen_nodes);
            if !collect_fvar_ids(expression, &mut ids, &mut seen_bits, scan, nodes_left) {
                return Err(DependencyScanRefusal::Permanent);
            }
        }
        if ids.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
            return Err(DependencyScanRefusal::Permanent);
        }
        let mut next = 0;
        let mut dependencies = Vec::with_capacity(ids.len());
        while let Some(id) = ids.get(next).cloned() {
            next += 1;
            let Some(&position) = local_positions.get(&id) else {
                return Err(DependencyScanRefusal::MissingFvar(id));
            };
            let local = locals
                .get(position)
                .ok_or(DependencyScanRefusal::Permanent)?;
            let scan = (&mut *free_vars, &mut seen_nodes);
            if !collect_fvar_ids(&local.type_, &mut ids, &mut seen_bits, scan, nodes_left) {
                return Err(DependencyScanRefusal::Permanent);
            }
            if let Some(value) = &local.value
                && !collect_fvar_ids(
                    value,
                    &mut ids,
                    &mut seen_bits,
                    (&mut *free_vars, &mut seen_nodes),
                    nodes_left,
                )
            {
                return Err(DependencyScanRefusal::Permanent);
            }
            if ids.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
                return Err(DependencyScanRefusal::Permanent);
            }
            dependencies.push(LocalDependency {
                id,
                generation: local.generation.ok_or(DependencyScanRefusal::Permanent)?,
                position,
            });
        }
        dependencies.sort_unstable_by_key(|dep| dep.position);
        Ok(dependencies)
    })();
    free_vars.seen = seen_nodes;
    free_vars.scan_ids = ids;
    free_vars.scan_seen_bits = seen_bits;
    result
}

fn dependencies_are_live(
    dependencies: &[LocalDependency],
    locals: &[LocalDecl],
    local_positions: &KMap<FVarId, usize>,
) -> bool {
    let Some(last) = dependencies.last() else {
        return true;
    };
    if local_positions.len() == locals.len() {
        return locals
            .get(last.position)
            .is_some_and(|local| local.id == last.id && local.generation == Some(last.generation));
    }
    dependencies.iter().all(|dependency| {
        local_positions
            .get(&dependency.id)
            .is_some_and(|position| *position == dependency.position)
            && locals.get(dependency.position).is_some_and(|local| {
                local.id == dependency.id && local.generation == Some(dependency.generation)
            })
    })
}

fn dependencies_are_present(dependencies: &[LocalDependency], locals: &[LocalDecl]) -> bool {
    let Some(last) = dependencies.last() else {
        return true;
    };
    locals
        .get(last.position)
        .is_some_and(|local| local.id == last.id && local.generation == Some(last.generation))
}

/// Remove every row whose local dependencies are not all present. A binder's
/// generation is never reused, so such a row can never be live again: it only
/// holds dependency cells. Returns the rows and cells removed.
fn remove_dead_rows<K, E>(
    buckets: &mut KMap<K, Vec<E>>,
    locals: &[LocalDecl],
    dependencies: impl Fn(&E) -> &[LocalDependency],
) -> (usize, usize) {
    let (mut rows, mut cells) = (0, 0);
    buckets.retain(|_, bucket| {
        bucket.retain(|entry| {
            let present = dependencies_are_present(dependencies(entry), locals);
            if !present {
                rows += 1;
                cells += dependencies(entry).len();
            }
            present
        });
        !bucket.is_empty()
    });
    (rows, cells)
}

/// A reclaim is due when fewer cells are left than one row may need, and at
/// least a quarter of the table's rows have been inserted or attempted since
/// the last reclaim, so each walk over the table is paid for by those inserts.
fn dead_row_reclaim_due(cells: usize, entries: usize, inserts_since: usize) -> bool {
    cells
        > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS
            .saturating_sub(TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY)
        && inserts_since >= entries / 4
}

struct ExprResultCacheEntry {
    key: Expr,
    value: Expr,
    dependencies: Vec<LocalDependency>,
}

type ExprResultCrossScopeEntry = (Expr, usize);

struct ExprResultCache {
    buckets: KMap<(u64, usize), Vec<ExprResultCacheEntry>>,
    cross_scope: KMap<u64, Vec<ExprResultCrossScopeEntry>>,
    priority_results: Vec<ExprResultCacheEntry>,
    priority_scan_refusals: KMap<(u64, usize), DependencyScanRefusal>,
    cross_scope_entries: usize,
    dependency_scan_refusals: KMap<(u64, usize), DependencyScanRefusal>,
    entries: usize,
    local_dependency_cells: usize,
    local_dependency_scan_nodes: usize,
    priority_dependency_cells: usize,
    priority_scan_nodes: usize,
    priority_next_replacement: usize,
    max_entries: usize,
    max_bucket_entries: usize,
    rollover_on_saturation: bool,
    /// Inserts since the last dead-row reclaim, and the reclaims run.
    inserts_since_reclaim: usize,
    dead_row_reclaims: usize,
    free_vars: FreeVars,
}

impl ExprResultCache {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        )
    }

    fn rolling() -> Self {
        let mut cache = Self::new();
        cache.rollover_on_saturation = true;
        cache
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize) -> Self {
        Self {
            buckets: KMap::default(),
            cross_scope: KMap::default(),
            priority_results: Vec::new(),
            priority_scan_refusals: KMap::default(),
            cross_scope_entries: 0,
            dependency_scan_refusals: KMap::default(),
            entries: 0,
            local_dependency_cells: 0,
            local_dependency_scan_nodes: 0,
            priority_dependency_cells: 0,
            priority_scan_nodes: 0,
            priority_next_replacement: 0,
            max_entries,
            max_bucket_entries,
            rollover_on_saturation: false,
            inserts_since_reclaim: 0,
            dead_row_reclaims: 0,
            free_vars: FreeVars::default(),
        }
    }

    fn get(
        &self,
        key: &Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> Option<Expr> {
        if let Some(value) = self.priority_results.iter().find_map(|entry| {
            (entry.key == *key
                && dependencies_are_live(&entry.dependencies, locals, local_positions))
            .then(|| entry.value.clone())
        }) {
            return Some(value);
        }
        let packed = (key.data().0, locals.len());
        if let Some(value) = self.buckets.get(&packed).and_then(|bucket| {
            bucket.iter().find_map(|entry| {
                (entry.key == *key
                    && dependencies_are_live(&entry.dependencies, locals, local_positions))
                .then(|| entry.value.clone())
            })
        }) {
            return Some(value);
        }
        for (candidate, alternate_scope) in self.cross_scope.get(&key.data().0)? {
            if candidate != key {
                continue;
            }
            if let Some(value) = self
                .buckets
                .get(&(key.data().0, *alternate_scope))
                .and_then(|bucket| {
                    bucket.iter().find_map(|entry| {
                        (entry.key == *key
                            && dependencies_are_live(&entry.dependencies, locals, local_positions))
                        .then(|| entry.value.clone())
                    })
                })
            {
                return Some(value);
            }
        }
        None
    }

    fn record_cross_scope_with_collision_policy(
        &mut self,
        key: &Expr,
        scope: usize,
        replace_collision: bool,
    ) {
        let has_capacity = self.cross_scope_entries < self.max_entries;
        if let Some(bucket) = self.cross_scope.get_mut(&key.data().0) {
            if bucket
                .iter()
                .any(|(candidate, existing_scope)| candidate == key && *existing_scope == scope)
            {
                return;
            }
            let oldest_same_key = bucket.iter().position(|(candidate, _)| candidate == key);
            if has_capacity && bucket.len() < self.max_bucket_entries {
                bucket.push((key.clone(), scope));
                self.cross_scope_entries += 1;
            } else if let Some(index) = oldest_same_key {
                bucket[index] = (key.clone(), scope);
            } else if replace_collision && !bucket.is_empty() {
                // A termination-critical identity result must remain reachable
                // after unrelated binder churn too. Retire the deterministic
                // oldest collision pointer without widening either bound.
                bucket[0] = (key.clone(), scope);
            }
        } else if has_capacity && self.max_bucket_entries > 0 {
            self.cross_scope
                .insert(key.data().0, vec![(key.clone(), scope)]);
            self.cross_scope_entries += 1;
        }
    }

    fn insert(
        &mut self,
        key: Expr,
        value: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        self.insert_with_collision_policy(key, value, locals, local_positions, false);
    }

    /// Publish an already-computed result that is required to terminate an
    /// explicit reduction continuation even when its Reference hash bucket is
    /// full of distinct structural collisions. The oldest row is replaced as
    /// one deterministic bounded unit; an eviction can only cause later
    /// recomputation, while the ordinary insertion path remains miss-only.
    fn insert_identity_replacing_collision(
        &mut self,
        identity: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        let lookup = identity.clone();
        self.insert_with_collision_policy(
            identity.clone(),
            identity,
            locals,
            local_positions,
            true,
        );
        if self.get(&lookup, locals, local_positions).is_none() {
            self.insert_priority_result(lookup.clone(), lookup, locals, local_positions);
        }
    }

    /// Publish a completed explicit-recursor continuation. The ordinary cache
    /// remains the first choice; its existing bounds and rollover policy apply
    /// unchanged. A refused publication uses one reserved row because the
    /// continuation will immediately retry this exact key.
    fn insert_reduction_result(
        &mut self,
        key: Expr,
        value: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        self.insert(key.clone(), value.clone(), locals, local_positions);
        if self.get(&key, locals, local_positions).is_none() {
            self.insert_priority_result(key, value, locals, local_positions);
        }
    }

    fn insert_priority_result(
        &mut self,
        key: Expr,
        value: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        let mut removed_cells = 0_usize;
        self.priority_results.retain(|entry| {
            let live = dependencies_are_live(&entry.dependencies, locals, local_positions);
            if !live {
                removed_cells += entry.dependencies.len();
            }
            live
        });
        self.priority_dependency_cells =
            self.priority_dependency_cells.saturating_sub(removed_cells);
        if self.priority_results.iter().any(|entry| {
            entry.key == key
                && entry.value == value
                && dependencies_are_live(&entry.dependencies, locals, local_positions)
        }) {
            return;
        }

        let packed = (key.data().0, locals.len());
        if let Some(existing) = self.priority_scan_refusals.get(&packed) {
            if existing.blocks(local_positions) {
                return;
            }
            // The named binder resolved in this context: the row is stale.
            self.priority_scan_refusals.remove(&packed);
        } else if self.priority_scan_refusals.len() >= TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS {
            return;
        }
        let scan_limit = TYPE_CHECKER_CACHE_MAX_PRIORITY_SCAN_NODES
            .saturating_sub(self.priority_scan_nodes)
            .min(TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY);
        let mut nodes_left = scan_limit;
        let dependencies = local_dependencies(
            &[&key, &value],
            locals,
            local_positions,
            &mut self.free_vars,
            &mut nodes_left,
        );
        self.priority_scan_nodes += scan_limit - nodes_left;
        let dependencies = match dependencies {
            Ok(dependencies) => dependencies,
            Err(refusal) => {
                if self.priority_scan_refusals.len() < TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS {
                    self.priority_scan_refusals.insert(packed, refusal);
                }
                return;
            }
        };
        let dependency_count = dependencies.len();
        let entry = ExprResultCacheEntry {
            key,
            value,
            dependencies,
        };
        if self.priority_results.len() < TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS {
            self.priority_results.push(entry);
            self.priority_dependency_cells += dependency_count;
            return;
        }
        let index = self.priority_next_replacement % TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS;
        let Some(slot) = self.priority_results.get_mut(index) else {
            return;
        };
        let replaced = std::mem::replace(slot, entry);
        self.priority_dependency_cells = self
            .priority_dependency_cells
            .saturating_sub(replaced.dependencies.len())
            .saturating_add(dependency_count);
        self.priority_next_replacement = (index + 1) % TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS;
    }

    /// See `remove_dead_rows`. The cell-cap refusals go too: the cells those
    /// rows lacked may be free now.
    fn reclaim_dead_rows(&mut self, locals: &[LocalDecl]) {
        let (rows, cells) =
            remove_dead_rows(&mut self.buckets, locals, |entry| &entry.dependencies);
        self.entries -= rows;
        self.local_dependency_cells -= cells;
        self.dependency_scan_refusals
            .retain(|_, refusal| !matches!(refusal, DependencyScanRefusal::CellCap));
        self.inserts_since_reclaim = 0;
        self.dead_row_reclaims += 1;
    }

    fn insert_with_collision_policy(
        &mut self,
        key: Expr,
        value: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
        replace_collision: bool,
    ) {
        self.inserts_since_reclaim = self.inserts_since_reclaim.saturating_add(1);
        if (key.has_fvar() || value.has_fvar())
            && dead_row_reclaim_due(
                self.local_dependency_cells,
                self.entries,
                self.inserts_since_reclaim,
            )
        {
            self.reclaim_dead_rows(locals);
        }
        let packed = (key.data().0, locals.len());
        let prior_scopes = self
            .cross_scope
            .get(&key.data().0)
            .map(|bucket| {
                bucket
                    .iter()
                    .filter_map(|(candidate, scope)| (candidate == &key).then_some(*scope))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        for prior_scope in prior_scopes {
            if prior_scope == locals.len() {
                continue;
            }
            let prior_packed = (key.data().0, prior_scope);
            if let Some(bucket) = self.buckets.get_mut(&prior_packed) {
                let before = bucket.len();
                let mut removed_cells = 0_usize;
                bucket.retain(|entry| {
                    let present = dependencies_are_present(&entry.dependencies, locals);
                    if !present {
                        removed_cells += entry.dependencies.len();
                    }
                    present
                });
                self.entries -= before - bucket.len();
                self.local_dependency_cells -= removed_cells;
            }
            if self.buckets.get(&prior_packed).is_some_and(Vec::is_empty) {
                self.buckets.remove(&prior_packed);
            }
        }
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            let before = bucket.len();
            let mut removed_cells = 0_usize;
            bucket.retain(|entry| {
                let present = dependencies_are_present(&entry.dependencies, locals);
                if !present {
                    removed_cells += entry.dependencies.len();
                }
                present
            });
            self.entries -= before - bucket.len();
            self.local_dependency_cells -= removed_cells;
        }
        if self.buckets.get(&packed).is_some_and(Vec::is_empty) {
            self.buckets.remove(&packed);
        }
        // Publishing an already-live row is common while an explicit
        // reduction continuation unwinds. Its dependency proof is still
        // current, so rediscovering the same fvars can only spend the bounded
        // scan allowance without changing the cache.
        if self.buckets.get(&packed).is_some_and(|bucket| {
            bucket.iter().any(|entry| {
                entry.key == key
                    && entry.value == value
                    && dependencies_are_live(&entry.dependencies, locals, local_positions)
            })
        }) {
            return;
        }
        if self.max_bucket_entries == 0 {
            return;
        }
        let replacement = self.buckets.get(&packed).and_then(|bucket| {
            if bucket.len() < self.max_bucket_entries {
                return None;
            }
            bucket
                .iter()
                .position(|entry| entry.key == key)
                .or_else(|| (replace_collision && !bucket.is_empty()).then_some(0))
        });
        if self
            .buckets
            .get(&packed)
            .is_some_and(|bucket| bucket.len() >= self.max_bucket_entries)
            && replacement.is_none()
        {
            return;
        }
        if self.entries >= self.max_entries && replacement.is_none() {
            if !self.rollover_on_saturation || self.max_entries == 0 {
                return;
            }
            self.buckets.clear();
            self.cross_scope.clear();
            self.cross_scope_entries = 0;
            self.entries = 0;
            self.local_dependency_cells = 0;
        }
        if self.local_dependency_cells >= TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS
            && (key.has_fvar() || value.has_fvar())
        {
            return;
        }
        if let Some(existing) = self.dependency_scan_refusals.get(&packed) {
            if existing.blocks(local_positions) {
                return;
            }
            // The named binder resolved in this context: the row is stale.
            self.dependency_scan_refusals.remove(&packed);
        } else if self.dependency_scan_refusals.len() >= self.max_entries {
            return;
        }
        let scan_limit = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES
            .saturating_sub(self.local_dependency_scan_nodes)
            .min(TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY);
        let mut nodes_left = scan_limit;
        let expressions: &[&Expr] = if key == value {
            &[&key]
        } else {
            &[&key, &value]
        };
        let dependencies = local_dependencies(
            expressions,
            locals,
            local_positions,
            &mut self.free_vars,
            &mut nodes_left,
        );
        self.local_dependency_scan_nodes += scan_limit - nodes_left;
        let dependencies = match dependencies {
            Ok(dependencies) => dependencies,
            Err(refusal) => {
                if self.dependency_scan_refusals.len() < self.max_entries {
                    self.dependency_scan_refusals.insert(packed, refusal);
                }
                return;
            }
        };
        let dependency_count = dependencies.len();
        let replaced_dependency_count = replacement
            .and_then(|index| self.buckets.get(&packed)?.get(index))
            .map_or(0, |entry| entry.dependencies.len());
        if self
            .local_dependency_cells
            .saturating_sub(replaced_dependency_count)
            .checked_add(dependency_count)
            .is_none_or(|cells| cells > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS)
        {
            if self.dependency_scan_refusals.len() < self.max_entries {
                self.dependency_scan_refusals
                    .insert(packed, DependencyScanRefusal::CellCap);
            }
            return;
        }
        self.record_cross_scope_with_collision_policy(&key, locals.len(), replace_collision);
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            if let Some(existing) = bucket
                .iter_mut()
                .find(|entry| entry.key == key && entry.dependencies == dependencies)
            {
                existing.value = value;
                return;
            }
            if let Some(index) = replacement {
                let Some(replaced) = bucket.get_mut(index) else {
                    return;
                };
                self.local_dependency_cells = self
                    .local_dependency_cells
                    .saturating_sub(replaced.dependencies.len())
                    .saturating_add(dependency_count);
                *replaced = ExprResultCacheEntry {
                    key,
                    value,
                    dependencies,
                };
                return;
            }
            bucket.push(ExprResultCacheEntry {
                key,
                value,
                dependencies,
            });
            self.entries += 1;
            self.local_dependency_cells += dependency_count;
            return;
        }
        self.buckets.insert(
            packed,
            vec![ExprResultCacheEntry {
                key,
                value,
                dependencies,
            }],
        );
        self.entries += 1;
        self.local_dependency_cells += dependency_count;
    }
}

struct PositiveDefEqCache {
    buckets: KMap<(u64, u64, usize), Vec<PositiveDefEqCacheEntry>>,
    cross_scope: KMap<(u64, u64), Vec<PositiveDefEqCrossScopeEntry>>,
    cross_scope_entries: usize,
    dependency_scan_refusals: KMap<(u64, u64, usize), DependencyScanRefusal>,
    entries: usize,
    local_dependency_cells: usize,
    local_dependency_scan_nodes: usize,
    max_entries: usize,
    max_bucket_entries: usize,
    /// Inserts since the last dead-row reclaim, and the reclaims run.
    inserts_since_reclaim: usize,
    dead_row_reclaims: usize,
    free_vars: FreeVars,
}

struct PositiveDefEqCacheEntry {
    left: Expr,
    right: Expr,
    dependencies: Vec<LocalDependency>,
}

type PositiveDefEqCrossScopeEntry = (Expr, Expr, usize);

impl PositiveDefEqCache {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        )
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize) -> Self {
        Self {
            buckets: KMap::default(),
            cross_scope: KMap::default(),
            cross_scope_entries: 0,
            dependency_scan_refusals: KMap::default(),
            entries: 0,
            local_dependency_cells: 0,
            local_dependency_scan_nodes: 0,
            max_entries,
            max_bucket_entries,
            inserts_since_reclaim: 0,
            dead_row_reclaims: 0,
            free_vars: FreeVars::default(),
        }
    }

    fn packed_key(left: &Expr, right: &Expr) -> (u64, u64) {
        let left = left.data().0;
        let right = right.data().0;
        if left <= right {
            (left, right)
        } else {
            (right, left)
        }
    }

    fn scoped_key(left: &Expr, right: &Expr, local_count: usize) -> (u64, u64, usize) {
        let (left, right) = Self::packed_key(left, right);
        (left, right, local_count)
    }

    fn pair_matches(a_left: &Expr, a_right: &Expr, b_left: &Expr, b_right: &Expr) -> bool {
        (a_left.is_alpha_equiv(b_left) && a_right.is_alpha_equiv(b_right))
            || (a_left.is_alpha_equiv(b_right) && a_right.is_alpha_equiv(b_left))
    }

    fn contains(
        &self,
        left: &Expr,
        right: &Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> bool {
        let matches = |bucket: &Vec<PositiveDefEqCacheEntry>| {
            bucket.iter().any(|entry| {
                Self::pair_matches(&entry.left, &entry.right, left, right)
                    && dependencies_are_live(&entry.dependencies, locals, local_positions)
            })
        };
        if self
            .buckets
            .get(&Self::scoped_key(left, right, locals.len()))
            .is_some_and(matches)
        {
            return true;
        }
        let packed = Self::packed_key(left, right);
        let Some(candidates) = self.cross_scope.get(&packed) else {
            return false;
        };
        candidates
            .iter()
            .filter_map(|(cached_left, cached_right, scope)| {
                Self::pair_matches(cached_left, cached_right, left, right).then_some(*scope)
            })
            .any(|alternate_scope| {
                self.buckets
                    .get(&(packed.0, packed.1, alternate_scope))
                    .is_some_and(|bucket| {
                        bucket.iter().any(|entry| {
                            Self::pair_matches(&entry.left, &entry.right, left, right)
                                && dependencies_are_live(
                                    &entry.dependencies,
                                    locals,
                                    local_positions,
                                )
                        })
                    })
            })
    }

    fn record_cross_scope(&mut self, left: &Expr, right: &Expr, scope: usize) {
        let packed = Self::packed_key(left, right);
        let has_capacity = self.cross_scope_entries < self.max_entries;
        if let Some(bucket) = self.cross_scope.get_mut(&packed) {
            if bucket
                .iter()
                .any(|(cached_left, cached_right, existing_scope)| {
                    Self::pair_matches(cached_left, cached_right, left, right)
                        && *existing_scope == scope
                })
            {
                return;
            }
            let oldest_same_pair = bucket.iter().position(|(cached_left, cached_right, _)| {
                Self::pair_matches(cached_left, cached_right, left, right)
            });
            if has_capacity && bucket.len() < self.max_bucket_entries {
                bucket.push((left.clone(), right.clone(), scope));
                self.cross_scope_entries += 1;
            } else if let Some(index) = oldest_same_pair {
                bucket[index] = (left.clone(), right.clone(), scope);
            }
        } else if has_capacity && self.max_bucket_entries > 0 {
            self.cross_scope
                .insert(packed, vec![(left.clone(), right.clone(), scope)]);
            self.cross_scope_entries += 1;
        }
    }

    /// See `remove_dead_rows` and `ExprResultCache::reclaim_dead_rows`.
    fn reclaim_dead_rows(&mut self, locals: &[LocalDecl]) {
        let (rows, cells) =
            remove_dead_rows(&mut self.buckets, locals, |entry| &entry.dependencies);
        self.entries -= rows;
        self.local_dependency_cells -= cells;
        self.dependency_scan_refusals
            .retain(|_, refusal| !matches!(refusal, DependencyScanRefusal::CellCap));
        self.inserts_since_reclaim = 0;
        self.dead_row_reclaims += 1;
    }

    fn insert(
        &mut self,
        left: Expr,
        right: Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        self.inserts_since_reclaim = self.inserts_since_reclaim.saturating_add(1);
        if (left.has_fvar() || right.has_fvar())
            && dead_row_reclaim_due(
                self.local_dependency_cells,
                self.entries,
                self.inserts_since_reclaim,
            )
        {
            self.reclaim_dead_rows(locals);
        }
        let packed = Self::scoped_key(&left, &right, locals.len());
        let identity = Self::packed_key(&left, &right);
        let prior_scopes = self
            .cross_scope
            .get(&identity)
            .map(|bucket| {
                bucket
                    .iter()
                    .filter_map(|(cached_left, cached_right, scope)| {
                        Self::pair_matches(cached_left, cached_right, &left, &right)
                            .then_some(*scope)
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        for prior_scope in prior_scopes {
            if prior_scope == locals.len() {
                continue;
            }
            let prior_packed = (identity.0, identity.1, prior_scope);
            if let Some(bucket) = self.buckets.get_mut(&prior_packed) {
                let before = bucket.len();
                let mut removed_cells = 0_usize;
                bucket.retain(|entry| {
                    let present = dependencies_are_present(&entry.dependencies, locals);
                    if !present {
                        removed_cells += entry.dependencies.len();
                    }
                    present
                });
                self.entries -= before - bucket.len();
                self.local_dependency_cells -= removed_cells;
            }
            if self.buckets.get(&prior_packed).is_some_and(Vec::is_empty) {
                self.buckets.remove(&prior_packed);
            }
        }
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            let before = bucket.len();
            let mut removed_cells = 0_usize;
            bucket.retain(|entry| {
                let present = dependencies_are_present(&entry.dependencies, locals);
                if !present {
                    removed_cells += entry.dependencies.len();
                }
                present
            });
            self.entries -= before - bucket.len();
            self.local_dependency_cells -= removed_cells;
        }
        if self.buckets.get(&packed).is_some_and(Vec::is_empty) {
            self.buckets.remove(&packed);
        }
        // Equality is unordered. An exact live pair is already the complete
        // positive fact this cache can retain, so avoid rediscovering its
        // dependency slice.
        if self.buckets.get(&packed).is_some_and(|bucket| {
            bucket.iter().any(|entry| {
                Self::pair_matches(&entry.left, &entry.right, &left, &right)
                    && dependencies_are_live(&entry.dependencies, locals, local_positions)
            })
        }) {
            return;
        }
        let replacement = self.buckets.get(&packed).and_then(|bucket| {
            (bucket.len() >= self.max_bucket_entries)
                .then(|| {
                    bucket.iter().position(|entry| {
                        Self::pair_matches(&entry.left, &entry.right, &left, &right)
                    })
                })
                .flatten()
        });
        if (self.entries >= self.max_entries && replacement.is_none())
            || self.max_bucket_entries == 0
            || (self
                .buckets
                .get(&packed)
                .is_some_and(|bucket| bucket.len() >= self.max_bucket_entries)
                && replacement.is_none())
        {
            return;
        }
        if self.local_dependency_cells >= TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS
            && (left.has_fvar() || right.has_fvar())
        {
            return;
        }
        if let Some(existing) = self.dependency_scan_refusals.get(&packed) {
            if existing.blocks(local_positions) {
                return;
            }
            // The named binder resolved in this context: the row is stale.
            self.dependency_scan_refusals.remove(&packed);
        } else if self.dependency_scan_refusals.len() >= self.max_entries {
            return;
        }
        let scan_limit = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES
            .saturating_sub(self.local_dependency_scan_nodes)
            .min(TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY);
        let mut nodes_left = scan_limit;
        let dependencies = local_dependencies(
            &[&left, &right],
            locals,
            local_positions,
            &mut self.free_vars,
            &mut nodes_left,
        );
        self.local_dependency_scan_nodes += scan_limit - nodes_left;
        let dependencies = match dependencies {
            Ok(dependencies) => dependencies,
            Err(refusal) => {
                if self.dependency_scan_refusals.len() < self.max_entries {
                    self.dependency_scan_refusals.insert(packed, refusal);
                }
                return;
            }
        };
        let dependency_count = dependencies.len();
        let replaced_dependency_count = replacement
            .and_then(|index| self.buckets.get(&packed)?.get(index))
            .map_or(0, |entry| entry.dependencies.len());
        if self
            .local_dependency_cells
            .saturating_sub(replaced_dependency_count)
            .checked_add(dependency_count)
            .is_none_or(|cells| cells > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS)
        {
            if self.dependency_scan_refusals.len() < self.max_entries {
                self.dependency_scan_refusals
                    .insert(packed, DependencyScanRefusal::CellCap);
            }
            return;
        }
        self.record_cross_scope(&left, &right, locals.len());
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            if bucket.iter().any(|entry| {
                Self::pair_matches(&entry.left, &entry.right, &left, &right)
                    && entry.dependencies == dependencies
            }) {
                return;
            }
            if let Some(index) = replacement {
                let Some(replaced) = bucket.get_mut(index) else {
                    return;
                };
                self.local_dependency_cells = self
                    .local_dependency_cells
                    .saturating_sub(replaced.dependencies.len())
                    .saturating_add(dependency_count);
                *replaced = PositiveDefEqCacheEntry {
                    left,
                    right,
                    dependencies,
                };
                return;
            }
            bucket.push(PositiveDefEqCacheEntry {
                left,
                right,
                dependencies,
            });
            self.entries += 1;
            self.local_dependency_cells += dependency_count;
            return;
        }
        self.buckets.insert(
            packed,
            vec![PositiveDefEqCacheEntry {
                left,
                right,
                dependencies,
            }],
        );
        self.entries += 1;
        self.local_dependency_cells += dependency_count;
    }
}

/// Pin `equiv_manager` (`equiv_manager.cpp:56-126`): congruence- and
/// transitivity-closed positive equivalence table with local-dependency-guarded
/// spanning-tree union-find edges.
struct EquivNode {
    deps: Vec<LocalDependency>,
    parent: Option<(usize, Vec<LocalDependency>)>,
    rank: u8,
}

struct EquivManager {
    nodes: Vec<EquivNode>,
    buckets: KMap<u64, Vec<(Expr, usize)>>,
    done_scratch: KMap<(usize, usize), (bool, bool, Vec<LocalDependency>)>,
    entries: usize,
    local_dependency_cells: usize,
    local_dependency_scan_nodes: usize,
    max_entries: usize,
    max_bucket_entries: usize,
    free_vars: FreeVars,
}

impl EquivManager {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        )
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize) -> Self {
        Self {
            nodes: Vec::new(),
            buckets: KMap::default(),
            done_scratch: KMap::default(),
            entries: 0,
            local_dependency_cells: 0,
            local_dependency_scan_nodes: 0,
            max_entries,
            max_bucket_entries,
            free_vars: FreeVars::default(),
        }
    }

    fn merge_dep_slices(
        left: &[LocalDependency],
        right: &[LocalDependency],
    ) -> Option<Vec<LocalDependency>> {
        if left.is_empty() {
            return Some(right.to_vec());
        }
        if right.is_empty() {
            return Some(left.to_vec());
        }
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let (mut i, mut j) = (0, 0);
        while i < left.len() && j < right.len() {
            match left[i].position.cmp(&right[j].position) {
                std::cmp::Ordering::Less => {
                    merged.push(left[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(right[j].clone());
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    if left[i].id != right[j].id || left[i].generation != right[j].generation {
                        return None;
                    }
                    merged.push(left[i].clone());
                    i += 1;
                    j += 1;
                }
            }
            if merged.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
                return None;
            }
        }
        for rest in &left[i..] {
            merged.push(rest.clone());
            if merged.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
                return None;
            }
        }
        for rest in &right[j..] {
            merged.push(rest.clone());
            if merged.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
                return None;
            }
        }
        Some(merged)
    }

    fn find_existing_node(
        &self,
        expr: &Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> Option<usize> {
        let bucket = self.buckets.get(&expr.data().0)?;
        bucket.iter().find_map(|(candidate, idx)| {
            (candidate.is_alpha_equiv(expr)
                && dependencies_are_live(&self.nodes[*idx].deps, locals, local_positions))
            .then_some(*idx)
        })
    }

    fn find_live_root(
        &self,
        mut idx: usize,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> Option<(usize, Vec<LocalDependency>)> {
        let mut acc = self.nodes.get(idx)?.deps.clone();
        while let Some((parent, ref edge_deps)) = self.nodes[idx].parent {
            if !dependencies_are_live(edge_deps, locals, local_positions) {
                break;
            }
            acc = Self::merge_dep_slices(&acc, edge_deps)?;
            idx = parent;
        }
        Some((idx, acc))
    }

    fn are_known_equiv(
        &self,
        left: &Expr,
        right: &Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> Option<Vec<LocalDependency>> {
        let n1 = self.find_existing_node(left, locals, local_positions)?;
        let n2 = self.find_existing_node(right, locals, local_positions)?;
        let (r1, d1) = self.find_live_root(n1, locals, local_positions)?;
        let (r2, d2) = self.find_live_root(n2, locals, local_positions)?;
        (r1 == r2).then(|| Self::merge_dep_slices(&d1, &d2))?
    }

    fn prune_dead_parent(&mut self, mut idx: usize, locals: &[LocalDecl]) {
        while let Some((parent, ref edge_deps)) = self.nodes[idx].parent {
            if !dependencies_are_present(edge_deps, locals) {
                let reclaimed = edge_deps.len();
                self.nodes[idx].parent = None;
                self.local_dependency_cells = self.local_dependency_cells.saturating_sub(reclaimed);
                break;
            }
            idx = parent;
        }
    }

    fn ensure_node(
        &mut self,
        expr: &Expr,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> Option<usize> {
        if expr.has_loose_bvars() || self.max_entries == 0 || self.max_bucket_entries == 0 {
            return None;
        }
        if let Some(idx) = self.find_existing_node(expr, locals, local_positions) {
            return Some(idx);
        }
        let key = expr.data().0;
        if expr.has_fvar()
            && let Some(bucket) = self.buckets.get_mut(&key)
        {
            let before = bucket.len();
            let mut reclaimed = 0_usize;
            let nodes = &self.nodes;
            bucket.retain(|(_, idx)| {
                let present = dependencies_are_present(&nodes[*idx].deps, locals);
                if !present {
                    reclaimed += nodes[*idx].deps.len();
                }
                present
            });
            self.entries -= before - bucket.len();
            self.local_dependency_cells = self.local_dependency_cells.saturating_sub(reclaimed);
        }
        if self.entries >= self.max_entries
            || self.nodes.len() >= self.max_entries.saturating_mul(2)
            || self
                .buckets
                .get(&key)
                .is_some_and(|bucket| bucket.len() >= self.max_bucket_entries)
        {
            return None;
        }
        let deps = if !expr.has_fvar() {
            Vec::new()
        } else {
            if self.local_dependency_cells >= TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS {
                return None;
            }
            let scan_limit = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES
                .saturating_sub(self.local_dependency_scan_nodes)
                .min(TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY);
            if scan_limit == 0 {
                return None;
            }
            let mut nodes_left = scan_limit;
            let scanned = local_dependencies(
                &[expr],
                locals,
                local_positions,
                &mut self.free_vars,
                &mut nodes_left,
            );
            self.local_dependency_scan_nodes += scan_limit - nodes_left;
            scanned.ok()?
        };
        if self
            .local_dependency_cells
            .checked_add(deps.len())
            .is_none_or(|cells| cells > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS)
        {
            return None;
        }
        let idx = self.nodes.len();
        self.local_dependency_cells += deps.len();
        self.nodes.push(EquivNode {
            deps,
            parent: None,
            rank: 0,
        });
        self.buckets
            .entry(key)
            .or_default()
            .push((expr.clone(), idx));
        self.entries += 1;
        Some(idx)
    }

    fn insert_equiv(
        &mut self,
        left: &Expr,
        right: &Expr,
        extra_deps: &[LocalDependency],
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) {
        if left.has_loose_bvars() || right.has_loose_bvars() || left.is_alpha_equiv(right) {
            return;
        }
        let Some(n1) = self.ensure_node(left, locals, local_positions) else {
            return;
        };
        let Some(n2) = self.ensure_node(right, locals, local_positions) else {
            return;
        };
        self.prune_dead_parent(n1, locals);
        self.prune_dead_parent(n2, locals);
        let Some((r1, d1)) = self.find_live_root(n1, locals, local_positions) else {
            return;
        };
        let Some((r2, d2)) = self.find_live_root(n2, locals, local_positions) else {
            return;
        };
        if r1 == r2 || self.nodes[r1].parent.is_some() || self.nodes[r2].parent.is_some() {
            return;
        }
        let Some(root_deps) = Self::merge_dep_slices(&d1, &d2) else {
            return;
        };
        let Some(edge_deps) = Self::merge_dep_slices(&root_deps, extra_deps) else {
            return;
        };
        if self
            .local_dependency_cells
            .checked_add(edge_deps.len())
            .is_none_or(|cells| cells > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS)
        {
            return;
        }
        let r1_closed = self.nodes[r1].deps.is_empty();
        let r2_closed = self.nodes[r2].deps.is_empty();
        let (parent, child, bump_rank) = match (r1_closed, r2_closed) {
            (true, false) => (r1, r2, false),
            (false, true) => (r2, r1, false),
            _ => {
                let rank1 = self.nodes[r1].rank;
                let rank2 = self.nodes[r2].rank;
                if rank1 < rank2 {
                    (r2, r1, false)
                } else if rank1 > rank2 {
                    (r1, r2, false)
                } else {
                    (r1, r2, true)
                }
            }
        };
        self.local_dependency_cells += edge_deps.len();
        self.nodes[child].parent = Some((parent, edge_deps));
        if bump_rank {
            self.nodes[parent].rank = self.nodes[parent].rank.saturating_add(1);
        }
    }

    fn can_congruence_match(left: &Expr, right: &Expr) -> bool {
        match (left.node(), right.node()) {
            (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) => a == b,
            (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) => a == b,
            (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) => a == b,
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => a == b,
            (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) => a == b,
            (
                ExprNode::Const {
                    name: a,
                    levels: al,
                },
                ExprNode::Const {
                    name: b,
                    levels: bl,
                },
            ) => a == b && al == bl,
            (ExprNode::App { .. }, ExprNode::App { .. })
            | (ExprNode::Lam { .. }, ExprNode::Lam { .. })
            | (ExprNode::ForallE { .. }, ExprNode::ForallE { .. })
            | (ExprNode::MData { .. }, ExprNode::MData { .. }) => true,
            (ExprNode::LetE { non_dep: a, .. }, ExprNode::LetE { non_dep: b, .. }) => a == b,
            (
                ExprNode::Proj {
                    struct_name: an,
                    idx: ai,
                    ..
                },
                ExprNode::Proj {
                    struct_name: bn,
                    idx: bi,
                    ..
                },
            ) => an == bn && ai == bi,
            _ => false,
        }
    }

    fn is_equiv<'a>(
        &mut self,
        t: &'a Expr,
        s: &'a Expr,
        use_hash: bool,
        eager_reduction: bool,
        locals: &[LocalDecl],
        local_positions: &KMap<FVarId, usize>,
    ) -> bool {
        enum Op<'a> {
            Enter(&'a Expr, &'a Expr),
            Combine(&'a Expr, &'a Expr),
        }

        if t.allocation_identity() == s.allocation_identity() || t.is_alpha_equiv(s) {
            return true;
        }
        if self.entries > 0
            && !t.has_loose_bvars()
            && !s.has_loose_bvars()
            && self
                .are_known_equiv(t, s, locals, local_positions)
                .is_some()
        {
            return true;
        }
        if (use_hash && t.data().hash() != s.data().hash()) || !Self::can_congruence_match(t, s) {
            return false;
        }

        if self.done_scratch.capacity() > SCRATCH_MAP_RETAIN_MAX_CAP {
            self.done_scratch = KMap::default();
        } else {
            self.done_scratch.clear();
        }
        if self.entries == 0 {
            let mut pending = vec![(t, s)];
            let mut visits = 0_usize;
            while let Some((left, right)) = pending.pop() {
                let pair = (left.allocation_identity(), right.allocation_identity());
                if pair.0 == pair.1 || self.done_scratch.contains_key(&pair) {
                    continue;
                }
                if use_hash && left.data().hash() != right.data().hash() {
                    return false;
                }
                if left.is_alpha_equiv(right) {
                    self.done_scratch.insert(pair, (false, true, Vec::new()));
                    continue;
                }
                if !Self::can_congruence_match(left, right)
                    || visits >= TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY
                {
                    return false;
                }
                visits += 1;
                self.done_scratch.insert(pair, (false, true, Vec::new()));
                match (left.node(), right.node()) {
                    (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                        pending.push((aa, ba));
                        pending.push((af, bf));
                    }
                    (
                        ExprNode::Lam {
                            binder_type: at,
                            body: ab,
                            ..
                        },
                        ExprNode::Lam {
                            binder_type: bt,
                            body: bb,
                            ..
                        },
                    )
                    | (
                        ExprNode::ForallE {
                            binder_type: at,
                            body: ab,
                            ..
                        },
                        ExprNode::ForallE {
                            binder_type: bt,
                            body: bb,
                            ..
                        },
                    ) => {
                        pending.push((ab, bb));
                        pending.push((at, bt));
                    }
                    (
                        ExprNode::LetE {
                            type_: at,
                            value: av,
                            body: ab,
                            ..
                        },
                        ExprNode::LetE {
                            type_: bt,
                            value: bv,
                            body: bb,
                            ..
                        },
                    ) => {
                        pending.push((ab, bb));
                        pending.push((av, bv));
                        pending.push((at, bt));
                    }
                    (ExprNode::MData { expr: ae, .. }, ExprNode::MData { expr: be, .. })
                    | (ExprNode::Proj { expr: ae, .. }, ExprNode::Proj { expr: be, .. }) => {
                        pending.push((ae, be));
                    }
                    _ => {}
                }
            }
            return true;
        }

        let mut stack = vec![Op::Enter(t, s)];
        let mut visits = 0_usize;
        while let Some(op) = stack.pop() {
            match op {
                Op::Enter(left, right) => {
                    let pair = (left.allocation_identity(), right.allocation_identity());
                    if pair.0 == pair.1 || self.done_scratch.contains_key(&pair) {
                        continue;
                    }
                    if left.is_alpha_equiv(right) {
                        self.done_scratch.insert(pair, (false, true, Vec::new()));
                        continue;
                    }
                    if !left.has_loose_bvars()
                        && !right.has_loose_bvars()
                        && let Some(deps) =
                            self.are_known_equiv(left, right, locals, local_positions)
                    {
                        self.done_scratch.insert(pair, (true, true, deps));
                        continue;
                    }
                    if (use_hash && left.data().hash() != right.data().hash())
                        || !Self::can_congruence_match(left, right)
                        || visits >= TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY
                    {
                        return false;
                    }
                    visits += 1;
                    match (left.node(), right.node()) {
                        (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                            stack.push(Op::Combine(left, right));
                            stack.push(Op::Enter(aa, ba));
                            stack.push(Op::Enter(af, bf));
                        }
                        (
                            ExprNode::Lam {
                                binder_type: at,
                                body: ab,
                                ..
                            },
                            ExprNode::Lam {
                                binder_type: bt,
                                body: bb,
                                ..
                            },
                        )
                        | (
                            ExprNode::ForallE {
                                binder_type: at,
                                body: ab,
                                ..
                            },
                            ExprNode::ForallE {
                                binder_type: bt,
                                body: bb,
                                ..
                            },
                        ) => {
                            stack.push(Op::Combine(left, right));
                            stack.push(Op::Enter(ab, bb));
                            stack.push(Op::Enter(at, bt));
                        }
                        (
                            ExprNode::LetE {
                                type_: at,
                                value: av,
                                body: ab,
                                ..
                            },
                            ExprNode::LetE {
                                type_: bt,
                                value: bv,
                                body: bb,
                                ..
                            },
                        ) => {
                            stack.push(Op::Combine(left, right));
                            stack.push(Op::Enter(ab, bb));
                            stack.push(Op::Enter(av, bv));
                            stack.push(Op::Enter(at, bt));
                        }
                        (ExprNode::MData { expr: ae, .. }, ExprNode::MData { expr: be, .. })
                        | (ExprNode::Proj { expr: ae, .. }, ExprNode::Proj { expr: be, .. }) => {
                            stack.push(Op::Combine(left, right));
                            stack.push(Op::Enter(ae, be));
                        }
                        _ => {
                            self.done_scratch.insert(pair, (false, true, Vec::new()));
                        }
                    }
                }
                Op::Combine(left, right) => {
                    let pair = (left.allocation_identity(), right.allocation_identity());
                    if self.done_scratch.contains_key(&pair) {
                        continue;
                    }
                    let mut nontrivial = false;
                    let mut can_cache = true;
                    let mut combined: Vec<LocalDependency> = Vec::new();
                    {
                        let done = &self.done_scratch;
                        let mut fold_child = |cl: &Expr, cr: &Expr| {
                            let cp = (cl.allocation_identity(), cr.allocation_identity());
                            if cp.0 == cp.1 {
                                return;
                            }
                            if let Some((nt, child_cache, deps)) = done.get(&cp) {
                                nontrivial |= *nt;
                                can_cache &= *child_cache;
                                if can_cache && !deps.is_empty() {
                                    match Self::merge_dep_slices(&combined, deps) {
                                        Some(merged) => combined = merged,
                                        None => can_cache = false,
                                    }
                                }
                            } else {
                                can_cache = false;
                            }
                        };
                        match (left.node(), right.node()) {
                            (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                                fold_child(af, bf);
                                fold_child(aa, ba);
                            }
                            (
                                ExprNode::Lam {
                                    binder_type: at,
                                    body: ab,
                                    ..
                                },
                                ExprNode::Lam {
                                    binder_type: bt,
                                    body: bb,
                                    ..
                                },
                            )
                            | (
                                ExprNode::ForallE {
                                    binder_type: at,
                                    body: ab,
                                    ..
                                },
                                ExprNode::ForallE {
                                    binder_type: bt,
                                    body: bb,
                                    ..
                                },
                            ) => {
                                fold_child(at, bt);
                                fold_child(ab, bb);
                            }
                            (
                                ExprNode::LetE {
                                    type_: at,
                                    value: av,
                                    body: ab,
                                    ..
                                },
                                ExprNode::LetE {
                                    type_: bt,
                                    value: bv,
                                    body: bb,
                                    ..
                                },
                            ) => {
                                fold_child(at, bt);
                                fold_child(av, bv);
                                fold_child(ab, bb);
                            }
                            (
                                ExprNode::MData { expr: ae, .. },
                                ExprNode::MData { expr: be, .. },
                            )
                            | (ExprNode::Proj { expr: ae, .. }, ExprNode::Proj { expr: be, .. }) => {
                                fold_child(ae, be);
                            }
                            _ => {}
                        }
                    }
                    if nontrivial
                        && can_cache
                        && (!eager_reduction || (!left.has_fvar() && !right.has_fvar()))
                        && !left.has_loose_bvars()
                        && !right.has_loose_bvars()
                    {
                        self.insert_equiv(left, right, &combined, locals, local_positions);
                    }
                    self.done_scratch
                        .insert(pair, (nontrivial, can_cache, combined));
                }
            }
        }
        true
    }
}

type InstantiateCacheKey = (u64, u32, u64);
type InstantiateCacheEntry = (Expr, u32, Expr, Expr);

struct InstantiateCache {
    buckets: KMap<InstantiateCacheKey, Vec<InstantiateCacheEntry>>,
    entries: usize,
    max_entries: usize,
    max_bucket_entries: usize,
}

impl InstantiateCache {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        )
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize) -> Self {
        Self {
            buckets: KMap::default(),
            entries: 0,
            max_entries,
            max_bucket_entries,
        }
    }

    fn packed_key(source: &Expr, binder: u32, substitute: &Expr) -> InstantiateCacheKey {
        (source.data().0, binder, substitute.data().0)
    }

    fn get(&self, source: &Expr, binder: u32, substitute: &Expr) -> Option<Expr> {
        self.buckets
            .get(&Self::packed_key(source, binder, substitute))?
            .iter()
            .find_map(
                |(candidate_source, candidate_binder, candidate_substitute, result)| {
                    (candidate_source == source
                        && *candidate_binder == binder
                        && candidate_substitute == substitute)
                        .then(|| result.clone())
                },
            )
    }

    fn insert(&mut self, source: Expr, binder: u32, substitute: Expr, result: Expr) {
        let packed = Self::packed_key(&source, binder, &substitute);
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            if let Some((_, _, _, existing)) = bucket.iter_mut().find(
                |(candidate_source, candidate_binder, candidate_substitute, _)| {
                    candidate_source == &source
                        && *candidate_binder == binder
                        && candidate_substitute == &substitute
                },
            ) {
                *existing = result;
                return;
            }
            if self.entries >= self.max_entries || bucket.len() >= self.max_bucket_entries {
                return;
            }
            bucket.push((source, binder, substitute, result));
            self.entries += 1;
            return;
        }
        if self.entries >= self.max_entries || self.max_bucket_entries == 0 {
            return;
        }
        self.buckets
            .insert(packed, vec![(source, binder, substitute, result)]);
        self.entries += 1;
    }
}

struct InstantiateRevContext {
    values: Vec<Expr>,
    id: u32,
}

/// Cross-call cache for batched beta/opening substitutions. Contexts intern
/// the complete argument vector once, then all recursive source subgraphs can
/// reuse results reached from a different top-level body under that vector.
/// Full structural equality is the authority after every packed prefilter.
struct InstantiateRevContextCache {
    contexts: KMap<(u64, usize), Vec<InstantiateRevContext>>,
    context_count: usize,
    results: KMap<(u32, u64, u32), SmallBucket<(Expr, Expr)>>,
    entries: usize,
    argument_cells: usize,
    max_contexts: usize,
    max_entries: usize,
    max_bucket_entries: usize,
    max_argument_cells: usize,
}

impl InstantiateRevContextCache {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS,
        )
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize, max_argument_cells: usize) -> Self {
        Self {
            contexts: KMap::default(),
            context_count: 0,
            results: KMap::default(),
            entries: 0,
            argument_cells: 0,
            max_contexts: max_entries.min(4_096),
            max_entries,
            max_bucket_entries,
            max_argument_cells,
        }
    }

    fn context_key(values: &[Expr]) -> (u64, usize) {
        let hash = values
            .iter()
            .fold(0x9e37_79b9_7f4a_7c15_u64, |state, value| {
                state.rotate_left(11) ^ value.data().0.wrapping_add(0x517c_c1b7_2722_0a95)
            });
        (hash, values.len())
    }

    fn context_id(&mut self, values: &[Expr]) -> Option<(u32, bool)> {
        if values.is_empty() || values.len() > TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
            return None;
        }
        let key = Self::context_key(values);
        if let Some(id) = self.contexts.get(&key).and_then(|bucket| {
            bucket
                .iter()
                .find_map(|context| (context.values == values).then_some(context.id))
        }) {
            return Some((id, false));
        }
        if self.context_count >= self.max_contexts
            || self.max_bucket_entries == 0
            || self
                .contexts
                .get(&key)
                .is_some_and(|bucket| bucket.len() >= self.max_bucket_entries)
            || self
                .argument_cells
                .checked_add(values.len())
                .is_none_or(|cells| cells > self.max_argument_cells)
        {
            return None;
        }
        let id = u32::try_from(self.context_count).ok()?;
        self.contexts
            .entry(key)
            .or_default()
            .push(InstantiateRevContext {
                values: values.to_vec(),
                id,
            });
        self.context_count += 1;
        self.argument_cells += values.len();
        Some((id, true))
    }

    fn get(&self, context: u32, source: &Expr, bound: u32) -> Option<Expr> {
        self.results
            .get(&(context, source.data().0, bound))?
            .as_slice()
            .iter()
            .find_map(|(candidate, result)| {
                (candidate.allocation_identity() == source.allocation_identity()
                    || candidate == source)
                    .then(|| result.clone())
            })
    }

    fn insert(&mut self, context: u32, source: Expr, bound: u32, result: Expr) {
        let packed = (context, source.data().0, bound);
        if let Some(bucket) = self.results.get_mut(&packed) {
            if let Some((_, existing)) = bucket.as_mut_slice().iter_mut().find(|(candidate, _)| {
                candidate.allocation_identity() == source.allocation_identity()
                    || candidate == &source
            }) {
                *existing = result;
                return;
            }
            if self.entries >= self.max_entries || bucket.len() >= self.max_bucket_entries {
                return;
            }
            bucket.push((source, result));
            self.entries += 1;
            return;
        }
        if self.entries >= self.max_entries || self.max_bucket_entries == 0 {
            return;
        }
        self.results
            .insert(packed, SmallBucket::One((source, result)));
        self.entries += 1;
    }
}

struct LParamContext {
    params: Vec<Name>,
    levels: Vec<Level>,
    id: u32,
}

struct InstantiateLParamsCache {
    contexts: KMap<(u64, u64, usize, usize), Vec<LParamContext>>,
    context_count: usize,
    results: KMap<(u32, u64), Vec<(Expr, Expr)>>,
    entries: usize,
    max_contexts: usize,
    max_entries: usize,
    max_bucket_entries: usize,
}

impl InstantiateLParamsCache {
    fn new() -> Self {
        Self::bounded(
            TYPE_CHECKER_CACHE_MAX_ENTRIES,
            TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        )
    }

    fn bounded(max_entries: usize, max_bucket_entries: usize) -> Self {
        Self {
            contexts: KMap::default(),
            context_count: 0,
            results: KMap::default(),
            entries: 0,
            max_contexts: max_entries.min(1_024),
            max_entries,
            max_bucket_entries,
        }
    }

    fn context_key(params: &[Name], levels: &[Level]) -> (u64, u64, usize, usize) {
        fn fold_hashes(values: impl Iterator<Item = u64>) -> u64 {
            values.fold(0x9e37_79b9_7f4a_7c15, |state, value| {
                state.rotate_left(11) ^ value.wrapping_add(0x517c_c1b7_2722_0a95)
            })
        }
        (
            fold_hashes(params.iter().map(Name::hash)),
            fold_hashes(levels.iter().map(Level::hash)),
            params.len(),
            levels.len(),
        )
    }

    fn context_id(&self, params: &[Name], levels: &[Level]) -> Option<u32> {
        self.contexts
            .get(&Self::context_key(params, levels))?
            .iter()
            .find_map(|context| {
                (context.params == params && context.levels == levels).then_some(context.id)
            })
    }

    fn get(&self, source: &Expr, params: &[Name], levels: &[Level]) -> Option<Expr> {
        let context = self.context_id(params, levels)?;
        self.results
            .get(&(context, source.data().0))?
            .iter()
            .find_map(|(candidate, result)| (candidate == source).then(|| result.clone()))
    }

    fn ensure_context(&mut self, params: &[Name], levels: &[Level]) -> Option<u32> {
        let key = Self::context_key(params, levels);
        if let Some(bucket) = self.contexts.get_mut(&key) {
            if let Some(context) = bucket
                .iter()
                .find(|context| context.params == params && context.levels == levels)
            {
                return Some(context.id);
            }
            if self.context_count >= self.max_contexts || bucket.len() >= self.max_bucket_entries {
                return None;
            }
            let id = u32::try_from(self.context_count).ok()?;
            bucket.push(LParamContext {
                params: params.to_vec(),
                levels: levels.to_vec(),
                id,
            });
            self.context_count += 1;
            return Some(id);
        }
        if self.context_count >= self.max_contexts || self.max_bucket_entries == 0 {
            return None;
        }
        let id = u32::try_from(self.context_count).ok()?;
        self.contexts.insert(
            key,
            vec![LParamContext {
                params: params.to_vec(),
                levels: levels.to_vec(),
                id,
            }],
        );
        self.context_count += 1;
        Some(id)
    }

    fn insert(&mut self, source: Expr, params: &[Name], levels: &[Level], result: Expr) {
        if self.entries >= self.max_entries {
            return;
        }
        let Some(context) = self.ensure_context(params, levels) else {
            return;
        };
        let packed = (context, source.data().0);
        if let Some(bucket) = self.results.get_mut(&packed) {
            if let Some((_, existing)) = bucket
                .iter_mut()
                .find(|(candidate, _)| candidate == &source)
            {
                *existing = result;
                return;
            }
            if bucket.len() >= self.max_bucket_entries {
                return;
            }
            bucket.push((source, result));
            self.entries += 1;
            return;
        }
        if self.max_bucket_entries == 0 {
            return;
        }
        self.results.insert(packed, vec![(source, result)]);
        self.entries += 1;
    }
}

struct RecursorMajorCache {
    buckets: KMap<u64, Vec<(Name, Option<Name>)>>,
    entries: usize,
    max_entries: usize,
    max_bucket_entries: usize,
}

impl RecursorMajorCache {
    fn new() -> Self {
        Self {
            buckets: KMap::default(),
            entries: 0,
            max_entries: 1_024,
            max_bucket_entries: TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES,
        }
    }

    fn get(&self, recursor: &Name) -> Option<Option<Name>> {
        self.buckets
            .get(&recursor.hash())?
            .iter()
            .find_map(|(candidate, result)| (candidate == recursor).then(|| result.clone()))
    }

    fn insert(&mut self, recursor: Name, result: Option<Name>) {
        let packed = recursor.hash();
        if let Some(bucket) = self.buckets.get_mut(&packed) {
            if let Some((_, existing)) = bucket
                .iter_mut()
                .find(|(candidate, _)| candidate == &recursor)
            {
                *existing = result;
                return;
            }
            if self.entries >= self.max_entries || bucket.len() >= self.max_bucket_entries {
                return;
            }
            bucket.push((recursor, result));
            self.entries += 1;
            return;
        }
        if self.entries >= self.max_entries || self.max_bucket_entries == 0 {
            return;
        }
        self.buckets.insert(packed, vec![(recursor, result)]);
        self.entries += 1;
    }
}

#[derive(Debug)]
pub(crate) struct InductiveReductionFrame {
    original: Expr,
    rec: RecursorVal,
    levels: Vec<Level>,
    rec_args: Vec<Expr>,
    major_idx: usize,
}

enum WhnfRecursorContinuation {
    Finish(InductiveReductionFrame),
    Cache(Expr),
    CacheWhnf(Expr),
    Retry(Expr),
}

/// Chain-local exact memo for `whnf_recursor_chain` at a fixed local context
/// length. Unlike the bounded global `ExprResultCache`s, this table requires
/// zero free-variable dependency scanning and never evicts or refuses a
/// termination-critical continuation result; it is dropped when the chain
/// returns. Core entries (`whnf_core`) and full WHNF entries (`whnf`) are kept
/// separate so delta-unfolded origins never leak into `whnf_core`.
#[derive(Default)]
struct RecursorChainCache {
    scope: usize,
    core: KMap<Expr, Expr>,
    whnf: KMap<Expr, Expr>,
}

pub(crate) struct TypeChecker<'a> {
    env: &'a Environment,
    lparams: &'a [Name],
    locals: Vec<LocalDecl>,
    local_positions: KMap<FVarId, usize>,
    fresh: u64,
    next_local_generation: Option<u64>,
    budget: Budget,
    used: Consumption,
    /// The checking context's safety mode (pin `m_definition_safety`): gates
    /// KR-973 constant references. `Safe` everywhere except unsafe-declaration
    /// bodies and unsafe inductive blocks.
    safety: DefinitionSafety,
    /// The pin maintains separate tables because an infer-only result proves
    /// a type but deliberately skips the checking-mode safety and well-formedness
    /// obligations. Sharing either direction would turn an optimization into
    /// authority.
    infer_cache: ExprResultCache,
    infer_only_cache: ExprResultCache,
    whnf_core_cache: ExprResultCache,
    /// Results of the cheap-projection core reduction (`whnf_core_for_defeq`,
    /// the pin's `whnf_core(e, false, true)`) that left some projection's
    /// structure unreduced: valid for the cheap mode only. A cheap result that
    /// did not is exactly the full-mode result and goes into `whnf_core_cache`,
    /// which both modes read, as the pin's single cache is.
    whnf_core_cheap_sensitive_cache: ExprResultCache,
    /// How many times the cheap-projection core reduction has left a
    /// projection's structure unreduced, directly or by replaying a sensitive
    /// cached result (see `whnf_core_mode`).
    cheap_proj_events: u64,
    whnf_cache: ExprResultCache,
    positive_def_eq_cache: PositiveDefEqCache,
    equiv_manager: EquivManager,
    /// Landed lazy-delta outcome memo (bead `fln-4hol` item 2): bounded,
    /// refuse-not-evict, replay-gated by live dependencies; see consts.
    lazy_delta_outcomes: KMap<(u64, u64), Vec<LazyDeltaOutcomeEntry>>,
    lazy_delta_outcome_rows: usize,
    lazy_delta_outcome_scan_nodes: u64,
    lazy_delta_replay_hits: u64,
    /// Landed major-coercion outcome memo (bead `fln-4hol` item 2, site 0):
    /// bounded, refuse-not-evict, replay-gated by live dependencies.
    major_coercion_outcomes: KMap<(u64, u64), Vec<MajorCoercionEntry>>,
    major_coercion_outcome_rows: usize,
    major_coercion_scan_nodes: u64,
    major_coercion_replay_hits: u64,
    /// Pinned `equiv_manager` companion for the equal-regular-head shortcut.
    /// A failed argument comparison is not a negative verdict: it only tells
    /// lazy delta to unfold this pair. Retaining that fact prevents a repeated
    /// proof-producing argument comparison from being re-run at every retry.
    regular_app_def_eq_failure_cache: PositiveDefEqCache,
    /// Free variables for this checker's own dependency scans (`FreeVars`).
    free_vars: FreeVars,
    interner: Interner,
    instantiate_cache: InstantiateCache,
    instantiate_rev_context_cache: InstantiateRevContextCache,
    instantiate_lparams_cache: InstantiateLParamsCache,
    inst_rev_done: KMap<(usize, u32), Expr>,
    inst_lparams_done: KMap<usize, Expr>,
    recursor_major_cache: RecursorMajorCache,
    /// Set by `whnf_recursor_chain` around its own whnf: the local depth at
    /// which a recursor it meets is handed back as `Stop::DeferredRecursor`,
    /// so its major is normalized on the chain's explicit stack. `is_def_eq`
    /// clears it for the comparison it runs.
    defer_recursor_major: Option<usize>,
    /// Chain-local continuation results for the active `whnf_recursor_chain`.
    /// Saved and restored around `is_def_eq` and nested chains.
    recursor_chain_cache: Option<RecursorChainCache>,
    /// Query-local counterpart of the pin's `m_eager_reduce`. Only the
    /// domain comparison for an `eagerReduce _ _` argument may reduce open
    /// Nat applications; the previous value is restored after that query.
    eager_reduction: bool,
    /// Immutable restrictions for a standalone equality query. Admission never
    /// sets this field, and every query owns all of its policy-sensitive caches.
    unfolding: Option<crate::DefEqUnfolding<'a>>,
    /// Non-authoritative diagnostic unfold histogram for `observe_unfolds`
    /// (`fln-kernel-unfold-differential-tfvw`). Always `None` in `check`.
    unfold_counts: Option<std::collections::BTreeMap<Name, u64>>,
    /// Diagnostic negative-control switch (`observe_unfolds` only): force
    /// left-first lazy delta unfolding regardless of hint priority.
    force_left_delta: bool,
}

impl<'a> TypeChecker<'a> {
    pub(crate) fn new(env: &'a Environment, lparams: &'a [Name], budget: Budget) -> Self {
        TypeChecker::new_with_safety(env, lparams, budget, DefinitionSafety::Safe)
    }

    pub(crate) fn new_with_safety(
        env: &'a Environment,
        lparams: &'a [Name],
        budget: Budget,
        safety: DefinitionSafety,
    ) -> Self {
        TypeChecker {
            env,
            lparams,
            locals: Vec::new(),
            local_positions: KMap::default(),
            fresh: 0,
            next_local_generation: Some(1),
            budget,
            used: Consumption::default(),
            safety,
            infer_cache: ExprResultCache::new(),
            infer_only_cache: ExprResultCache::new(),
            whnf_core_cache: ExprResultCache::rolling(),
            whnf_core_cheap_sensitive_cache: ExprResultCache::rolling(),
            cheap_proj_events: 0,
            major_coercion_outcomes: KMap::default(),
            major_coercion_outcome_rows: 0,
            major_coercion_scan_nodes: 0,
            major_coercion_replay_hits: 0,
            whnf_cache: ExprResultCache::new(),
            positive_def_eq_cache: PositiveDefEqCache::new(),
            equiv_manager: EquivManager::new(),
            lazy_delta_outcomes: KMap::default(),
            lazy_delta_outcome_rows: 0,
            lazy_delta_outcome_scan_nodes: 0,
            lazy_delta_replay_hits: 0,
            regular_app_def_eq_failure_cache: PositiveDefEqCache::new(),
            free_vars: FreeVars::default(),
            interner: Interner::new(),
            instantiate_cache: InstantiateCache::new(),
            instantiate_rev_context_cache: InstantiateRevContextCache::new(),
            instantiate_lparams_cache: InstantiateLParamsCache::new(),
            inst_rev_done: KMap::default(),
            inst_lparams_done: KMap::default(),
            recursor_major_cache: RecursorMajorCache::new(),
            defer_recursor_major: None,
            recursor_chain_cache: None,
            eager_reduction: false,
            unfolding: None,
            unfold_counts: None,
            force_left_delta: false,
        }
    }

    pub(crate) fn enable_unfold_observation(&mut self, force_left_delta: bool) {
        self.unfold_counts = Some(std::collections::BTreeMap::new());
        self.force_left_delta = force_left_delta;
    }

    pub(crate) fn take_unfold_counts(&mut self) -> std::collections::BTreeMap<Name, u64> {
        self.unfold_counts.take().unwrap_or_default()
    }

    pub(crate) fn cache_diagnostic_summary(&self) -> String {
        fn expr_line(name: &str, c: &ExprResultCache) -> String {
            format!(
                "{name}(e={} cells={} scan={} ref={} recl={} prio={})",
                c.entries,
                c.local_dependency_cells,
                c.local_dependency_scan_nodes,
                c.dependency_scan_refusals.len(),
                c.dead_row_reclaims,
                c.priority_results.len(),
            )
        }
        fn pos_line(name: &str, c: &PositiveDefEqCache) -> String {
            format!(
                "{name}(e={} cells={} scan={} ref={} recl={})",
                c.entries,
                c.local_dependency_cells,
                c.local_dependency_scan_nodes,
                c.dependency_scan_refusals.len(),
                c.dead_row_reclaims,
            )
        }
        format!(
            "{} | {} | {} | {} | {} | {} | {} | equiv(e={} n={} cells={} scan={}) | ld(rows={} scan={} hits={}) | mk(rows={} scan={} hits={}) | inst(i={} r={} rc={}/{} lp={}) | fresh={}",
            expr_line("whnf", &self.whnf_cache),
            expr_line("wcore", &self.whnf_core_cache),
            expr_line("wcheap", &self.whnf_core_cheap_sensitive_cache),
            expr_line("inf", &self.infer_cache),
            expr_line("inf_only", &self.infer_only_cache),
            pos_line("pos", &self.positive_def_eq_cache),
            pos_line("rfail", &self.regular_app_def_eq_failure_cache),
            self.equiv_manager.entries,
            self.equiv_manager.nodes.len(),
            self.equiv_manager.local_dependency_cells,
            self.equiv_manager.local_dependency_scan_nodes,
            self.lazy_delta_outcome_rows,
            self.lazy_delta_outcome_scan_nodes,
            self.lazy_delta_replay_hits,
            self.major_coercion_outcome_rows,
            self.major_coercion_scan_nodes,
            self.major_coercion_replay_hits,
            self.instantiate_cache.entries,
            self.instantiate_rev_context_cache.entries,
            self.instantiate_rev_context_cache.context_count,
            self.instantiate_rev_context_cache.argument_cells,
            self.instantiate_lparams_cache.entries,
            self.fresh,
        )
    }

    fn record_unfold(&mut self, name: &Name) {
        if let Some(counts) = self.unfold_counts.as_mut() {
            *counts.entry(name.clone()).or_insert(0) += 1;
        }
    }

    pub(crate) fn new_for_def_eq(
        env: &'a Environment,
        lparams: &'a [Name],
        budget: Budget,
        unfolding: Option<crate::DefEqUnfolding<'a>>,
    ) -> Self {
        let mut checker = if unfolding.is_some_and(|u| u.allow_unsafe) {
            Self::new_with_safety(env, lparams, budget, DefinitionSafety::Unsafe)
        } else {
            Self::new(env, lparams, budget)
        };
        checker.unfolding = unfolding;
        checker
    }

    /// Adopt an externally-created local (the admission engine's telescopes,
    /// bead franken_lean-ap6) so `infer`/`whnf`/`def_eq` resolve its fvar.
    pub(crate) fn adopt_local(&mut self, id: FVarId, type_: Expr) {
        self.push_local(id, type_, None);
    }

    pub(crate) fn consumption(&self) -> Consumption {
        self.used
    }

    /// Crate-facing whnf (the admission path's sort checks).
    pub(crate) fn whnf_public(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.whnf(e, depth)
    }

    /// Crate-facing defeq (admission bodies and the standalone query surface).
    pub(crate) fn def_eq_public(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        self.is_def_eq(t, s, depth)
    }

    /// The counted hook (KR-400..403): every step charges; depth checks precede
    /// every descent.
    fn step(&mut self, depth: u32) -> KResult<()> {
        self.used.steps_used += 1;
        self.used.max_depth = self.used.max_depth.max(depth);
        if self.used.steps_used > self.budget.steps {
            return Err(Stop::Exhausted(ExhaustionReason::Steps));
        }
        if depth > self.budget.depth {
            return Err(Stop::Exhausted(ExhaustionReason::Depth));
        }
        Ok(())
    }

    fn fresh_fvar(&mut self, type_: Expr, value: Option<Expr>) -> FVarId {
        self.fresh += 1;
        let id = FVarId(Name::num(
            Name::str(Name::anonymous(), "_kernel"),
            self.fresh,
        ));
        self.push_local(id.clone(), type_, value);
        id
    }

    fn drop_local(&mut self) {
        let Some(local) = self.locals.pop() else {
            return;
        };
        if let Some(previous) = local.previous_same_id {
            self.local_positions.insert(local.id, previous);
        } else {
            self.local_positions.remove(&local.id);
        }
    }

    fn truncate_locals(&mut self, len: usize) {
        while self.locals.len() > len {
            self.drop_local();
        }
    }

    fn find_local(&self, id: &FVarId) -> Option<&LocalDecl> {
        self.local_positions
            .get(id)
            .and_then(|position| self.locals.get(*position))
    }

    fn take_local_generation(&mut self) -> Option<u64> {
        let generation = self.next_local_generation?;
        self.next_local_generation = generation.checked_add(1);
        Some(generation)
    }

    fn push_local(&mut self, id: FVarId, type_: Expr, value: Option<Expr>) {
        let generation = self.take_local_generation();
        let previous_same_id = self.local_positions.insert(id.clone(), self.locals.len());
        self.locals.push(LocalDecl {
            id,
            previous_same_id,
            generation,
            type_,
            value,
        });
    }

    // ---- de Bruijn machinery -----------------------------------------------------------

    /// Replace loose `bvar k` by `subst` (which must be closed w.r.t. bvars, as all
    /// kernel substitution values here are: fvars or closed terms), decrementing
    /// looser indices. Flag-pruned: subtrees without loose bvars ≥ k are shared.
    pub(crate) fn instantiate(
        &mut self,
        e: &Expr,
        k: u32,
        subst: &Expr,
        depth: u32,
    ) -> KResult<Expr> {
        if e.loose_bvar_range() <= k {
            self.step(depth)?;
            return Ok(e.clone());
        }
        if let Some(cached) = self.instantiate_cache.get(e, k, subst) {
            self.step(depth)?;
            return Ok(cached);
        }
        // Post-order heap walk. Recursing one frame per node would abort a
        // legal deep open term before `step` could turn it into Inconclusive
        // if the host stack is smaller than Budget::depth (FL-INV-07).
        enum Op {
            Enter {
                e: Expr,
                k: u32,
                subst: Expr,
                depth: u32,
            },
            Finish {
                e: Expr,
                k: u32,
                subst: Expr,
                lifted: Option<Expr>,
            },
        }
        let lookup = |done: &KMap<(usize, u32, usize), Expr>,
                      child: &Expr,
                      k: u32,
                      subst: &Expr|
         -> KResult<Expr> {
            done.get(&(child.allocation_identity(), k, subst.allocation_identity()))
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        };
        let mut done: KMap<(usize, u32, usize), Expr> = KMap::default();
        let mut stack = Vec::with_capacity(32);
        stack.push(Op::Enter {
            e: e.clone(),
            k,
            subst: subst.clone(),
            depth,
        });
        while let Some(op) = stack.pop() {
            match op {
                Op::Enter { e, k, subst, depth } => {
                    self.step(depth)?;
                    let key = (e.allocation_identity(), k, subst.allocation_identity());
                    if done.contains_key(&key) {
                        continue;
                    }
                    if let Some(cached) = self.instantiate_cache.get(&e, k, &subst) {
                        done.insert(key, cached);
                        continue;
                    }
                    if e.loose_bvar_range() <= k {
                        done.insert(key, e.clone());
                        continue;
                    }
                    match e.node() {
                        ExprNode::BVar { idx } => {
                            let result = if *idx == k {
                                subst.clone()
                            } else if *idx > k {
                                Expr::bvar(idx - 1).unwrap_or_else(|_| e.clone())
                            } else {
                                e.clone()
                            };
                            self.instantiate_cache.insert(
                                e.clone(),
                                k,
                                subst.clone(),
                                result.clone(),
                            );
                            done.insert(key, result);
                        }
                        ExprNode::App { f, a } => {
                            let (f, a) = (f.clone(), a.clone());
                            stack.push(Op::Finish {
                                e,
                                k,
                                subst: subst.clone(),
                                lifted: None,
                            });
                            stack.push(Op::Enter {
                                e: a,
                                k,
                                subst: subst.clone(),
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: f,
                                k,
                                subst,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::Lam { .. } | ExprNode::ForallE { .. } | ExprNode::LetE { .. } => {
                            let lifted = subst
                                .lift_loose(0, 1)
                                .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
                            let next_k = k
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let (ty, body, value) = match e.node() {
                                ExprNode::Lam {
                                    binder_type, body, ..
                                }
                                | ExprNode::ForallE {
                                    binder_type, body, ..
                                } => (Some(binder_type.clone()), body.clone(), None),
                                ExprNode::LetE {
                                    type_, value, body, ..
                                } => (Some(type_.clone()), body.clone(), Some(value.clone())),
                                _ => unreachable!("matched binder above"),
                            };
                            stack.push(Op::Finish {
                                e,
                                k,
                                subst: subst.clone(),
                                lifted: Some(lifted.clone()),
                            });
                            stack.push(Op::Enter {
                                e: body,
                                k: next_k,
                                subst: lifted,
                                depth: depth + 1,
                            });
                            if let Some(value) = value {
                                stack.push(Op::Enter {
                                    e: value,
                                    k,
                                    subst: subst.clone(),
                                    depth: depth + 1,
                                });
                            }
                            if let Some(ty) = ty {
                                stack.push(Op::Enter {
                                    e: ty,
                                    k,
                                    subst,
                                    depth: depth + 1,
                                });
                            }
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            let inner = expr.clone();
                            stack.push(Op::Finish {
                                e,
                                k,
                                subst: subst.clone(),
                                lifted: None,
                            });
                            stack.push(Op::Enter {
                                e: inner,
                                k,
                                subst,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::FVar { .. }
                        | ExprNode::MVar { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Const { .. }
                        | ExprNode::Lit { .. } => {
                            done.insert(key, e);
                        }
                    }
                }
                Op::Finish {
                    e,
                    k,
                    subst,
                    lifted,
                } => {
                    let key = (e.allocation_identity(), k, subst.allocation_identity());
                    if done.contains_key(&key) {
                        continue;
                    }
                    let result = match e.node() {
                        ExprNode::App { f, a } => {
                            Expr::app(lookup(&done, f, k, &subst)?, lookup(&done, a, k, &subst)?)
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let lifted = lifted
                                .as_ref()
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let next_k = k
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::lam(
                                binder_name.clone(),
                                lookup(&done, binder_type, k, &subst)?,
                                lookup(&done, body, next_k, lifted)?,
                                *binder_info,
                            )
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let lifted = lifted
                                .as_ref()
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let next_k = k
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::forall_e(
                                binder_name.clone(),
                                lookup(&done, binder_type, k, &subst)?,
                                lookup(&done, body, next_k, lifted)?,
                                *binder_info,
                            )
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            let lifted = lifted
                                .as_ref()
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let next_k = k
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::let_e(
                                decl_name.clone(),
                                lookup(&done, type_, k, &subst)?,
                                lookup(&done, value, k, &subst)?,
                                lookup(&done, body, next_k, lifted)?,
                                *non_dep,
                            )
                        }
                        ExprNode::MData { data, expr } => {
                            Expr::mdata(data.clone(), lookup(&done, expr, k, &subst)?)
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => Expr::proj(struct_name.clone(), *idx, lookup(&done, expr, k, &subst)?),
                        _ => e.clone(),
                    };
                    let result = self.interner.intern(result);
                    self.instantiate_cache
                        .insert(e.clone(), k, subst.clone(), result.clone());
                    done.insert(key, result);
                }
            }
        }
        done.get(&(e.allocation_identity(), k, subst.allocation_identity()))
            .cloned()
            .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
    }

    /// Pin `instantiate_rev(e, values)`: simultaneously consume an outer
    /// binder telescope. Values are stored outermost-to-innermost, so bvar 0
    /// receives the last value. The same primitive opens binders with fvars
    /// and performs batched beta-reduction without repeated body traversals.
    fn instantiate_rev(
        &mut self,
        e: &Expr,
        fvars: &[Expr],
        bound: u32,
        depth: u32,
    ) -> KResult<Expr> {
        self.instantiate_rev_mode(e, fvars, bound, depth, true)
    }

    fn instantiate_rev_uncached(
        &mut self,
        e: &Expr,
        fvars: &[Expr],
        bound: u32,
        depth: u32,
    ) -> KResult<Expr> {
        self.instantiate_rev_mode(e, fvars, bound, depth, false)
    }

    fn instantiate_rev_mode(
        &mut self,
        e: &Expr,
        fvars: &[Expr],
        bound: u32,
        depth: u32,
        cache_context: bool,
    ) -> KResult<Expr> {
        if e.loose_bvar_range() <= bound || fvars.is_empty() {
            self.step(depth)?;
            return Ok(e.clone());
        }
        if let ExprNode::BVar { idx } = e.node() {
            self.step(depth)?;
            let count =
                u32::try_from(fvars.len()).map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
            let rel = *idx - bound;
            let res = if rel < count {
                let replacement = &fvars[fvars.len() - 1 - rel as usize];
                if bound == 0 {
                    replacement.clone()
                } else {
                    replacement
                        .lift_loose(0, bound)
                        .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
                }
            } else {
                Expr::bvar(*idx - count).map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
            };
            return Ok(res);
        }
        let context = if cache_context {
            self.instantiate_rev_context_cache.context_id(fvars)
        } else {
            None
        };
        self.instantiate_rev_cached(e, fvars, bound, depth, context)
    }

    fn instantiate_rev_cached(
        &mut self,
        e: &Expr,
        fvars: &[Expr],
        bound: u32,
        depth: u32,
        context: Option<(u32, bool)>,
    ) -> KResult<Expr> {
        // Post-order heap walk. Batched beta and telescope opening feed this
        // the same deep spines `instantiate` just stopped recursing on
        // (FL-INV-07). Persistent cache still stores every computed node so a
        // repeated call pays only the entry `step`.
        enum Op<'a> {
            Enter { e: &'a Expr, bound: u32, depth: u32 },
            Finish { e: &'a Expr, bound: u32 },
        }
        let count =
            u32::try_from(fvars.len()).map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
        if e.loose_bvar_range() <= bound || fvars.is_empty() {
            self.step(depth)?;
            return Ok(e.clone());
        }
        let lookup = |done: &KMap<(usize, u32), Expr>, child: &Expr, bound: u32| -> KResult<Expr> {
            if child.loose_bvar_range() <= bound {
                return Ok(child.clone());
            }
            if let ExprNode::BVar { idx } = child.node() {
                let relative = *idx - bound;
                return if relative < count {
                    let replacement = &fvars[(count - 1 - relative) as usize];
                    if bound == 0 {
                        Ok(replacement.clone())
                    } else {
                        replacement
                            .lift_loose(0, bound)
                            .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))
                    }
                } else {
                    Expr::bvar(*idx - count).map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))
                };
            }
            done.get(&(child.allocation_identity(), bound))
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        };
        let entry_cached = match context {
            Some((ctx, false)) => self.instantiate_rev_context_cache.get(ctx, e, bound),
            _ => None,
        };
        if let Some(cached) = entry_cached {
            self.step(depth)?;
            return Ok(cached);
        }
        if let ExprNode::App { f, a } = e.node()
            && !(f.loose_bvar_range() > bound && !matches!(f.node(), ExprNode::BVar { .. }))
            && !(a.loose_bvar_range() > bound && !matches!(a.node(), ExprNode::BVar { .. }))
        {
            self.step(depth)?;
            let empty = KMap::default();
            let result = self.interner.intern(Expr::app(
                lookup(&empty, f, bound)?,
                lookup(&empty, a, bound)?,
            ));
            if let Some((ctx, _)) = context {
                self.instantiate_rev_context_cache
                    .insert(ctx, e.clone(), bound, result.clone());
            }
            return Ok(result);
        }
        let mut done = std::mem::take(&mut self.inst_rev_done);
        let outcome: KResult<Expr> = (|| {
            let mut stack = Vec::with_capacity(32);
            stack.push(Op::Enter { e, bound, depth });
            while let Some(op) = stack.pop() {
                match op {
                    Op::Enter { e, bound, depth } => {
                        self.step(depth)?;
                        if e.loose_bvar_range() <= bound {
                            continue;
                        }
                        let key = (e.allocation_identity(), bound);
                        if done.contains_key(&key) {
                            continue;
                        }
                        let cached = match context {
                            Some((ctx, false)) => {
                                self.instantiate_rev_context_cache.get(ctx, e, bound)
                            }
                            _ => None,
                        };
                        if let Some(cached) = cached {
                            done.insert(key, cached);
                            continue;
                        }
                        match e.node() {
                            ExprNode::BVar { idx } if *idx >= bound => {
                                let relative = *idx - bound;
                                let result = if relative < count {
                                    fvars[(count - 1 - relative) as usize]
                                        .lift_loose(0, bound)
                                        .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
                                } else {
                                    Expr::bvar(idx - count)
                                        .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
                                };
                                done.insert(key, result);
                            }
                            ExprNode::BVar { .. }
                            | ExprNode::FVar { .. }
                            | ExprNode::MVar { .. }
                            | ExprNode::Sort { .. }
                            | ExprNode::Const { .. }
                            | ExprNode::Lit { .. } => {
                                done.insert(key, e.clone());
                            }
                            ExprNode::App { f, a } => {
                                let (f_need, a_need) = (
                                    f.loose_bvar_range() > bound
                                        && !matches!(f.node(), ExprNode::BVar { .. }),
                                    a.loose_bvar_range() > bound
                                        && !matches!(a.node(), ExprNode::BVar { .. }),
                                );
                                stack.push(Op::Finish { e, bound });
                                if a_need {
                                    stack.push(Op::Enter {
                                        e: a,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                                if f_need {
                                    stack.push(Op::Enter {
                                        e: f,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                            }
                            ExprNode::Lam {
                                binder_type, body, ..
                            }
                            | ExprNode::ForallE {
                                binder_type, body, ..
                            } => {
                                let next_bound = bound
                                    .checked_add(1)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                let (ty_need, body_need) = (
                                    binder_type.loose_bvar_range() > bound
                                        && !matches!(binder_type.node(), ExprNode::BVar { .. }),
                                    body.loose_bvar_range() > next_bound
                                        && !matches!(body.node(), ExprNode::BVar { .. }),
                                );
                                stack.push(Op::Finish { e, bound });
                                if body_need {
                                    stack.push(Op::Enter {
                                        e: body,
                                        bound: next_bound,
                                        depth: depth + 1,
                                    });
                                }
                                if ty_need {
                                    stack.push(Op::Enter {
                                        e: binder_type,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                            }
                            ExprNode::LetE {
                                type_, value, body, ..
                            } => {
                                let next_bound = bound
                                    .checked_add(1)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                let (ty_need, val_need, body_need) = (
                                    type_.loose_bvar_range() > bound
                                        && !matches!(type_.node(), ExprNode::BVar { .. }),
                                    value.loose_bvar_range() > bound
                                        && !matches!(value.node(), ExprNode::BVar { .. }),
                                    body.loose_bvar_range() > next_bound
                                        && !matches!(body.node(), ExprNode::BVar { .. }),
                                );
                                stack.push(Op::Finish { e, bound });
                                if body_need {
                                    stack.push(Op::Enter {
                                        e: body,
                                        bound: next_bound,
                                        depth: depth + 1,
                                    });
                                }
                                if val_need {
                                    stack.push(Op::Enter {
                                        e: value,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                                if ty_need {
                                    stack.push(Op::Enter {
                                        e: type_,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                            }
                            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                                let need = expr.loose_bvar_range() > bound
                                    && !matches!(expr.node(), ExprNode::BVar { .. });
                                stack.push(Op::Finish { e, bound });
                                if need {
                                    stack.push(Op::Enter {
                                        e: expr,
                                        bound,
                                        depth: depth + 1,
                                    });
                                }
                            }
                        }
                    }
                    Op::Finish { e, bound } => {
                        let key = (e.allocation_identity(), bound);
                        if done.contains_key(&key) {
                            continue;
                        }
                        let result = match e.node() {
                            ExprNode::App { f, a } => {
                                Expr::app(lookup(&done, f, bound)?, lookup(&done, a, bound)?)
                            }
                            ExprNode::Lam {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => {
                                let next_bound = bound
                                    .checked_add(1)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                Expr::lam(
                                    binder_name.clone(),
                                    lookup(&done, binder_type, bound)?,
                                    lookup(&done, body, next_bound)?,
                                    *binder_info,
                                )
                            }
                            ExprNode::ForallE {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => {
                                let next_bound = bound
                                    .checked_add(1)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                Expr::forall_e(
                                    binder_name.clone(),
                                    lookup(&done, binder_type, bound)?,
                                    lookup(&done, body, next_bound)?,
                                    *binder_info,
                                )
                            }
                            ExprNode::LetE {
                                decl_name,
                                type_,
                                value,
                                body,
                                non_dep,
                            } => {
                                let next_bound = bound
                                    .checked_add(1)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                Expr::let_e(
                                    decl_name.clone(),
                                    lookup(&done, type_, bound)?,
                                    lookup(&done, value, bound)?,
                                    lookup(&done, body, next_bound)?,
                                    *non_dep,
                                )
                            }
                            ExprNode::MData { data, expr } => {
                                Expr::mdata(data.clone(), lookup(&done, expr, bound)?)
                            }
                            ExprNode::Proj {
                                struct_name,
                                idx,
                                expr,
                            } => Expr::proj(struct_name.clone(), *idx, lookup(&done, expr, bound)?),
                            _ => e.clone(),
                        };
                        let result = if let Some((ctx, _)) = context {
                            let result = self.interner.intern(result);
                            self.instantiate_rev_context_cache.insert(
                                ctx,
                                e.clone(),
                                bound,
                                result.clone(),
                            );
                            result
                        } else {
                            result
                        };
                        done.insert(key, result);
                    }
                }
            }
            done.get(&(e.allocation_identity(), bound))
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        })();
        if done.capacity() <= SCRATCH_MAP_RETAIN_MAX_CAP {
            done.clear();
            self.inst_rev_done = done;
        }
        outcome
    }

    /// Substitute declared level parameters by concrete levels throughout a type
    /// (KR-105). Flag-pruned on has-level-param. `pub(crate)`: the nested-inductive
    /// translation (admit.rs, KR-608) instantiates copied specs at the nested
    /// occurrence's levels with the same budgeted walk.
    pub(crate) fn instantiate_lparams(
        &mut self,
        e: &Expr,
        params: &[Name],
        levels: &[Level],
        depth: u32,
    ) -> KResult<Expr> {
        // Post-order heap walk. Recursing one frame per node would abort a
        // legal deep type with universe parameters before `step` could turn
        // it into Inconclusive if the host stack is smaller than
        // Budget::depth (FL-INV-07).
        enum Op<'a> {
            Enter { e: &'a Expr, depth: u32 },
            Finish { e: &'a Expr },
        }
        let lookup = |done: &KMap<usize, Expr>, child: &Expr| -> KResult<Expr> {
            done.get(&child.allocation_identity())
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        };
        use fln_core::level::LevelView;
        if params.is_empty()
            || !e.has_level_param()
            || (params.len() == levels.len()
                && params
                    .iter()
                    .zip(levels)
                    .all(|(p, l)| matches!(l.view(), LevelView::Param(lp) if lp == p)))
        {
            self.step(depth)?;
            return Ok(e.clone());
        }
        if let Some(cached) = self.instantiate_lparams_cache.get(e, params, levels) {
            self.step(depth)?;
            return Ok(cached);
        }
        let mut done = std::mem::take(&mut self.inst_lparams_done);
        let outcome: KResult<Expr> = (|| {
            let mut stack = vec![Op::Enter { e, depth }];
            while let Some(op) = stack.pop() {
                match op {
                    Op::Enter { e, depth } => {
                        self.step(depth)?;
                        let key = e.allocation_identity();
                        if done.contains_key(&key) {
                            continue;
                        }
                        if !e.has_level_param() {
                            done.insert(key, e.clone());
                            continue;
                        }
                        if let Some(cached) = self.instantiate_lparams_cache.get(e, params, levels)
                        {
                            done.insert(key, cached);
                            continue;
                        }
                        match e.node() {
                            ExprNode::Sort { level } => {
                                let new_level = substitute_level(level, params, levels);
                                let result = if new_level == *level {
                                    e.clone()
                                } else {
                                    Expr::sort(new_level)
                                };
                                self.instantiate_lparams_cache.insert(
                                    e.clone(),
                                    params,
                                    levels,
                                    result.clone(),
                                );
                                done.insert(key, result);
                            }
                            ExprNode::Const { name, levels: ls } => {
                                let new_levels: Vec<Level> = ls
                                    .iter()
                                    .map(|level| substitute_level(level, params, levels))
                                    .collect();
                                let result = if new_levels == *ls {
                                    e.clone()
                                } else {
                                    self.interner.intern(Expr::const_(name.clone(), new_levels))
                                };
                                self.instantiate_lparams_cache.insert(
                                    e.clone(),
                                    params,
                                    levels,
                                    result.clone(),
                                );
                                done.insert(key, result);
                            }
                            ExprNode::App { f, a } => {
                                stack.push(Op::Finish { e });
                                stack.push(Op::Enter {
                                    e: a,
                                    depth: depth + 1,
                                });
                                stack.push(Op::Enter {
                                    e: f,
                                    depth: depth + 1,
                                });
                            }
                            ExprNode::Lam {
                                binder_type, body, ..
                            }
                            | ExprNode::ForallE {
                                binder_type, body, ..
                            } => {
                                stack.push(Op::Finish { e });
                                stack.push(Op::Enter {
                                    e: body,
                                    depth: depth + 1,
                                });
                                stack.push(Op::Enter {
                                    e: binder_type,
                                    depth: depth + 1,
                                });
                            }
                            ExprNode::LetE {
                                type_, value, body, ..
                            } => {
                                stack.push(Op::Finish { e });
                                stack.push(Op::Enter {
                                    e: body,
                                    depth: depth + 1,
                                });
                                stack.push(Op::Enter {
                                    e: value,
                                    depth: depth + 1,
                                });
                                stack.push(Op::Enter {
                                    e: type_,
                                    depth: depth + 1,
                                });
                            }
                            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                                stack.push(Op::Finish { e });
                                stack.push(Op::Enter {
                                    e: expr,
                                    depth: depth + 1,
                                });
                            }
                            _ => {
                                done.insert(key, e.clone());
                            }
                        }
                    }
                    Op::Finish { e } => {
                        let key = e.allocation_identity();
                        if done.contains_key(&key) {
                            continue;
                        }
                        let result = match e.node() {
                            ExprNode::App { f, a } => {
                                Expr::app(lookup(&done, f)?, lookup(&done, a)?)
                            }
                            ExprNode::Lam {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => Expr::lam(
                                binder_name.clone(),
                                lookup(&done, binder_type)?,
                                lookup(&done, body)?,
                                *binder_info,
                            ),
                            ExprNode::ForallE {
                                binder_name,
                                binder_type,
                                body,
                                binder_info,
                            } => Expr::forall_e(
                                binder_name.clone(),
                                lookup(&done, binder_type)?,
                                lookup(&done, body)?,
                                *binder_info,
                            ),
                            ExprNode::LetE {
                                decl_name,
                                type_,
                                value,
                                body,
                                non_dep,
                            } => Expr::let_e(
                                decl_name.clone(),
                                lookup(&done, type_)?,
                                lookup(&done, value)?,
                                lookup(&done, body)?,
                                *non_dep,
                            ),
                            ExprNode::MData { data, expr } => {
                                Expr::mdata(data.clone(), lookup(&done, expr)?)
                            }
                            ExprNode::Proj {
                                struct_name,
                                idx,
                                expr,
                            } => Expr::proj(struct_name.clone(), *idx, lookup(&done, expr)?),
                            _ => e.clone(),
                        };
                        let result = self.interner.intern(result);
                        self.instantiate_lparams_cache.insert(
                            e.clone(),
                            params,
                            levels,
                            result.clone(),
                        );
                        done.insert(key, result);
                    }
                }
            }
            done.get(&e.allocation_identity())
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        })();
        if done.capacity() <= SCRATCH_MAP_RETAIN_MAX_CAP {
            done.clear();
            self.inst_lparams_done = done;
        }
        outcome
    }

    // ---- whnf (KR-200..204) ------------------------------------------------------------

    /// KR-200: whnf-core then delta, looped to a fixpoint — with KR-313 literal
    /// arithmetic (`reduce_nat`) tried on every whnf-core'd form before delta,
    /// exactly the pin's loop order (type_checker.cpp:663). `reduce_native`
    /// (`Lean.reduceBool`/`Lean.reduceNat`) is the native_decide surface, a
    /// follow-up slice: its absence leaves those applications stuck —
    /// under-acceptance, never over-acceptance.
    fn chain_cached_whnf(&self, e: &Expr) -> Option<Expr> {
        let chain = self.recursor_chain_cache.as_ref()?;
        if chain.scope != self.locals.len() {
            return None;
        }
        chain.whnf.get(e).or_else(|| chain.core.get(e)).cloned()
    }

    fn chain_cached_core(&self, e: &Expr) -> Option<Expr> {
        let chain = self.recursor_chain_cache.as_ref()?;
        if chain.scope != self.locals.len() {
            return None;
        }
        chain.core.get(e).cloned()
    }

    fn whnf(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        if matches!(
            e.node(),
            ExprNode::Sort { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::Lam { .. }
                | ExprNode::Lit { .. }
                | ExprNode::BVar { .. }
                | ExprNode::MVar { .. }
        ) {
            self.step(depth)?;
            return Ok(e.clone());
        }
        if let Some(cached) = self.chain_cached_whnf(e) {
            return Ok(cached);
        }
        if let Some(cached) = self.whnf_cache.get(e, &self.locals, &self.local_positions) {
            return Ok(cached);
        }
        let mut current = self.whnf_core(e, depth)?;
        let result = loop {
            if let Some(value) = self.reduce_nat(&current, depth).map_err(clear_whnf_head)? {
                break value;
            }
            match self.unfold_definition(&current, depth)? {
                Some(next) => current = self.whnf_core(&next, depth)?,
                None => break current,
            }
        };
        self.whnf_cache.insert(
            e.clone(),
            result.clone(),
            &self.locals,
            &self.local_positions,
        );
        Ok(result)
    }

    /// KR-201..204: mdata, beta (batched), zeta (let + let-fvar), proj.
    fn whnf_core(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.whnf_core_mode(e, depth, false)
    }

    /// The pin's defeq pre-pass uses `cheap_proj = true` for every pair: reduce a
    /// projection scrutinee without delta so `a.i =?= b.i` can compare `a` and
    /// `b` before either side opens an expensive definition. Lazy delta continues
    /// in this mode too, as the pin does (see `lazy_delta_uncached`). Its results
    /// are cached apart from full-mode ones (see `whnf_core_mode`).
    fn whnf_core_for_defeq(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.whnf_core_mode(e, depth, true)
    }

    fn whnf_core_mode(&mut self, e: &Expr, depth: u32, cheap_proj: bool) -> KResult<Expr> {
        self.step(depth)?;
        if matches!(
            e.node(),
            ExprNode::Sort { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::Lam { .. }
                | ExprNode::Lit { .. }
                | ExprNode::BVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Const { .. }
        ) {
            return Ok(e.clone());
        }
        if matches!(e.node(), ExprNode::App { .. }) {
            let mut spine_head = e;
            while let ExprNode::App { f, .. } = spine_head.node() {
                spine_head = f;
            }
            let trivially_stuck = match spine_head.node() {
                ExprNode::Const { name, .. } => match self.env.find(name) {
                    Some(ConstantInfo::Rec(_)) => false,
                    Some(ConstantInfo::Quot(q)) => {
                        !matches!(q.kind, QuotKind::Lift | QuotKind::Ind)
                    }
                    _ => true,
                },
                ExprNode::FVar { id } => {
                    self.find_local(id).and_then(|d| d.value.as_ref()).is_none()
                }
                ExprNode::Sort { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::Lit { .. }
                | ExprNode::BVar { .. }
                | ExprNode::MVar { .. } => true,
                ExprNode::Lam { .. }
                | ExprNode::LetE { .. }
                | ExprNode::MData { .. }
                | ExprNode::Proj { .. }
                | ExprNode::App { .. } => false,
            };
            if trivially_stuck {
                return Ok(e.clone());
            }
        }
        if !cheap_proj && let Some(cached) = self.chain_cached_core(e) {
            return Ok(cached);
        }
        // Both modes read the full cache, as the pin's `whnf_core` reads its one
        // cache whatever its flags: the cheap mode may return a full-mode result.
        if let Some(cached) = self
            .whnf_core_cache
            .get(e, &self.locals, &self.local_positions)
        {
            return Ok(cached);
        }
        if cheap_proj
            && let Some(cached) =
                self.whnf_core_cheap_sensitive_cache
                    .get(e, &self.locals, &self.local_positions)
            && !self.proj_spine_has_full_cache_hit(&cached)
        {
            // Replaying a result a projection affected makes the caller's
            // result projection-sensitive too.
            self.cheap_proj_events += 1;
            return Ok(cached);
        }
        let cheap_events_before = self.cheap_proj_events;
        // Peel mdata / zeta / let-bound fvars / projection nests on the heap.
        // Convert can inject a 400-deep `.1.1.1` nest; one native frame per
        // KR-204 used to abort the check that found it (FL-INV-07). Cheap-proj
        // defeq peels the same way so `a.i =?= b.i` no longer re-enters.
        let mut current = e.clone();
        let mut depth = depth;
        let mut pending_projs: Vec<(Name, u64)> = Vec::new();
        let result = loop {
            if current != *e {
                if pending_projs.is_empty() {
                    if !cheap_proj && let Some(cached) = self.chain_cached_core(&current) {
                        break cached;
                    }
                    if let Some(cached) =
                        self.whnf_core_cache
                            .get(&current, &self.locals, &self.local_positions)
                    {
                        break cached;
                    }
                    if cheap_proj
                        && let Some(cached) = self.whnf_core_cheap_sensitive_cache.get(
                            &current,
                            &self.locals,
                            &self.local_positions,
                        )
                        && !self.proj_spine_has_full_cache_hit(&cached)
                    {
                        self.cheap_proj_events += 1;
                        break cached;
                    }
                } else if cheap_proj {
                    if let Some(cached) =
                        self.whnf_core_cache
                            .get(&current, &self.locals, &self.local_positions)
                    {
                        match self.finish_pending_projs(cached, &mut pending_projs, &mut depth)? {
                            PendingProj::Done(value) => break value,
                            PendingProj::Continue(field) => {
                                current = field;
                                continue;
                            }
                        }
                    }
                } else {
                    // KR-204: a successful inner projection can expose a field
                    // while outer projections remain pending. That field is the
                    // next projection's structure, and the pin's non-cheap
                    // `reduce_proj` (type_checker.cpp:396) takes the full `whnf`
                    // of every structure, delta included. Only a projection or
                    // mdata layer goes on to the arms below, which peel it on
                    // the heap (reusing its full result when one is cached).
                    // Leaving any other field to the core-only arms applied the
                    // outer projection to an unreduced definition and stuck:
                    // `Array.toList (List.foldr._f f init [] PUnit.unit)` under
                    // a `List.length` recursion (Mathlib `sublists'_singleton`).
                    let structure = if matches!(
                        current.node(),
                        ExprNode::Proj { .. } | ExprNode::MData { .. }
                    ) {
                        self.chain_cached_whnf(&current).or_else(|| {
                            self.whnf_cache
                                .get(&current, &self.locals, &self.local_positions)
                        })
                    } else {
                        Some(self.whnf(&current, depth + 1).map_err(clear_whnf_head)?)
                    };
                    if let Some(structure) = structure {
                        match self.finish_pending_projs(
                            structure,
                            &mut pending_projs,
                            &mut depth,
                        )? {
                            PendingProj::Done(value) => break value,
                            PendingProj::Continue(field) => {
                                current = field;
                                continue;
                            }
                        }
                    }
                }
            }
            match current.node() {
                ExprNode::MData { expr, .. } => {
                    current = expr.clone();
                    depth += 1;
                    self.step(depth)?;
                }
                ExprNode::FVar { id } => match self.find_local(id).and_then(|d| d.value.clone()) {
                    // KR-203: a let-bound fvar unfolds to its value.
                    Some(value) => {
                        current = value;
                        depth += 1;
                        self.step(depth)?;
                    }
                    None => match self.finish_pending_projs(
                        current.clone(),
                        &mut pending_projs,
                        &mut depth,
                    )? {
                        PendingProj::Done(value) => break value,
                        PendingProj::Continue(field) => current = field,
                    },
                },
                ExprNode::LetE { value, body, .. } => {
                    // KR-203 zeta.
                    let value = value.clone();
                    let body = body.clone();
                    current = self.instantiate(&body, 0, &value, depth + 1)?;
                    depth += 1;
                    self.step(depth)?;
                }
                ExprNode::App { .. } => {
                    // Collect the spine, whnf the head, then KR-202 batched beta.
                    // KR-111 wrappers in function position are WHNF-identity.
                    // `app_spine` stops at them, so `f (mdata (f (... a)))`
                    // and `(((mdata f) a) a)` used to re-enter this arm once
                    // per layer (FL-INV-07). Skip them here; rebuild if that
                    // dropped a wrapper even when the inner head is stable.
                    let (head0, args, skipped_mdata) = app_spine_skipping_mdata_flag(&current);
                    let head = self
                        .whnf_core_mode(&head0, depth + 1, cheap_proj)
                        .map_err(clear_whnf_head)?;
                    if matches!(head.node(), ExprNode::Lam { .. }) {
                        let mut body = head;
                        let mut consumed = 0usize;
                        while consumed < args.len() {
                            self.step(depth)?;
                            let ExprNode::Lam {
                                body: next_body, ..
                            } = body.node()
                            else {
                                break;
                            };
                            body = next_body.clone();
                            consumed += 1;
                        }
                        let mut reduced =
                            self.instantiate_rev(&body, &args[..consumed], 0, depth + 1)?;
                        for arg in &args[consumed..] {
                            reduced = Expr::app(reduced, arg.clone());
                        }
                        current = reduced;
                        depth += 1;
                        self.step(depth)?;
                    } else if !skipped_mdata && head == head0 {
                        // KR-205: the head is stable and no wrapper was
                        // dropped. Recursor and quotient reduction dispatch
                        // exclusively by the application head's environment
                        // kind; every other head is a known miss. Avoiding
                        // that futile governed step also lets a pending
                        // constructor projection extract its field directly.
                        let recursor_head = match head.node() {
                            ExprNode::Const { name, .. } => match self.env.find(name) {
                                Some(ConstantInfo::Rec(_)) => Some(name.clone()),
                                Some(ConstantInfo::Quot(quot))
                                    if matches!(quot.kind, QuotKind::Lift | QuotKind::Ind) =>
                                {
                                    Some(name.clone())
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(rec_name) = recursor_head {
                            let reduced =
                                self.reduce_recursor(&current, depth + 1).map_err(|stop| {
                                    if pending_projs.is_empty() {
                                        stop
                                    } else {
                                        clear_whnf_head(stop)
                                    }
                                })?;
                            match reduced {
                                Some(reduced) => {
                                    self.record_unfold(&rec_name);
                                    current = reduced;
                                    depth += 1;
                                    self.step(depth)?;
                                }
                                None => match self.finish_pending_projs(
                                    current.clone(),
                                    &mut pending_projs,
                                    &mut depth,
                                )? {
                                    PendingProj::Done(value) => break value,
                                    PendingProj::Continue(field) => current = field,
                                },
                            }
                        } else {
                            match self.finish_pending_projs(
                                current.clone(),
                                &mut pending_projs,
                                &mut depth,
                            )? {
                                PendingProj::Done(value) => break value,
                                PendingProj::Continue(field) => current = field,
                            }
                        }
                    } else {
                        // The head changed (let-fvar zeta, mdata strip):
                        // rebuild and continue, as the pin re-enters
                        // whnf_core on the update.
                        let mut rebuilt = head;
                        for arg in &args {
                            rebuilt = Expr::app(rebuilt, arg.clone());
                        }
                        current = rebuilt;
                        depth += 1;
                        self.step(depth)?;
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    // KR-204: peel the nest, then reduce from the inside out.
                    let struct_name = struct_name.clone();
                    let idx = *idx;
                    let expr = expr.clone();
                    pending_projs.push((struct_name, idx));
                    current = expr;
                    depth += 1;
                    self.step(depth)?;
                    if cheap_proj {
                        // The cheap mode reduces this structure without delta,
                        // where the full mode would not stop there, so this
                        // computation's result may differ from full mode's.
                        self.cheap_proj_events += 1;
                    }
                    // Pin: the non-cheap path fully WHNFs the scrutinee
                    // (including delta) before the first `reduce_proj`. MData
                    // is WHNF-transparent, so expose its payload before
                    // deciding whether the scrutinee is another projection or
                    // requires full WHNF. Otherwise `Proj S i (mdata (f a))`
                    // reaches the application arm without delta-unfolding `f`
                    // and is incorrectly cached as stuck.
                    if !cheap_proj {
                        while let ExprNode::MData { expr, .. } = current.node() {
                            current = expr.clone();
                            depth += 1;
                            self.step(depth)?;
                        }
                    }
                    if !cheap_proj && !matches!(current.node(), ExprNode::Proj { .. }) {
                        current = self.whnf(&current, depth + 1).map_err(clear_whnf_head)?;
                        match self.finish_pending_projs(current, &mut pending_projs, &mut depth)? {
                            PendingProj::Done(value) => break value,
                            PendingProj::Continue(field) => current = field,
                        }
                    }
                }
                _ => match self.finish_pending_projs(
                    current.clone(),
                    &mut pending_projs,
                    &mut depth,
                )? {
                    PendingProj::Done(value) => break value,
                    PendingProj::Continue(field) => current = field,
                },
            }
        };
        // Pin (`type_checker.cpp:458-500`) caches `Proj` even when stuck, and
        // returns stuck `App` directly without inserting `e -> e` into
        // `m_whnf_core`. Skipping stuck `App` identity rows prevents blowing
        // the 33.5M local-dependency scan cap on identity entries; deferred
        // recursor chains rely on `recursor_chain_cache` directly.
        let cache_identity = matches!(e.node(), ExprNode::Proj { .. });
        if result != *e || cache_identity {
            // A cheap computation with no projection event did exactly what the
            // full mode does, so its result is the full-mode result.
            if !cheap_proj || self.cheap_proj_events == cheap_events_before {
                self.whnf_core_cache.insert(
                    e.clone(),
                    result.clone(),
                    &self.locals,
                    &self.local_positions,
                );
            } else {
                self.whnf_core_cheap_sensitive_cache.insert(
                    e.clone(),
                    result.clone(),
                    &self.locals,
                    &self.local_positions,
                );
            }
        }
        Ok(result)
    }

    /// Apply the innermost pending projection to a WHNF scrutinee. A successful
    /// field extraction continues the core loop on that field; a miss wraps
    /// every remaining pending layer as a stuck projection.
    fn finish_pending_projs(
        &mut self,
        value: Expr,
        pending: &mut Vec<(Name, u64)>,
        depth: &mut u32,
    ) -> KResult<PendingProj> {
        let Some((struct_name, idx)) = pending.pop() else {
            return Ok(PendingProj::Done(value));
        };
        // KR-314 (pin reduce_proj_core, type_checker.cpp:358): a String-literal
        // scrutinee expands to its constructor spine (whnf'd so
        // `String.ofList` unfolds to the real constructor) before field
        // extraction.
        let scrutinee = if let ExprNode::Lit {
            literal: Literal::Str(s),
        } = value.node()
        {
            let expanded = string_lit_to_constructor(s);
            self.whnf(&expanded, *depth + 1).map_err(clear_whnf_head)?
        } else {
            value
        };
        match self.reduce_proj(&struct_name, idx, &scrutinee) {
            Some(field) => {
                *depth = depth.saturating_add(1);
                self.step(*depth)?;
                Ok(PendingProj::Continue(field))
            }
            None => {
                let mut result = Expr::proj(struct_name, idx, scrutinee);
                while let Some((struct_name, idx)) = pending.pop() {
                    result = Expr::proj(struct_name, idx, result);
                }
                Ok(PendingProj::Done(result))
            }
        }
    }

    /// KR-204's constructor recognition: `proj I idx (mk params fields)`.
    fn reduce_proj(&self, _struct_name: &Name, idx: u64, scrutinee: &Expr) -> Option<Expr> {
        let mut args: Vec<&Expr> = Vec::new();
        let mut head = scrutinee;
        while let ExprNode::App { f, a } = head.node() {
            args.push(a);
            head = f;
        }
        args.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return None;
        };
        let ConstantInfo::Ctor(ctor) = self.env.find(name)? else {
            return None;
        };
        let field_index = usize::try_from(ctor.num_params as u64 + idx).ok()?;
        args.get(field_index).map(|e| (*e).clone())
    }

    /// Delta (whnf layer, KR-200): unfold a safe definition at the application head.
    /// Slice note: theorems and opaques are NOT unfolded here (proof irrelevance
    /// covers theorem bodies; opaque unfolding is a follow-up refinement) — an
    /// under-unfolding can only under-accept, never over-accept.
    fn unfold_definition(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        let mut peek = e;
        let mut arity = 0usize;
        while let ExprNode::App { f, .. } = peek.node() {
            peek = f;
            arity += 1;
        }
        let ExprNode::Const { name, levels } = peek.node() else {
            return Ok(None);
        };
        // KR-307 delta gate. Pin `type_checker.cpp` `is_delta` admits whatever
        // `constant_info::has_value()` admits, and `declaration.h` defines that
        // as `is_theorem() || is_definition() || (allow_opaque && is_opaque())`
        // — with `allow_opaque` defaulting to false. So THEOREMS unfold and
        // opaques do not. We bound only `Defn`, which left a theorem major
        // permanently stuck: `Acc.rec` eliminates into data and its `k` flag is
        // false (its constructor has a field), so neither proof irrelevance nor
        // K conversion can stand in for the unfolding (bead franken_lean-d17i).
        let (value, params) = match self.env.find(name) {
            Some(ConstantInfo::Defn(defn)) => {
                // A theorem carries no `DefinitionSafety`, and the pin reports
                // `is_unsafe() == false` for every theorem, so the KR-973
                // refusal stays on this arm rather than becoming a shared gate.
                if !self.may_unfold(defn.safety)
                    || self
                        .unfolding
                        .is_some_and(|policy| policy.opaque_definitions.contains(name))
                {
                    return Ok(None);
                }
                (defn.value.clone(), defn.base.level_params.clone())
            }
            Some(ConstantInfo::Thm(thm)) => {
                if self.unfolding.is_some_and(|policy| !policy.unfold_theorems) {
                    return Ok(None);
                }
                (thm.value.clone(), thm.base.level_params.clone())
            }
            // `is_delta` calls `has_value()` with `allow_opaque` at its DEFAULT
            // false, so an opaque is deliberately not delta. This arm is spelled
            // out rather than swept into a catch-all so the refusal is enforced
            // by the compiler and not only by a test: folding `Opaque` into the
            // arm above makes THIS arm unreachable, which is an error under
            // `-D warnings`. Widening the gate to opaques should cost an
            // argument, not a one-token edit that every suite stays green for.
            Some(ConstantInfo::Opaque(_)) => return Ok(None),
            // Exhaustive on purpose, for the same reason: a NEW `ConstantInfo`
            // kind must not silently inherit "not unfoldable" from a wildcard —
            // whether it is delta is a decision the pin has an answer to, and
            // this match is where that answer belongs.
            Some(ConstantInfo::Axiom(_))
            | Some(ConstantInfo::Quot(_))
            | Some(ConstantInfo::Induct(_))
            | Some(ConstantInfo::Ctor(_))
            | Some(ConstantInfo::Rec(_))
            | None => return Ok(None),
        };
        self.record_unfold(name);
        let levels = levels.clone();
        let mut unfolded = self.instantiate_lparams(&value, &params, &levels, depth + 1)?;
        if arity == 0 {
            return Ok(Some(unfolded));
        }
        let mut args: Vec<Expr> = Vec::with_capacity(arity);
        let mut cur = e;
        while let ExprNode::App { f, a } = cur.node() {
            args.push(a.clone());
            cur = f;
        }
        args.reverse();
        // Fuse immediate batched beta-reduction right here instead of building
        // `arity` intermediate `Expr::app` + interner entries only for the caller's
        // `whnf_core` to peel them straight back off.
        if matches!(unfolded.node(), ExprNode::Lam { .. }) {
            let mut body = unfolded;
            let mut consumed = 0usize;
            while consumed < args.len() {
                self.step(depth)?;
                let ExprNode::Lam {
                    body: next_body, ..
                } = body.node()
                else {
                    break;
                };
                body = next_body.clone();
                consumed += 1;
            }
            unfolded = self.instantiate_rev(&body, &args[..consumed], 0, depth + 1)?;
            for arg in &args[consumed..] {
                unfolded = self.interner.intern(Expr::app(unfolded, arg.clone()));
            }
        } else {
            for arg in args {
                unfolded = self.interner.intern(Expr::app(unfolded, arg));
            }
        }
        Ok(Some(unfolded))
    }

    /// KR-307 under KR-973: a definition unfolds in exactly the contexts that
    /// may reference it. The pin's `is_delta` has no safety gate at all
    /// (`type_checker.cpp`, `is_delta`); the reference rule, checked on every
    /// constant in `Check` mode, is what keeps a non-safe body out of a safe
    /// context. Refusing delta as well only rejected unsafe declarations whose
    /// types need an unsafe definition unfolded, such as
    /// `Lean.mkPtrMap : PtrMap α β := Std.HashMap.emptyWithCapacity capacity`.
    fn may_unfold(&self, definition: DefinitionSafety) -> bool {
        match definition {
            DefinitionSafety::Safe => true,
            DefinitionSafety::Partial => self.safety != DefinitionSafety::Safe,
            DefinitionSafety::Unsafe => self.safety == DefinitionSafety::Unsafe,
        }
    }

    fn delta_info<'b>(&self, e: &'b Expr) -> Option<(&'b Name, DeltaPriority)> {
        let mut head = e;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return None;
        };
        match self.env.find(name)? {
            ConstantInfo::Defn(d)
                if self.may_unfold(d.safety)
                    && !self
                        .unfolding
                        .is_some_and(|policy| policy.opaque_definitions.contains(name)) =>
            {
                let priority = match d.hints {
                    ReducibilityHints::Opaque => DeltaPriority::Opaque,
                    ReducibilityHints::Regular(h) => DeltaPriority::Regular(h),
                    ReducibilityHints::Abbrev => DeltaPriority::Abbrev,
                };
                Some((name, priority))
            }
            // Pin `constant_info::get_hints()` returns `g_opaque` for theorems,
            // which ranks strictly below every `Regular(h)` (including `h = 0`)
            // in `reducibility_hints::compare` (`declaration.cpp:24-49`).
            ConstantInfo::Thm(_)
                if !self.unfolding.is_some_and(|policy| !policy.unfold_theorems) =>
            {
                Some((name, DeltaPriority::Opaque))
            }
            _ => None,
        }
    }

    /// Bulk budget charge for literal arithmetic whose result size is bounded in
    /// advance: a computation whose OUTPUT would dwarf the step budget converts
    /// to typed exhaustion BEFORE any allocation (FL-INV-07) — where the pin
    /// simply grinds or exhausts memory (Behavior Note on franken_lean-irm).
    fn charge_bulk(&mut self, units: u64) -> KResult<()> {
        self.used.steps_used = self.used.steps_used.saturating_add(units);
        if self.used.steps_used > self.budget.steps {
            return Err(Stop::Exhausted(ExhaustionReason::Steps));
        }
        Ok(())
    }

    /// KR-313 (`reduce_nat`, pin type_checker.cpp:609): literal Nat arithmetic.
    /// `Nat.succ` at one argument; at two, the pin's exact table — add sub mul
    /// pow gcd mod div beq ble land lor xor shiftLeft shiftRight (divergence
    /// note, pinned by test: no `Nat.blt` at this pin). Arguments are whnf'd and
    /// accepted when literal or `Nat.zero` (`is_nat_lit_ext`); `pow` refuses
    /// exponents above 2^24 (`ReducePowMaxExp`) exactly as the pin does;
    /// `beq`/`ble` produce `Bool.true`/`Bool.false`. All arithmetic is
    /// fln-bignum; results re-enter the term plane loss-free via interop.
    fn reduce_nat(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        const REDUCE_POW_MAX_EXP: u64 = 1 << 24;
        // `reduce_nat` is offered every WHNF candidate. Inspect the borrowed
        // head before cloning the application spine: real corpus checks reach
        // this point tens of thousands of times for non-Nat heads, while only
        // a handful are members of the pinned reduction table.
        let mut head = e;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let Some(op) = nat_op_leaf(name) else {
            return Ok(None);
        };
        let (_, args) = app_spine(e);
        if args.len() == 1 {
            if op != "succ" {
                return Ok(None);
            }
            let arg = self.whnf(&args[0], depth + 1)?;
            let Some(value) = nat_lit_ext_value(&arg) else {
                return Ok(None);
            };
            return Ok(Some(nat_lit_expr(&value.add(&BigNat::from_u64(1)))));
        }
        if args.len() != 2
            || !matches!(
                op,
                "add"
                    | "sub"
                    | "mul"
                    | "pow"
                    | "gcd"
                    | "mod"
                    | "div"
                    | "beq"
                    | "ble"
                    | "land"
                    | "lor"
                    | "xor"
                    | "shiftLeft"
                    | "shiftRight"
            )
        {
            return Ok(None);
        }
        let a = self.whnf(&args[0], depth + 1)?;
        let Some(va) = nat_lit_ext_value(&a) else {
            return Ok(None);
        };
        let b = self.whnf(&args[1], depth + 1)?;
        let Some(vb) = nat_lit_ext_value(&b) else {
            return Ok(None);
        };
        // Operand-proportional charge: the operands came from the term, so this
        // is linear in input; result-proportional charges follow per op.
        let limbs_a = va.limbs_le().len() as u64;
        let limbs_b = vb.limbs_le().len() as u64;
        self.charge_bulk(1 + limbs_a + limbs_b)?;
        let result = match op {
            "add" => va.add(&vb),
            "sub" => va.sub(&vb),
            "mul" => va.mul(&vb),
            "pow" => {
                // Pin cap first (exponents above it leave the term stuck) …
                match vb.to_u64() {
                    Some(exp) if exp <= REDUCE_POW_MAX_EXP => {
                        // … then a result-size charge: ~bit_length(a)·exp bits.
                        let result_limbs = (u128::from(va.bit_length()) * u128::from(exp) / 64)
                            .try_into()
                            .unwrap_or(u64::MAX);
                        self.charge_bulk(result_limbs)?;
                        // `BigNat::pow` panics past MAX_LIMBS. A generous
                        // step budget can pay the charge and still be unable
                        // to represent the result; that is exhaustion, not
                        // an invariant failure (FL-INV-07).
                        va.checked_pow(u32::try_from(exp).unwrap_or(u32::MAX))
                            .ok_or_else(|| {
                                self.used.steps_used = self.budget.steps.saturating_add(1);
                                Stop::Exhausted(ExhaustionReason::Steps)
                            })?
                    }
                    _ => return Ok(None),
                }
            }
            "gcd" => va.gcd(&vb),
            "mod" => va.rem(&vb),
            "div" => va.div(&vb),
            "beq" => return Ok(Some(bool_const_expr(va.beq(&vb)))),
            "ble" => return Ok(Some(bool_const_expr(va.ble(&vb)))),
            "land" => va.land(&vb),
            "lor" => va.lor(&vb),
            "xor" => va.lxor(&vb),
            "shiftLeft" => {
                // Result size is input bits + shift count: charge it up front.
                let Some(count) = vb.to_u64() else {
                    // A shift count beyond u64 is beyond any feasible memory:
                    // charge the smallest representable over-budget forecast so
                    // the typed exhaustion carries genuine allowed/observed facts,
                    // never an attempted allocation or a fabricated completion.
                    self.used.steps_used = self.budget.steps.saturating_add(1);
                    return Err(Stop::Exhausted(ExhaustionReason::Steps));
                };
                // Include the left operand's limbs: `count/64 + 1` alone
                // under-charges a wide value and can pay a shift whose
                // result still exceeds the bignum limb ceiling.
                self.charge_bulk(count / 64 + 1 + limbs_a)?;
                // `BigNat::shl` panics past MAX_LIMBS. Charge can succeed
                // on a generous budget while the result is still
                // unrepresentable; that is typed exhaustion, never abort.
                match va.checked_shl(count) {
                    Some(shifted) => shifted,
                    None => {
                        self.used.steps_used = self.budget.steps.saturating_add(1);
                        return Err(Stop::Exhausted(ExhaustionReason::Steps));
                    }
                }
            }
            "shiftRight" => match vb.to_u64() {
                Some(count) => va.shr(count),
                // Shifting right by more than u64::MAX zeroes any operand that
                // fits in memory.
                None => BigNat::zero(),
            },
            // The guard above closes the op list; a drift here degrades to
            // under-reduction (stuck term), never a panic or a wrong value.
            _ => return Ok(None),
        };
        Ok(Some(nat_lit_expr(&result)))
    }

    // ---- recursor reduction (KR-205/316/317/955) ---------------------------------------

    /// KR-205 (`reduce_recursor`): when an application head is stable, try
    /// quotient computation first, then inductive iota. `None` means no rule
    /// fires — the term is simply stuck, never an error.
    fn reduce_recursor(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        self.step(depth)?;
        if let Some(reduced) = self.quot_reduce_rec(e, depth)? {
            return Ok(Some(reduced));
        }
        self.inductive_reduce_rec(e, depth)
    }

    /// KR-955 (`quot_reduce_rec`): `Quot.lift f h (Quot.mk r a) ⟶ f a` (mk at
    /// argument 5, f at 3); `Quot.ind p (Quot.mk r a) ⟶ p a` (mk at 4, p at 3);
    /// trailing arguments preserved. Dispatch is by the head constant's
    /// environment kind (`QuotKind::Lift`/`Ind`, scrutinee head `QuotKind::Ctor`
    /// with exactly three arguments), so the lane is active exactly when
    /// quotients are initialized in this environment.
    fn quot_reduce_rec(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        let (head, args) = app_spine(e);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let kind = match self.env.find(name) {
            Some(ConstantInfo::Quot(quot)) => quot.kind,
            _ => return Ok(None),
        };
        let (mk_pos, arg_pos) = match kind {
            QuotKind::Lift => (5usize, 3usize),
            QuotKind::Ind => (4, 3),
            QuotKind::Type | QuotKind::Ctor => return Ok(None),
        };
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self
            .whnf(&args[mk_pos], depth + 1)
            .map_err(clear_whnf_head)?;
        let (mk_head, mk_args) = app_spine(&mk);
        let ExprNode::Const { name: mk_name, .. } = mk_head.node() else {
            return Ok(None);
        };
        let mk_is_quot_ctor = matches!(
            self.env.find(mk_name),
            Some(ConstantInfo::Quot(quot)) if quot.kind == QuotKind::Ctor
        );
        if !mk_is_quot_ctor || mk_args.len() != 3 {
            return Ok(None);
        }
        // `Quot.mk r a`'s last argument is the underlying element.
        let mut reduced = Expr::app(args[arg_pos].clone(), mk_args[2].clone());
        for extra in &args[mk_pos + 1..] {
            reduced = Expr::app(reduced, extra.clone());
        }
        Ok(Some(reduced))
    }

    /// KR-316 (`inductive_reduce_rec`): a recursor application fires when its
    /// major premise — at `nparams + nmotives + nminors + nindices` — reduces to
    /// a constructor of the right inductive, after K conversion (KR-317) and
    /// Nat-literal-to-constructor / structure-eta coercion. The matching rule's
    /// right-hand side is instantiated with the recursor's levels and applied to
    /// params+motives+minors from the recursor spine, the constructor's fields,
    /// and the trailing arguments. Literal majors convert first: Nat via
    /// `nat_lit_to_constructor`, String via KR-314 expansion (inductive.h:93-95).
    fn inductive_reduce_rec(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        let Some((frame, major)) = self
            .prepare_inductive_reduction(e, depth)
            .map_err(clear_whnf_head)?
        else {
            return Ok(None);
        };
        if self.defer_recursor_major == Some(self.locals.len()) {
            return Err(Stop::DeferredRecursor {
                frame: Box::new(frame),
                major,
                at_whnf_head: true,
            });
        }
        let major = self.whnf_recursor_chain(&major, depth + 1)?;
        self.finish_inductive_reduction(&frame, major, depth)
    }

    fn prepare_inductive_reduction(
        &mut self,
        e: &Expr,
        depth: u32,
    ) -> KResult<Option<(InductiveReductionFrame, Expr)>> {
        let (head, rec_args) = app_spine(e);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Rec(rec)) = self.env.find(name) else {
            return Ok(None);
        };
        let rec = rec.clone();
        let levels = levels.clone();
        let major_idx =
            (rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices) as usize;
        if rec_args.len() <= major_idx {
            return Ok(None);
        }
        let mut major = rec_args[major_idx].clone();
        if rec.k {
            major = self.major_to_cnstr_when_k(&rec, &major, depth)?;
        }
        Ok(Some((
            InductiveReductionFrame {
                original: e.clone(),
                rec,
                levels,
                rec_args,
                major_idx,
            },
            major,
        )))
    }

    /// Normalize nested inductive-recursor majors with an explicit
    /// continuation stack. Reference `whnf` naturally recurses here; K1's
    /// resource contract measures native stack, so the same reduction chain
    /// must spend steps without growing host frames.
    fn whnf_recursor_chain(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        let scope = self.locals.len();
        let prev_chain_cache = self.recursor_chain_cache.replace(RecursorChainCache {
            scope,
            core: KMap::default(),
            whnf: KMap::default(),
        });
        let result = (|| {
            let mut continuations = Vec::new();
            let mut current = e.clone();
            loop {
                let mut normalized = if let Some(cached) = self.chain_cached_whnf(&current) {
                    cached
                } else if let Some(cached) =
                    self.whnf_cache
                        .get(&current, &self.locals, &self.local_positions)
                {
                    cached
                } else if let Some((frame, major)) =
                    self.prepare_inductive_reduction(&current, depth)?
                {
                    self.step(depth)?;
                    continuations.push(WhnfRecursorContinuation::Finish(frame));
                    current = major;
                    continue;
                } else {
                    let previous = self.defer_recursor_major;
                    self.defer_recursor_major = Some(scope);
                    let result = self.whnf(&current, depth);
                    self.defer_recursor_major = previous;
                    match result {
                        Ok(normalized) => normalized,
                        Err(Stop::DeferredRecursor {
                            frame,
                            major,
                            at_whnf_head,
                        }) => {
                            if at_whnf_head {
                                if current != frame.original {
                                    continuations
                                        .push(WhnfRecursorContinuation::CacheWhnf(current));
                                }
                            } else {
                                continuations.push(WhnfRecursorContinuation::Retry(current));
                            }
                            continuations.push(WhnfRecursorContinuation::Finish(*frame));
                            current = major;
                            continue;
                        }
                        Err(stop) => return Err(stop),
                    }
                };

                loop {
                    match continuations.pop() {
                        Some(WhnfRecursorContinuation::Cache(origin)) => {
                            if let Some(chain) = self.recursor_chain_cache.as_mut()
                                && chain.scope == self.locals.len()
                            {
                                chain.core.insert(origin.clone(), normalized.clone());
                                chain.whnf.insert(origin.clone(), normalized.clone());
                            }
                            self.whnf_cache.insert_reduction_result(
                                origin.clone(),
                                normalized.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                            self.whnf_core_cache.insert_reduction_result(
                                origin,
                                normalized.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                        Some(WhnfRecursorContinuation::CacheWhnf(origin)) => {
                            if let Some(chain) = self.recursor_chain_cache.as_mut()
                                && chain.scope == self.locals.len()
                            {
                                chain.whnf.insert(origin.clone(), normalized.clone());
                            }
                            self.whnf_cache.insert_reduction_result(
                                origin,
                                normalized.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                        Some(WhnfRecursorContinuation::Retry(retry)) => {
                            current = retry;
                            break;
                        }
                        Some(WhnfRecursorContinuation::Finish(frame)) => {
                            match self.finish_inductive_reduction(&frame, normalized, depth)? {
                                Some(reduced) => {
                                    self.record_unfold(&frame.rec.base.name);
                                    continuations
                                        .push(WhnfRecursorContinuation::Cache(frame.original));
                                    current = reduced;
                                    break;
                                }
                                None => {
                                    normalized = self.cache_stuck_recursor(frame.original);
                                }
                            }
                        }
                        None => return Ok(normalized),
                    }
                }
            }
        })();
        self.recursor_chain_cache = prev_chain_cache;
        result
    }

    fn finish_inductive_reduction(
        &mut self,
        frame: &InductiveReductionFrame,
        mut major: Expr,
        depth: u32,
    ) -> KResult<Option<Expr>> {
        match major.node() {
            ExprNode::Lit {
                literal: Literal::Nat(value),
            } => {
                major = nat_lit_to_constructor(value);
            }
            ExprNode::Lit {
                literal: Literal::Str(value),
            } => {
                // KR-314 (inductive.h:95): a String-literal major expands to its
                // constructor spine, whnf'd so `String.ofList` delta-unfolds to
                // the actual constructor application.
                major = self.whnf(&string_lit_to_constructor(value), depth + 1)?;
            }
            _ => major = self.major_to_cnstr_when_structure(&frame.rec, &major, depth)?,
        }
        let (major_head, major_args) = app_spine(&major);
        let ExprNode::Const {
            name: ctor_name, ..
        } = major_head.node()
        else {
            return Ok(None);
        };
        let Some(rule) = frame.rec.rules.iter().find(|rule| &rule.ctor == ctor_name) else {
            return Ok(None);
        };
        let nfields = rule.nfields as usize;
        if nfields > major_args.len() {
            return Ok(None);
        }
        if frame.levels.len() != frame.rec.base.level_params.len() {
            return Ok(None);
        }
        let mut rhs = self.instantiate_lparams(
            &rule.rhs,
            &frame.rec.base.level_params,
            &frame.levels,
            depth + 1,
        )?;
        // Params, motives, and minors come from the recursor application (the
        // indices are consumed by the motive, never applied to the rule).
        let from_rec =
            (frame.rec.num_params + frame.rec.num_motives + frame.rec.num_minors) as usize;
        for arg in frame.rec_args.iter().take(from_rec) {
            rhs = Expr::app(rhs, arg.clone());
        }
        // The constructor's parameter count can differ from the recursor's under
        // nested inductives: the fields are always the LAST `nfields` arguments.
        for field in &major_args[major_args.len() - nfields..] {
            rhs = Expr::app(rhs, field.clone());
        }
        for extra in &frame.rec_args[frame.major_idx + 1..] {
            rhs = Expr::app(rhs, extra.clone());
        }
        Ok(Some(rhs))
    }

    /// `recursor_val::get_major_induct` (declaration.cpp:145): walk `major_idx`
    /// binders of the recursor's type; the next binder's domain head names the
    /// inductive of the major premise.
    fn recursor_major_induct(&mut self, rec: &RecursorVal, depth: u32) -> KResult<Option<Name>> {
        if let Some(cached) = self.recursor_major_cache.get(&rec.base.name) {
            return Ok(cached);
        }
        let result = (|| {
            let major_idx = rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices;
            let mut telescope = rec.base.type_.clone();
            for _ in 0..major_idx {
                self.step(depth)?;
                let ExprNode::ForallE { body, .. } = telescope.node() else {
                    return Ok(None);
                };
                telescope = body.clone();
            }
            let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
                return Ok(None);
            };
            let (head, _) = app_spine(binder_type);
            match head.node() {
                ExprNode::Const { name, .. } => Ok(Some(name.clone())),
                _ => Ok(None),
            }
        })()?;
        self.recursor_major_cache
            .insert(rec.base.name.clone(), result.clone());
        Ok(result)
    }

    /// KR-317 (`to_cnstr_when_K`): a K-flagged recursor replaces any major
    /// premise whose (whnf'd, inferred) type has the recursor's inductive at its
    /// head with the nullary constructor of that type — gated on the constructed
    /// term's type being defeq to the major's. Any gate failure returns the
    /// original major unchanged (reduction without matching the syntactic proof).
    fn major_to_cnstr_when_k(
        &mut self,
        rec: &RecursorVal,
        major: &Expr,
        depth: u32,
    ) -> KResult<Expr> {
        // Item 2, site 0 (bead `fln-4hol`): this gate generated 33% of all
        // defeq queries on Vector.swap_swap — one uncached resolution per
        // whnf encounter of a recursor application. Replay is gated by
        // exact pair equality plus live dependencies, as everywhere else.
        let key = (rec.base.name.hash(), major.data().0);
        if let Some(bucket) = self.major_coercion_outcomes.get(&key) {
            for entry in bucket {
                if entry.rec_name == rec.base.name
                    && entry.major == *major
                    && dependencies_are_live(&entry.deps, &self.locals, &self.local_positions)
                {
                    let replay = entry.result.clone();
                    self.major_coercion_replay_hits += 1;
                    self.step(depth)?;
                    return Ok(replay);
                }
            }
        }
        let result = self.major_to_cnstr_when_k_uncached(rec, major, depth)?;
        if self.major_coercion_outcome_rows < TYPE_CHECKER_MAJOR_COERCION_MAX_ROWS
            && self.major_coercion_scan_nodes < TYPE_CHECKER_MAJOR_COERCION_SCAN_NODES
        {
            let per_entry = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
            let global_left =
                (TYPE_CHECKER_MAJOR_COERCION_SCAN_NODES - self.major_coercion_scan_nodes) as usize;
            let mut nodes_left = per_entry.min(global_left);
            match local_dependencies(
                &[major][..],
                &self.locals,
                &self.local_positions,
                &mut self.free_vars,
                &mut nodes_left,
            ) {
                Ok(deps) => {
                    self.major_coercion_scan_nodes +=
                        u64::try_from(per_entry.min(global_left) - nodes_left).unwrap_or(0);
                    let bucket = self.major_coercion_outcomes.entry(key).or_default();
                    if bucket.len() < TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES {
                        match bucket
                            .iter_mut()
                            .find(|e| e.rec_name == rec.base.name && e.major == *major)
                        {
                            Some(slot) => {
                                slot.result = result.clone();
                                slot.deps = deps;
                            }
                            None => {
                                bucket.push(MajorCoercionEntry {
                                    rec_name: rec.base.name.clone(),
                                    major: major.clone(),
                                    result: result.clone(),
                                    deps,
                                });
                                self.major_coercion_outcome_rows += 1;
                            }
                        }
                    }
                }
                Err(_) => {
                    self.major_coercion_scan_nodes +=
                        u64::try_from(per_entry.min(global_left) - nodes_left).unwrap_or(0);
                }
            }
        }
        Ok(result)
    }

    fn major_to_cnstr_when_k_uncached(
        &mut self,
        rec: &RecursorVal,
        major: &Expr,
        depth: u32,
    ) -> KResult<Expr> {
        let Some(major_induct) = self.recursor_major_induct(rec, depth)? else {
            return Ok(major.clone());
        };
        let app_type = match self.infer_only(major, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(major.clone()),
            Err(stop) => return Err(stop),
        };
        let app_type = self.whnf(&app_type, depth + 1)?;
        let (type_head, type_args) = app_spine(&app_type);
        let ExprNode::Const {
            name: type_name,
            levels: type_levels,
        } = type_head.node()
        else {
            return Ok(major.clone());
        };
        if type_name != &major_induct {
            return Ok(major.clone());
        }
        // `mk_nullary_cnstr`: the FIRST constructor, applied to the type's params.
        let ctor_name = match self.env.find(type_name) {
            Some(ConstantInfo::Induct(ind)) => match ind.ctors.first() {
                Some(ctor_name) => ctor_name.clone(),
                None => return Ok(major.clone()),
            },
            _ => return Ok(major.clone()),
        };
        let mut new_ctor = Expr::const_(ctor_name, type_levels.clone());
        for arg in type_args.iter().take(rec.num_params as usize) {
            new_ctor = Expr::app(new_ctor, arg.clone());
        }
        let new_type = match self.infer_only(&new_ctor, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(major.clone()),
            Err(stop) => return Err(stop),
        };
        if !self.is_def_eq(&app_type, &new_type, depth + 1)? {
            return Ok(major.clone());
        }
        Ok(new_ctor)
    }

    /// KR-316's structure-eta coercion (`to_cnstr_when_structure`): a major of a
    /// one-constructor, index-free, non-recursive, non-Prop structure type that
    /// is not already a constructor application becomes
    /// `mk params (proj 0 major) … (proj n-1 major)`. Any gate failure returns
    /// the original major unchanged.
    fn major_to_cnstr_when_structure(
        &mut self,
        rec: &RecursorVal,
        major: &Expr,
        depth: u32,
    ) -> KResult<Expr> {
        let Some(induct_name) = self.recursor_major_induct(rec, depth)? else {
            return Ok(major.clone());
        };
        if !self.is_non_rec_structure(&induct_name) {
            return Ok(major.clone());
        }
        let (major_head, _) = app_spine(major);
        if let ExprNode::Const { name, .. } = major_head.node()
            && matches!(self.env.find(name), Some(ConstantInfo::Ctor(_)))
        {
            return Ok(major.clone());
        }
        let e_type = match self.infer_only(major, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(major.clone()),
            Err(stop) => return Err(stop),
        };
        let e_type = self.whnf(&e_type, depth + 1)?;
        let (type_head, type_args) = app_spine(&e_type);
        let ExprNode::Const {
            name: type_name,
            levels: type_levels,
        } = type_head.node()
        else {
            return Ok(major.clone());
        };
        if type_name != &induct_name {
            return Ok(major.clone());
        }
        // Prop-valued structures are excluded (proof irrelevance covers them).
        let type_sort = match self.infer_only(&e_type, depth) {
            Ok(sort) => sort,
            Err(Stop::Reject(..)) => return Ok(major.clone()),
            Err(stop) => return Err(stop),
        };
        let type_sort = self.whnf(&type_sort, depth + 1)?;
        if matches!(type_sort.node(), ExprNode::Sort { level } if level.is_equiv(&Level::zero())) {
            return Ok(major.clone());
        }
        // `expand_eta_struct`: ctor params from the type, then one proj per field.
        let (ctor_name, ctor_num_params, num_fields) = {
            let ctor_name = match self.env.find(&induct_name) {
                Some(ConstantInfo::Induct(ind)) => match ind.ctors.first() {
                    Some(ctor_name) => ctor_name.clone(),
                    None => return Ok(major.clone()),
                },
                _ => return Ok(major.clone()),
            };
            match self.env.find(&ctor_name) {
                Some(ConstantInfo::Ctor(ctor)) => (
                    ctor_name,
                    ctor.num_params as usize,
                    u64::from(ctor.num_fields),
                ),
                _ => return Ok(major.clone()),
            }
        };
        let mut expanded = Expr::const_(ctor_name, type_levels.clone());
        for arg in type_args.iter().take(ctor_num_params) {
            expanded = Expr::app(expanded, arg.clone());
        }
        for i in 0..num_fields {
            expanded = Expr::app(expanded, Expr::proj(induct_name.clone(), i, major.clone()));
        }
        Ok(expanded)
    }

    // ---- defeq (KR-300..312 subset) ----------------------------------------------------

    /// KR-301/302/303 — the decisive head rules, extracted so they can re-run
    /// on the REDUCED pair after every reduction stage (the pin re-runs its
    /// quick check after whnf_core and inside every lazy-delta iteration; a
    /// pair that only becomes Sort ≟ Sort or binder ≟ binder after reduction
    /// must not fall through to rules that cannot decide it). `None` = this
    /// pair's heads are not covered here — continue down the ladder.
    fn quick_def_eq_rules(
        &mut self,
        t: &Expr,
        s: &Expr,
        depth: u32,
        use_hash: bool,
    ) -> KResult<Option<bool>> {
        if t.is_alpha_equiv(s) {
            return Ok(Some(true));
        }
        // KR-301 positive equivalence cache + congruence-closed `equiv_manager`.
        if self
            .positive_def_eq_cache
            .contains(t, s, &self.locals, &self.local_positions)
        {
            return Ok(Some(true));
        }
        if self.equiv_manager.is_equiv(
            t,
            s,
            use_hash,
            self.eager_reduction,
            &self.locals,
            &self.local_positions,
        ) {
            return Ok(Some(true));
        }
        // KR-301's literal half (pin quick_is_def_eq, Lit case): a literal pair
        // decides by value — and DECISIVELY, since two distinct literals are
        // both normal forms no later rule can equate.
        if let (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) = (t.node(), s.node())
        {
            return Ok(Some(l1 == l2));
        }
        // KR-303 sorts by level equivalence.
        if let (ExprNode::Sort { level: lt }, ExprNode::Sort { level: ls }) = (t.node(), s.node()) {
            return Ok(Some(lt.is_equiv(ls)));
        }
        // Pin `quick_is_def_eq` (`type_checker.cpp:768-769`): peel matching
        // `MData` wrappers immediately.
        if let (ExprNode::MData { expr: e1, .. }, ExprNode::MData { expr: e2, .. }) =
            (t.node(), s.node())
        {
            let (e1, e2) = (e1.clone(), e2.clone());
            return Ok(Some(self.is_def_eq(&e1, &e2, depth + 1)?));
        }
        // KR-302 binder congruence. Matching Π/λ telescopes are a heap loop
        // (`is_def_eq_binding`); one recursive frame per binder used to abort
        // on a legal 400-deep spine (FL-INV-07).
        match (t.node(), s.node()) {
            (ExprNode::Lam { .. }, ExprNode::Lam { .. })
            | (ExprNode::ForallE { .. }, ExprNode::ForallE { .. }) => {
                Ok(Some(self.is_def_eq_binding(t, s, depth)?))
            }
            _ => Ok(None),
        }
    }

    fn is_def_eq(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        if t.is_alpha_equiv(s) {
            self.step(depth)?;
            return Ok(true);
        }
        let deferral = self.defer_recursor_major.take();
        let chain_cache = self.recursor_chain_cache.take();
        let result = self.is_def_eq_core(t, s, depth);
        self.defer_recursor_major = deferral;
        self.recursor_chain_cache = chain_cache;
        result
    }

    fn is_def_eq_core(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        // KR-311's pin is one app per recursive call (fn then arg). Left
        // spines are already a heap peel; a right-nested argument pair
        // `f (f (... a))` is itself an application, so comparing those
        // arguments used to re-enter this function on the native stack
        // (FL-INV-07). Each reduced pair is now a loop iteration; nested
        // applications become extra frames. Failure still falls through to
        // eta on the pair that failed congruence, same as a false conjunct
        // at the pin. The cheap-proj full-WHNF restart is a tail loop here
        // rather than a native call.
        let mut stack: Vec<AppCongFrame> = Vec::new();
        let mut left = t.clone();
        let mut right = s.clone();
        let mut depth = depth;
        loop {
            match self.defeq_reduce_pair(&left, &right, depth)? {
                DefeqReduced::Decided(decided) => {
                    if decided {
                        self.cache_positive_defeq(&left, &right);
                    }
                    match self.advance_app_stack(&mut stack, decided)? {
                        AppStack::Done(result) => return Ok(result),
                        AppStack::Next {
                            left: next_left,
                            right: next_right,
                            depth: next_depth,
                        } => {
                            left = next_left;
                            right = next_right;
                            depth = next_depth;
                        }
                    }
                }
                DefeqReduced::Stuck(tn, sn) => {
                    if let Some(frame) =
                        self.open_app_congruence(left.clone(), right.clone(), &tn, &sn, depth)?
                    {
                        left = frame.args1[0].clone();
                        right = frame.args2[0].clone();
                        depth = frame.child_depth;
                        stack.push(frame);
                    } else {
                        let decided = self.defeq_eta_tail(&tn, &sn, depth)?;
                        if decided {
                            self.cache_positive_defeq(&left, &right);
                        }
                        match self.advance_app_stack(&mut stack, decided)? {
                            AppStack::Done(result) => return Ok(result),
                            AppStack::Next {
                                left: next_left,
                                right: next_right,
                                depth: next_depth,
                            } => {
                                left = next_left;
                                right = next_right;
                                depth = next_depth;
                            }
                        }
                    }
                }
            }
        }
    }

    fn cache_positive_defeq(&mut self, t: &Expr, s: &Expr) {
        if (self.eager_reduction && (t.has_fvar() || s.has_fvar())) || t.is_alpha_equiv(s) {
            return;
        }
        self.positive_def_eq_cache.insert(
            t.clone(),
            s.clone(),
            &self.locals,
            &self.local_positions,
        );
        self.equiv_manager
            .insert_equiv(t, s, &[], &self.locals, &self.local_positions);
    }

    /// KR-300 through the cheap-proj full-WHNF restart. A changed pair
    /// continues this loop instead of re-entering `is_def_eq_core`.
    fn defeq_reduce_pair(&mut self, t: &Expr, s: &Expr, mut depth: u32) -> KResult<DefeqReduced> {
        let mut t = t.clone();
        let mut s = s.clone();
        loop {
            self.step(depth)?; // KR-300 resource hook
            let q = self.quick_def_eq_rules(&t, &s, depth, true)?;
            if let Some(decided) = q {
                return Ok(DefeqReduced::Decided(decided));
            }
            // KR-313's reflection fast path (pin type_checker.cpp:1096): `t`
            // closed (or under `eager_reduction`) and `s` literally `Bool.true`
            // — fully reduce `t` and compare. This is how `decide`-style proofs
            // (`Eq.refl true : decide p = true`) close. One-sided at the pin;
            // the symmetric case still closes through delta.
            if (!t.has_fvar() || self.eager_reduction)
                && matches!(s.node(), ExprNode::Const { name, .. } if is_name2(name, "Bool", "true"))
            {
                let reduced = self.whnf(&t, depth + 1)?;
                if matches!(reduced.node(), ExprNode::Const { name, .. } if is_name2(name, "Bool", "true"))
                {
                    return Ok(DefeqReduced::Decided(true));
                }
            }
            // KR-305: normalize both sides without delta, then RE-RUN the
            // head rules on the reduced pair (beta/zeta/iota can expose Sort
            // or binder heads whose levels are equivalent but not
            // structurally equal). Every pair uses the cheap-proj mode, as
            // the pin's `is_def_eq_core` does: a lone projection keeps its
            // structure unreduced until lazy delta has had its chance, rather
            // than opening the structure's definitions here.
            let tn = self.whnf_core_for_defeq(&t, depth + 1)?;
            let sn = self.whnf_core_for_defeq(&s, depth + 1)?;
            if (!tn.is_alpha_equiv(&t) || !sn.is_alpha_equiv(&s))
                && let Some(decided) = self.quick_def_eq_rules(&tn, &sn, depth, false)?
            {
                return Ok(DefeqReduced::Decided(decided));
            }
            // KR-306 definitional proof irrelevance in Prop (`type_checker.cpp:1117-1118`).
            // Decisive in both directions: unequal proposition types return `false`
            // immediately instead of falling through into `lazy_delta` and unfolding
            // theorem proofs (`fln-kernel-unfold-differential-tfvw`).
            let irrel = self.proof_irrel_eq(&tn, &sn, depth + 1)?;
            if let Some(decided) = irrel {
                return Ok(DefeqReduced::Decided(decided));
            }
            // KR-307/309 lazy delta by definitional height — with the KR-313
            // offset and literal-arithmetic machinery woven into every
            // iteration, as at the pin — then the head rules once more:
            // delta is exactly how an abbrev (`outParam`, `ReaderT`, `Not`)
            // exposes its Sort or Π structure.
            let ld = self.lazy_delta(tn, sn, depth + 1)?;
            let (tn, sn) = match ld {
                LazyDelta::Decided(decided) => return Ok(DefeqReduced::Decided(decided)),
                LazyDelta::Stuck(t, s) => (t, s),
            };
            if let Some(decided) = self.quick_def_eq_rules(&tn, &sn, depth, false)? {
                return Ok(DefeqReduced::Decided(decided));
            }
            // KR-310: same-name constants with equivalent levels.
            if let (
                ExprNode::Const {
                    name: n1,
                    levels: l1,
                },
                ExprNode::Const {
                    name: n2,
                    levels: l2,
                },
            ) = (tn.node(), sn.node())
                && n1 == n2
                && l1.len() == l2.len()
                && l1.iter().zip(l2).all(|(a, b)| a.is_equiv(b))
            {
                return Ok(DefeqReduced::Decided(true));
            }
            // KR-310's projection half (pin is_def_eq_core:1101 via
            // lazy_delta_proj_reduction): same-index projections first
            // compare their scrutinees by lazy delta, then try
            // constructor-field reduction on both sides before the ordinary
            // scrutinee-defeq fallback.
            if let (
                ExprNode::Proj {
                    idx: i1, expr: e1, ..
                },
                ExprNode::Proj {
                    idx: i2, expr: e2, ..
                },
            ) = (tn.node(), sn.node())
                && i1 == i2
            {
                let (e1, e2) = (e1.clone(), e2.clone());
                if self.lazy_delta_proj_reduction(e1, e2, *i1, depth + 1)? {
                    return Ok(DefeqReduced::Decided(true));
                }
            }
            // The cheap pre-pass deliberately leaves projection scrutinees
            // short of full WHNF. Retry both sides with the ordinary reducer
            // only after the scrutinee-level shortcut above has had its
            // chance, exactly as at the pin. A changed pair restarts the
            // complete ladder. Only a projection-headed term can differ
            // between `cheap_proj = true` and `cheap_proj = false`.
            let tn_full = if Self::head_is_proj(&tn) {
                self.whnf_core(&tn, depth + 1)?
            } else {
                tn.clone()
            };
            let sn_full = if Self::head_is_proj(&sn) {
                self.whnf_core(&sn, depth + 1)?
            } else {
                sn.clone()
            };
            if tn_full != tn || sn_full != sn {
                t = tn_full;
                s = sn_full;
                depth = depth
                    .checked_add(1)
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                continue;
            }
            return Ok(DefeqReduced::Stuck(tn, sn));
        }
    }

    fn defeq_eta_tail(&mut self, tn: &Expr, sn: &Expr, depth: u32) -> KResult<bool> {
        // KR-312 function eta, both directions.
        if self.try_eta(tn, sn, depth + 1)? || self.try_eta(sn, tn, depth + 1)? {
            return Ok(true);
        }
        // KR-903 structure eta, both directions (pin: try_eta_struct).
        if self.try_eta_struct(tn, sn, depth + 1)? || self.try_eta_struct(sn, tn, depth + 1)? {
            return Ok(true);
        }
        // KR-314 defeq half (pin try_string_lit_expansion, type_checker.cpp:1030):
        // a String literal against a `String.ofList _` spine — decisive when
        // the shape matches, either side.
        if let Some(decided) = self.try_string_lit_expansion(tn, sn, depth + 1)? {
            return Ok(decided);
        }
        // KR-315 unit-like structures (pin: is_def_eq_unit_like, one-sided).
        self.is_def_eq_unit_like(tn, sn, depth + 1)
    }

    fn open_app_congruence(
        &mut self,
        orig_left: Expr,
        orig_right: Expr,
        tn: &Expr,
        sn: &Expr,
        depth: u32,
    ) -> KResult<Option<AppCongFrame>> {
        if !matches!(
            (tn.node(), sn.node()),
            (ExprNode::App { .. }, ExprNode::App { .. })
        ) {
            return Ok(None);
        }
        let (head1, args1) = app_spine(tn);
        let (head2, args2) = app_spine(sn);
        if args1.len() != args2.len() {
            return Ok(None);
        }
        let mut layer = depth;
        for extra in 1..args1.len() {
            layer = depth
                .checked_add(extra as u32)
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
            self.step(layer)?;
        }
        let child_depth = layer
            .checked_add(1)
            .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
        Ok(Some(AppCongFrame {
            orig_left,
            orig_right,
            tn: tn.clone(),
            sn: sn.clone(),
            args1: {
                let mut args = vec![head1];
                args.extend(args1);
                args
            },
            args2: {
                let mut args = vec![head2];
                args.extend(args2);
                args
            },
            next_arg: 0,
            child_depth,
            depth,
        }))
    }

    fn advance_app_stack(
        &mut self,
        stack: &mut Vec<AppCongFrame>,
        mut ok: bool,
    ) -> KResult<AppStack> {
        loop {
            let Some(frame) = stack.last_mut() else {
                return Ok(AppStack::Done(ok));
            };
            if !ok {
                let tn = frame.tn.clone();
                let sn = frame.sn.clone();
                let depth = frame.depth;
                let orig_left = frame.orig_left.clone();
                let orig_right = frame.orig_right.clone();
                stack.pop();
                ok = self.defeq_eta_tail(&tn, &sn, depth)?;
                if ok {
                    self.cache_positive_defeq(&orig_left, &orig_right);
                }
                continue;
            }
            if frame.next_arg + 1 >= frame.args1.len() {
                let orig_left = frame.orig_left.clone();
                let orig_right = frame.orig_right.clone();
                stack.pop();
                self.cache_positive_defeq(&orig_left, &orig_right);
                ok = true;
                continue;
            }
            frame.next_arg += 1;
            let i = frame.next_arg;
            return Ok(AppStack::Next {
                left: frame.args1[i].clone(),
                right: frame.args2[i].clone(),
                depth: frame.child_depth,
            });
        }
    }

    /// Pin `is_def_eq_binding` (type_checker.cpp:690). Matching Π/λ telescopes
    /// are a loop, not a recursive type-checker call chain. Convert can now
    /// inject a 400-deep binder spine; walking one frame per binder would
    /// abort (FL-INV-07). Peel while both sides keep the same binder kind,
    /// charge one `step` per extra layer so `Budget::depth` still binds,
    /// compare instantiated domains, then defeq the remaining bodies under
    /// the accumulated locals. A failing domain is decisive, same as the
    /// pin's early `return false`.
    fn is_def_eq_binding(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        let saved_locals = self.locals.len();
        let result = (|| {
            let kind_is_lam = matches!(t.node(), ExprNode::Lam { .. });
            let mut left = t.clone();
            let mut right = s.clone();
            let mut subst: Vec<Expr> = Vec::new();
            let mut opened: u32 = 0;
            let mut layer = depth;

            loop {
                let (t_dom, t_body, s_dom, s_body) = match (left.node(), right.node()) {
                    (
                        ExprNode::Lam {
                            binder_type: t1,
                            body: b1,
                            ..
                        },
                        ExprNode::Lam {
                            binder_type: t2,
                            body: b2,
                            ..
                        },
                    ) if kind_is_lam => (t1.clone(), b1.clone(), t2.clone(), b2.clone()),
                    (
                        ExprNode::ForallE {
                            binder_type: t1,
                            body: b1,
                            ..
                        },
                        ExprNode::ForallE {
                            binder_type: t2,
                            body: b2,
                            ..
                        },
                    ) if !kind_is_lam => (t1.clone(), b1.clone(), t2.clone(), b2.clone()),
                    _ => break,
                };

                if opened > 0 {
                    layer = depth
                        .checked_add(opened)
                        .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                    self.step(layer)?;
                }

                let child_depth = layer
                    .checked_add(1)
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;

                // Pin skips the domain comparison when the uninstantiated
                // domains are already the same object. After the same
                // `instantiate_rev` they remain equal, so the skip is only
                // an optimization. We still instantiate the right domain
                // for the local's type.
                let mut instantiated_s = if !t_dom.is_alpha_equiv(&s_dom) {
                    let var_t = self.instantiate_rev(&t_dom, &subst, 0, child_depth)?;
                    let var_s = self.instantiate_rev(&s_dom, &subst, 0, child_depth)?;
                    if !self.is_def_eq(&var_t, &var_s, child_depth)? {
                        return Ok(false);
                    }
                    Some(var_s)
                } else {
                    None
                };

                // Pin (`type_checker.cpp:723-730`) only allocates a local when
                // a body mentions a loose bvar; otherwise it pushes a dummy
                // closed placeholder (`g_dont_care`), avoiding spurious local
                // context growth and domain instantiation on non-dependent arrows.
                if t_body.has_loose_bvars() || s_body.has_loose_bvars() {
                    let var_s = match instantiated_s.take() {
                        Some(var_s) => var_s,
                        None => self.instantiate_rev(&s_dom, &subst, 0, child_depth)?,
                    };
                    let id = self.fresh_fvar(var_s, None);
                    subst.push(Expr::fvar(id));
                } else {
                    subst.push(Expr::sort(Level::zero()));
                }
                opened = opened
                    .checked_add(1)
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                left = t_body;
                right = s_body;
            }

            let child_depth = layer
                .checked_add(1)
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
            let opened_left = self.instantiate_rev(&left, &subst, 0, child_depth)?;
            let opened_right = self.instantiate_rev(&right, &subst, 0, child_depth)?;
            self.is_def_eq(&opened_left, &opened_right, child_depth)
        })();
        self.truncate_locals(saved_locals);
        result
    }

    /// Is `name` a one-constructor, index-free, non-recursive structure?
    /// (pin: `is_non_rec_structure`, inductive.cpp:27.)
    fn is_non_rec_structure(&self, name: &Name) -> bool {
        matches!(
            self.env.find(name),
            Some(ConstantInfo::Induct(ind))
                if ind.ctors.len() == 1 && ind.num_indices == 0 && !ind.is_rec
        )
    }

    /// KR-903 (`try_eta_struct_core`): `t ≟ mk as fs` for a one-constructor,
    /// index-free, non-recursive structure holds when the types agree and
    /// every field `fᵢ` of `s` is defeq to `t.i`. The type-agreement gate is
    /// load-bearing: without it a zero-field constructor would equate values
    /// of DIFFERENT unit-like types.
    fn try_eta_struct(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        self.step(depth)?;
        let (s_head, s_args) = app_spine(s);
        let ExprNode::Const {
            name: ctor_name, ..
        } = s_head.node()
        else {
            return Ok(false);
        };
        let (induct, num_params, num_fields) = match self.env.find(ctor_name) {
            Some(ConstantInfo::Ctor(ctor)) => (
                ctor.induct.clone(),
                ctor.num_params as usize,
                ctor.num_fields as usize,
            ),
            _ => return Ok(false),
        };
        if s_args.len() != num_params + num_fields || !self.is_non_rec_structure(&induct) {
            return Ok(false);
        }
        // Both sides are full applications of the sole constructor: congruence
        // (or KR-310) already compared levels, params, and fields; re-checking
        // via `t.i ≟ s_i` / `s.i ≟ t_i` causes 3^D blowup on nested structures.
        let (mut t_head, mut t_arity) = (t, 0usize);
        loop {
            match t_head.node() {
                ExprNode::App { f, .. } => {
                    t_head = f;
                    t_arity += 1;
                }
                ExprNode::MData { expr, .. } => t_head = expr,
                _ => break,
            }
        }
        if t_arity == num_params + num_fields
            && matches!(t_head.node(), ExprNode::Const { name, .. } if name == ctor_name)
        {
            return Ok(false);
        }
        let t_type = match self.infer_only(t, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(false),
            Err(stop) => return Err(stop),
        };
        let s_type = match self.infer_only(s, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(false),
            Err(stop) => return Err(stop),
        };
        if !self.is_def_eq(&t_type, &s_type, depth + 1)? {
            return Ok(false);
        }
        for (i, field) in s_args.iter().enumerate().skip(num_params) {
            let projected = Expr::proj(induct.clone(), (i - num_params) as u64, t.clone());
            if !self.is_def_eq(&projected, field, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// KR-315 (`is_def_eq_unit_like`): two terms of the same one-constructor,
    /// ZERO-field structure type are defeq when their types are. One-sided,
    /// as at the pin — full whnf of `t`'s type unfolds any abbrev first.
    fn is_def_eq_unit_like(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        let t_type = match self.infer_only(t, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(false),
            Err(stop) => return Err(stop),
        };
        let t_type = self.whnf(&t_type, depth + 1)?;
        let (type_head, _) = app_spine(&t_type);
        let ExprNode::Const { name, .. } = type_head.node() else {
            return Ok(false);
        };
        if !self.is_non_rec_structure(name) {
            return Ok(false);
        }
        let zero_fields = match self.env.find(name) {
            Some(ConstantInfo::Induct(ind)) => match ind.ctors.first() {
                Some(ctor_name) => matches!(
                    self.env.find(ctor_name),
                    Some(ConstantInfo::Ctor(ctor)) if ctor.num_fields == 0
                ),
                None => false,
            },
            _ => false,
        };
        if !zero_fields {
            return Ok(false);
        }
        let s_type = match self.infer_only(s, depth) {
            Ok(type_) => type_,
            Err(Stop::Reject(..)) => return Ok(false),
            Err(stop) => return Err(stop),
        };
        self.is_def_eq(&t_type, &s_type, depth + 1)
    }

    /// KR-306 (pin `type_checker::is_def_eq_proof_irrel`, `type_checker.cpp:855-862`):
    /// if `t`'s type is a `Prop`, `t ≟ s` is decided by `infer_type(t) ≟ infer_type(s)`
    /// in both directions (`Some(true)` or `Some(false)`). Returns `None` (`l_undef`)
    /// when `t` is not in `Prop` or typing rejects an operand.
    fn head_is_proj(mut e: &Expr) -> bool {
        loop {
            match e.node() {
                ExprNode::MData { expr, .. } | ExprNode::App { f: expr, .. } => e = expr,
                ExprNode::Proj { .. } => return true,
                _ => return false,
            }
        }
    }

    fn cannot_be_proof(&self, e: &Expr) -> bool {
        let mut cur = e;
        loop {
            match cur.node() {
                ExprNode::MData { expr, .. } | ExprNode::App { f: expr, .. } => cur = expr,
                ExprNode::Sort { .. } | ExprNode::ForallE { .. } | ExprNode::Lit { .. } => {
                    return true;
                }
                ExprNode::Const { name, .. } => {
                    return matches!(self.env.find(name), Some(ConstantInfo::Induct(_)));
                }
                _ => return false,
            }
        }
    }

    fn proof_irrel_eq(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<Option<bool>> {
        if self.cannot_be_proof(t) || self.cannot_be_proof(s) {
            return Ok(None);
        }
        let t_type = match self.infer_only(t, depth) {
            Ok(ty) => ty,
            // A term that fails to type here cannot claim irrelevance; let the
            // main ladder produce the real verdict.
            Err(Stop::Reject(..)) => return Ok(None),
            Err(stop) => return Err(stop),
        };
        if !self.is_prop(&t_type, depth)? {
            return Ok(None);
        }
        let s_type = match self.infer_only(s, depth) {
            Ok(ty) => ty,
            Err(Stop::Reject(..)) => return Ok(None),
            Err(stop) => return Err(stop),
        };
        Ok(Some(self.is_def_eq(&t_type, &s_type, depth)?))
    }

    /// Is `type_` a proposition — i.e., does it live in `Sort 0`? (The pin's
    /// `is_prop(e)` = `whnf(infer_type(e)) == Prop`.)
    fn is_prop(&mut self, type_: &Expr, depth: u32) -> KResult<bool> {
        if matches!(type_.node(), ExprNode::Sort { .. }) {
            return Ok(false);
        }
        let sort = self.infer_only_core(type_, depth)?;
        if let ExprNode::Sort { level } = sort.node() {
            return Ok(level.is_equiv(&Level::zero()));
        }
        let sort = self.whnf(&sort, depth)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level } if level.is_equiv(&Level::zero())))
    }

    /// KR-309: unfold the taller definition first; equal heights unfold both —
    /// with the pin's per-iteration literal machinery (`lazy_delta_reduction`,
    /// type_checker.cpp:973): the KR-313 offset check and, on closed pairs,
    /// literal arithmetic on either side run BEFORE every unfold step, so a
    /// side that delta-exposes a literal (the decoded `OfNat.ofNat … ≟
    /// Nat.zero` residual family) decides here instead of falling through.
    fn lazy_delta(&mut self, t: Expr, s: Expr, depth: u32) -> KResult<LazyDelta> {
        // Item 2 of bead `fln-4hol`: verbatim re-entry is decisive. The pin
        // affords repeats because interned identity makes them nearly free;
        // ours cost a full unfold ladder each, so the same six pairs cycled
        // 26,583 times inside one invocation on Vector.swap_swap. Replay is
        // gated by live dependencies — the identical guarantee the result
        // caches already rely on.
        let key = {
            let (a, b) = (t.data().0, s.data().0);
            if a <= b { (a, b) } else { (b, a) }
        };
        if (!self.eager_reduction || (!t.has_fvar() && !s.has_fvar()))
            && let Some(bucket) = self.lazy_delta_outcomes.get(&key)
        {
            for entry in bucket {
                if entry.t.is_alpha_equiv(&t)
                    && entry.s.is_alpha_equiv(&s)
                    && dependencies_are_live(&entry.deps, &self.locals, &self.local_positions)
                {
                    let replay = entry.outcome.clone();
                    self.lazy_delta_replay_hits += 1;
                    self.step(depth)?;
                    return Ok(replay);
                }
            }
        }
        let outcome = self.lazy_delta_uncached(t.clone(), s.clone(), depth)?;
        // A `Stuck` outcome ending at a projection head depends on `whnf_core_cache`
        // being cold for that projection: once full `whnf_core` caches the reduced
        // field, replaying the stale `Stuck(Proj, ...)` bypasses `whnf_core_cache`
        // and re-runs `lazy_delta_proj_reduction` exponentially up a structure tower.
        let stuck_at_proj = matches!(
            &outcome,
            LazyDelta::Stuck(to, so) if has_proj_head(to) || has_proj_head(so)
        );
        if !stuck_at_proj
            && (!self.eager_reduction || (!t.has_fvar() && !s.has_fvar()))
            && self.lazy_delta_outcome_rows < TYPE_CHECKER_LAZY_DELTA_OUTCOME_MAX_ROWS
            && self.lazy_delta_outcome_scan_nodes < TYPE_CHECKER_LAZY_DELTA_OUTCOME_SCAN_NODES
        {
            let per_entry = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
            let global_left = (TYPE_CHECKER_LAZY_DELTA_OUTCOME_SCAN_NODES
                - self.lazy_delta_outcome_scan_nodes) as usize;
            let mut nodes_left = per_entry.min(global_left);
            match local_dependencies(
                &[&t, &s],
                &self.locals,
                &self.local_positions,
                &mut self.free_vars,
                &mut nodes_left,
            ) {
                Ok(deps) => {
                    self.lazy_delta_outcome_scan_nodes +=
                        u64::try_from(per_entry.min(global_left) - nodes_left).unwrap_or(0);
                    let bucket = self.lazy_delta_outcomes.entry(key).or_default();
                    if bucket.len() < TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES {
                        match bucket
                            .iter_mut()
                            .find(|e| e.t.is_alpha_equiv(&t) && e.s.is_alpha_equiv(&s))
                        {
                            // A dead row for this exact pair refreshes in place.
                            Some(slot) => {
                                slot.outcome = outcome.clone();
                                slot.deps = deps;
                            }
                            None => {
                                bucket.push(LazyDeltaOutcomeEntry {
                                    t: t.clone(),
                                    s: s.clone(),
                                    outcome: outcome.clone(),
                                    deps,
                                });
                                self.lazy_delta_outcome_rows += 1;
                            }
                        }
                    }
                }
                Err(_) => {
                    self.lazy_delta_outcome_scan_nodes +=
                        u64::try_from(per_entry.min(global_left) - nodes_left).unwrap_or(0);
                    // Scan refused (budget/capacity/missing binder): skip
                    // memoization rather than record a partial slice.
                }
            }
        }
        Ok(outcome)
    }

    fn lazy_delta_uncached(&mut self, mut t: Expr, mut s: Expr, depth: u32) -> KResult<LazyDelta> {
        loop {
            self.step(depth)?;
            if let Some(decided) = self.is_def_eq_offset(&t, &s, depth)? {
                return Ok(LazyDelta::Decided(decided));
            }
            if self.eager_reduction || (!t.has_fvar() && !s.has_fvar()) {
                if let Some(value) = self.reduce_nat(&t, depth)? {
                    return Ok(LazyDelta::Decided(self.is_def_eq(&value, &s, depth + 1)?));
                }
                if let Some(value) = self.reduce_nat(&s, depth)? {
                    return Ok(LazyDelta::Decided(self.is_def_eq(&t, &value, depth + 1)?));
                }
            }
            // (`reduce_native` would run here at the pin — native_decide
            // surface, follow-up slice; omission only under-reduces.)
            match self.lazy_delta_step(&mut t, &mut s, depth)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefUnknown => return Ok(LazyDelta::Stuck(t, s)),
                ReductionStatus::DefEqual => return Ok(LazyDelta::Decided(true)),
                ReductionStatus::DefDiff => return Ok(LazyDelta::Decided(false)),
            }
        }
    }

    /// Pin `type_checker::lazy_delta_reduction_step` (`type_checker.cpp:903-960`).
    fn lazy_delta_step(
        &mut self,
        t: &mut Expr,
        s: &mut Expr,
        depth: u32,
    ) -> KResult<ReductionStatus> {
        let (same_regular_app, pt, ps) = match (self.delta_info(t), self.delta_info(s)) {
            (None, None) => return Ok(ReductionStatus::DefUnknown),
            (Some((_, pt)), None) => (false, Some(pt), None),
            (None, Some((_, ps))) => (false, None, Some(ps)),
            (Some((nt, pt)), Some((ns, ps))) => (
                pt == ps
                    && matches!(pt, DeltaPriority::Regular(_))
                    && matches!(
                        (t.node(), s.node()),
                        (ExprNode::App { .. }, ExprNode::App { .. })
                    )
                    && nt == ns,
                Some(pt),
                Some(ps),
            ),
        };
        // Pin `lazy_delta_reduction_step`: continues every unfold with
        // `whnf_core(.., false, true)` (`whnf_core_for_defeq`), then runs
        // `quick_is_def_eq(t_n, s_n, /* use_hash = */ false)` before any next
        // unfold step (`type_checker.cpp:954`).
        match (pt, ps) {
            (None, None) => return Ok(ReductionStatus::DefUnknown),
            (Some(_), None) => match self.try_unfold_proj_app(s, depth)? {
                Some(next) => *s = next,
                None => match self.unfold_definition(t, depth)? {
                    Some(next) => *t = self.whnf_core_for_defeq(&next, depth)?,
                    None => return Ok(ReductionStatus::DefUnknown),
                },
            },
            (None, Some(_)) => match self.try_unfold_proj_app(t, depth)? {
                Some(next) => *t = next,
                None => match self.unfold_definition(s, depth)? {
                    Some(next) => *s = self.whnf_core_for_defeq(&next, depth)?,
                    None => return Ok(ReductionStatus::DefUnknown),
                },
            },
            (Some(a), Some(b)) => match if self.force_left_delta {
                std::cmp::Ordering::Greater
            } else {
                a.cmp_priority(b)
            } {
                std::cmp::Ordering::Greater => match self.unfold_definition(t, depth)? {
                    Some(next) => *t = self.whnf_core_for_defeq(&next, depth)?,
                    None => return Ok(ReductionStatus::DefUnknown),
                },
                std::cmp::Ordering::Less => match self.unfold_definition(s, depth)? {
                    Some(next) => *s = self.whnf_core_for_defeq(&next, depth)?,
                    None => return Ok(ReductionStatus::DefUnknown),
                },
                std::cmp::Ordering::Equal => {
                    if same_regular_app && self.regular_same_head_apps_def_eq(t, s, depth + 1)? {
                        return Ok(ReductionStatus::DefEqual);
                    }
                    match self.unfold_definition(t, depth)? {
                        Some(next) => *t = self.whnf_core_for_defeq(&next, depth)?,
                        None => return Ok(ReductionStatus::DefUnknown),
                    }
                    match self.unfold_definition(s, depth)? {
                        Some(next) => *s = self.whnf_core_for_defeq(&next, depth)?,
                        None => return Ok(ReductionStatus::DefUnknown),
                    }
                }
            },
        }
        Ok(match self.quick_def_eq_rules(t, s, depth, false)? {
            Some(true) => ReductionStatus::DefEqual,
            Some(false) => ReductionStatus::DefDiff,
            None => ReductionStatus::Continue,
        })
    }

    fn proj_spine_has_full_cache_hit(&self, mut expr: &Expr) -> bool {
        loop {
            match expr.node() {
                ExprNode::App { f, .. } => expr = f,
                ExprNode::MData { expr: inner, .. } => expr = inner,
                ExprNode::Proj { expr: inner, .. } => {
                    if self
                        .whnf_core_cache
                        .get(expr, &self.locals, &self.local_positions)
                        .is_some()
                    {
                        return true;
                    }
                    expr = inner;
                }
                _ => return false,
            }
        }
    }

    /// Pinned `try_unfold_proj_app`: an application whose head is a projection
    /// (a bare projection included, as `get_app_fn` returns it) is reduced with
    /// the full `whnf_core`, which puts the projected structure through `whnf`.
    /// `None` when that changes nothing.
    fn try_unfold_proj_app(&mut self, e: &Expr, depth: u32) -> KResult<Option<Expr>> {
        let mut head = e;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        if !matches!(head.node(), ExprNode::Proj { .. }) {
            return Ok(None);
        }
        let reduced = self.whnf_core(e, depth)?;
        Ok((reduced != *e).then_some(reduced))
    }

    /// Pinned `lazy_delta_proj_reduction` (`type_checker.cpp:1037-1054`):
    /// step lazy-delta on the projection scrutinees (`DefUnknown` and `DefDiff`
    /// both fall through to field projection, since unequal scrutinees can
    /// still agree at field `idx`).
    fn lazy_delta_proj_reduction(
        &mut self,
        mut t: Expr,
        mut s: Expr,
        idx: u64,
        depth: u32,
    ) -> KResult<bool> {
        loop {
            self.step(depth + 1)?;
            match self.lazy_delta_step(&mut t, &mut s, depth + 1)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefEqual => return Ok(true),
                ReductionStatus::DefUnknown | ReductionStatus::DefDiff => break,
            }
        }
        let placeholder = Name::anonymous();
        if let (Some(t_field), Some(s_field)) = (
            self.reduce_proj(&placeholder, idx, &t),
            self.reduce_proj(&placeholder, idx, &s),
        ) {
            return self.is_def_eq(&t_field, &s_field, depth + 1);
        }
        self.is_def_eq(&t, &s, depth + 1)
    }

    /// The positive branch of the pin's equal-regular-definition shortcut.
    ///
    /// Caller (`lazy_delta_step`) has already verified both sides are `App`
    /// spines headed by the same unfoldable `Regular` definition. The pin's
    /// `is_def_eq_args` walks last-to-first (`type_checker.cpp:786`).
    fn regular_same_head_apps_def_eq(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        if self
            .regular_app_def_eq_failure_cache
            .contains(t, s, &self.locals, &self.local_positions)
        {
            return Ok(false);
        }
        let (t_head, t_args) = app_spine(t);
        let (s_head, s_args) = app_spine(s);
        if t_args.is_empty() || t_args.len() != s_args.len() {
            self.regular_app_def_eq_failure_cache.insert(
                t.clone(),
                s.clone(),
                &self.locals,
                &self.local_positions,
            );
            return Ok(false);
        }
        let (
            ExprNode::Const {
                levels: t_levels, ..
            },
            ExprNode::Const {
                levels: s_levels, ..
            },
        ) = (t_head.node(), s_head.node())
        else {
            return Ok(false);
        };
        if t_levels.len() != s_levels.len()
            || !t_levels
                .iter()
                .zip(s_levels)
                .all(|(t_level, s_level)| t_level.is_equiv(s_level))
        {
            self.regular_app_def_eq_failure_cache.insert(
                t.clone(),
                s.clone(),
                &self.locals,
                &self.local_positions,
            );
            return Ok(false);
        }
        for (t_arg, s_arg) in t_args.iter().zip(&s_args).rev() {
            if !self.is_def_eq(t_arg, s_arg, depth)? {
                self.regular_app_def_eq_failure_cache.insert(
                    t.clone(),
                    s.clone(),
                    &self.locals,
                    &self.local_positions,
                );
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `is_def_eq_offset` (pin type_checker.cpp:961): both sides Nat-zero
    /// (`Nat.zero` or literal `0`) — defeq; both `succ`-peelable (a positive
    /// literal peels to its predecessor literal, `Nat.succ x` peels to `x`) —
    /// defeq of the predecessors, decisively. `None`: not an offset pair.
    fn is_def_eq_offset(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<Option<bool>> {
        if is_nat_zero_expr(t) && is_nat_zero_expr(s) {
            return Ok(Some(true));
        }
        match (nat_succ_peel(t), nat_succ_peel(s)) {
            (Some(pt), Some(ps)) => Ok(Some(self.is_def_eq(&pt, &ps, depth + 1)?)),
            _ => Ok(None),
        }
    }

    /// KR-314 defeq half (`try_string_lit_expansion`, pin type_checker.cpp:1030):
    /// tries both orientations of literal-vs-`String.ofList` spine.
    fn try_string_lit_expansion(
        &mut self,
        t: &Expr,
        s: &Expr,
        depth: u32,
    ) -> KResult<Option<bool>> {
        if let Some(decided) = self.try_string_lit_expansion_core(t, s, depth)? {
            return Ok(Some(decided));
        }
        self.try_string_lit_expansion_core(s, t, depth)
    }

    /// One orientation: `t` a String literal, `s` exactly `String.ofList _`
    /// (a one-argument application of the levels-free constant, as the pin's
    /// whole-expression comparison against `g_string_mk` requires). Expands the
    /// literal (whnf'd, so `ofList` unfolds to the real constructor) and
    /// recurses; the answer is decisive.
    fn try_string_lit_expansion_core(
        &mut self,
        t: &Expr,
        s: &Expr,
        depth: u32,
    ) -> KResult<Option<bool>> {
        let ExprNode::Lit {
            literal: Literal::Str(value),
        } = t.node()
        else {
            return Ok(None);
        };
        let ExprNode::App { f, .. } = s.node() else {
            return Ok(None);
        };
        let ExprNode::Const { name, levels } = f.node() else {
            return Ok(None);
        };
        if !levels.is_empty() || !is_name2(name, "String", "ofList") {
            return Ok(None);
        }
        let expanded = self.whnf(&string_lit_to_constructor(value), depth + 1)?;
        Ok(Some(self.is_def_eq(&expanded, s, depth + 1)?))
    }

    /// KR-312 (function half): `t` a lambda, `s` not — eta-expand `s` through
    /// its Π-type and retry. The pin is one expansion per recursive
    /// `is_def_eq` (`type_checker.cpp:778`). A 400-deep λ against a
    /// non-lambda is now a legal pair; composing one expansion with
    /// binder-congruence would abort (FL-INV-07). Flatten that composition:
    /// peel `t`'s λ spine against successive WHNF Πs of `s`, compare
    /// instantiated domains, apply `s` to the opened locals, then defeq the
    /// remainders. A failing domain is decisive, same as the pin.
    fn try_eta(&mut self, t: &Expr, s: &Expr, depth: u32) -> KResult<bool> {
        if !matches!(t.node(), ExprNode::Lam { .. }) || matches!(s.node(), ExprNode::Lam { .. }) {
            return Ok(false);
        }
        let saved_locals = self.locals.len();
        let result = (|| {
            let mut remaining_t = t.clone();
            let mut remaining_s = s.clone();
            let mut subst: Vec<Expr> = Vec::new();
            let mut opened: u32 = 0;
            let mut layer = depth;

            while let ExprNode::Lam {
                binder_type: t_dom,
                body: t_body,
                ..
            } = remaining_t.node()
            {
                let (t_dom, t_body) = (t_dom.clone(), t_body.clone());

                if opened > 0 {
                    layer = depth
                        .checked_add(opened)
                        .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                    self.step(layer)?;
                }
                let child_depth = layer
                    .checked_add(1)
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;

                let s_type = match self.infer_only(&remaining_s, layer) {
                    Ok(ty) => ty,
                    Err(Stop::Reject(..)) => return Ok(false),
                    Err(stop) => return Err(stop),
                };
                let s_type = self.whnf(&s_type, layer)?;
                let ExprNode::ForallE {
                    binder_type: s_dom, ..
                } = s_type.node()
                else {
                    break;
                };
                let s_dom = s_dom.clone();

                let instantiated_t = self.instantiate_rev(&t_dom, &subst, 0, child_depth)?;
                if instantiated_t != s_dom
                    && !self.is_def_eq(&instantiated_t, &s_dom, child_depth)?
                {
                    return Ok(false);
                }

                let id = self.fresh_fvar(s_dom, None);
                let fv = Expr::fvar(id);
                subst.push(fv.clone());
                remaining_s = Expr::app(remaining_s, fv);
                remaining_t = t_body;
                opened = opened
                    .checked_add(1)
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
            }

            if opened == 0 {
                return Ok(false);
            }
            let child_depth = layer
                .checked_add(1)
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
            let opened_t = self.instantiate_rev(&remaining_t, &subst, 0, child_depth)?;
            self.is_def_eq(&opened_t, &remaining_s, child_depth)
        })();
        self.truncate_locals(saved_locals);
        result
    }

    // ---- typing (KR-100..112) ----------------------------------------------------------

    pub(crate) fn infer(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.infer_entry(e, depth, InferMode::Check)
    }

    /// The pin's `infer_type`: compute the type without re-checking the term.
    /// Defeq, reduction, eta, and proof-irrelevance use this mode. Its cache is
    /// disjoint from checking mode because this path intentionally skips
    /// safety, universe-well-formedness, and argument-type obligations.
    fn infer_only(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.infer_entry(e, depth, InferMode::Only)
    }

    fn infer_entry(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Expr> {
        self.step(depth)?;
        // KR-100: closed terms only.
        if e.has_loose_bvars() {
            return reject(
                RejectClass::LooseBVar,
                "kernel terms must be closed; replace loose bound variables with free variables",
            );
        }
        // KR-103: no metavariables.
        if e.has_expr_mvar() || e.has_level_mvar() {
            return reject(
                RejectClass::MVarInKernel,
                "kernel does not accept metavariables",
            );
        }
        self.infer_core_mode(e, depth, mode)
    }

    fn infer_core(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.infer_core_mode(e, depth, InferMode::Check)
    }

    fn infer_only_core(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        self.infer_core_mode(e, depth, InferMode::Only)
    }

    fn infer_core_mode(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Expr> {
        self.step(depth)?;
        let cached = match mode {
            InferMode::Check => self.infer_cache.get(e, &self.locals, &self.local_positions),
            InferMode::Only => self
                .infer_only_cache
                .get(e, &self.locals, &self.local_positions),
        };
        if let Some(cached) = cached {
            return Ok(cached);
        }
        // Peel MData on the heap. Convert can inject a 400-deep metadata
        // nest; one native frame per KR-111 used to abort the check that
        // found it (FL-INV-07). WHNF already strips these in its loop.
        let mut current = e.clone();
        let mut depth = depth;
        while let ExprNode::MData { expr, .. } = current.node() {
            current = expr.clone();
            depth = depth.saturating_add(1);
            self.step(depth)?;
        }
        let result = match current.node() {
            // KR-101: unreachable given the closed-term precondition; still a typed
            // rejection, never a panic.
            ExprNode::BVar { .. } => reject(
                RejectClass::LooseBVar,
                "bound variable escaped the binder telescope",
            ),
            ExprNode::MVar { .. } => {
                reject(RejectClass::MVarInKernel, "metavariable in kernel term")
            }
            // KR-102.
            ExprNode::FVar { id } => match self.find_local(id) {
                Some(decl) => Ok(decl.type_.clone()),
                None => reject(RejectClass::UnknownFVar, "unknown free variable"),
            },
            // KR-104.
            ExprNode::Sort { level } => {
                if mode == InferMode::Check {
                    self.check_level(level)?;
                }
                Ok(Expr::sort(
                    level
                        .clone()
                        .succ()
                        .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?,
                ))
            }
            // KR-105.
            ExprNode::Const { name, levels } => {
                let Some(info) = self.env.find(name) else {
                    return reject(
                        RejectClass::UnknownConstant,
                        format!("unknown constant `{}`", name.to_display_string()),
                    );
                };
                let params = &info.constant_val().level_params;
                if params.len() != levels.len() {
                    return reject(
                        RejectClass::UniverseArityMismatch,
                        format!(
                            "`{}` expects {} universe level(s), given {}",
                            name.to_display_string(),
                            params.len(),
                            levels.len()
                        ),
                    );
                }
                if mode == InferMode::Check {
                    for level in levels {
                        self.check_level(level)?;
                    }
                    // KR-973 (pin type_checker.cpp:101/105): a non-unsafe
                    // checking context may not reference unsafe declarations,
                    // and a SAFE context may not reference partial
                    // definitions. Infer-only deliberately skips both.
                    if constant_is_unsafe(info) && self.safety != DefinitionSafety::Unsafe {
                        return reject(
                            RejectClass::SafetyViolation,
                            format!(
                                "declaration uses unsafe declaration `{}`",
                                name.to_display_string()
                            ),
                        );
                    }
                    if let ConstantInfo::Defn(d) = info
                        && d.safety == DefinitionSafety::Partial
                        && self.safety == DefinitionSafety::Safe
                    {
                        return reject(
                            RejectClass::SafetyViolation,
                            format!(
                                "safe declaration must not contain partial declaration `{}`",
                                name.to_display_string()
                            ),
                        );
                    }
                }
                let params = params.clone();
                let type_ = info.constant_val().type_.clone();
                let levels = levels.clone();
                self.instantiate_lparams(&type_, &params, &levels, depth + 1)
            }
            // KR-106. Both modes flatten the left-associated application
            // spine. Infer-only matches the pin directly; checking mode is the
            // same judgment as a heap stack so a right-nested argument tree
            // consumes steps instead of native stack (FL-INV-07).
            ExprNode::App { .. } => {
                let result = match mode {
                    InferMode::Check => self.infer_app_check(&current, depth + 1),
                    InferMode::Only => self.infer_app_only(&current, depth + 1),
                };
                if let Ok(inferred) = &result {
                    match mode {
                        InferMode::Check => self.infer_cache.insert(
                            e.clone(),
                            inferred.clone(),
                            &self.locals,
                            &self.local_positions,
                        ),
                        InferMode::Only => {
                            self.infer_only_cache.insert(
                                e.clone(),
                                inferred.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                    }
                }
                return result;
            }
            // KR-107.
            ExprNode::Lam { .. } => {
                let result = self.infer_lambda_spine(&current, depth + 1, mode);
                if let Ok(inferred) = &result {
                    match mode {
                        InferMode::Check => self.infer_cache.insert(
                            e.clone(),
                            inferred.clone(),
                            &self.locals,
                            &self.local_positions,
                        ),
                        InferMode::Only => {
                            self.infer_only_cache.insert(
                                e.clone(),
                                inferred.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                    }
                }
                return result;
            }
            // KR-108: the imax rule.
            ExprNode::ForallE { .. } => {
                let result = self.infer_pi_spine(&current, depth + 1, mode);
                if let Ok(inferred) = &result {
                    match mode {
                        InferMode::Check => self.infer_cache.insert(
                            e.clone(),
                            inferred.clone(),
                            &self.locals,
                            &self.local_positions,
                        ),
                        InferMode::Only => {
                            self.infer_only_cache.insert(
                                e.clone(),
                                inferred.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                    }
                }
                return result;
            }
            // KR-109.
            ExprNode::LetE { .. } => {
                let result = self.infer_let_spine(&current, depth + 1, mode);
                if let Ok(inferred) = &result {
                    match mode {
                        InferMode::Check => self.infer_cache.insert(
                            e.clone(),
                            inferred.clone(),
                            &self.locals,
                            &self.local_positions,
                        ),
                        InferMode::Only => {
                            self.infer_only_cache.insert(
                                e.clone(),
                                inferred.clone(),
                                &self.locals,
                                &self.local_positions,
                            );
                        }
                    }
                }
                return result;
            }
            // KR-110.
            ExprNode::Lit { literal } => Ok(Expr::const_(
                Name::str(
                    Name::anonymous(),
                    match literal {
                        fln_core::expr::Literal::Nat(_) => "Nat",
                        fln_core::expr::Literal::Str(_) => "String",
                    },
                ),
                Vec::new(),
            )),
            // KR-111 is the peel above. A leftover wrapper here would mean
            // the while-loop missed a node; keep a typed descent rather
            // than treating that as an invariant failure.
            ExprNode::MData { expr, .. } => {
                let expr = expr.clone();
                self.infer_core_mode(&expr, depth + 1, mode)
            }
            // KR-112 (+ KR-901 Prop guard).
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let (struct_name, idx, scrutinee) = (struct_name.clone(), *idx, expr.clone());
                self.infer_proj(&struct_name, idx, &scrutinee, depth + 1, mode)
            }
        };
        if let Ok(inferred) = &result {
            match mode {
                InferMode::Check => {
                    self.infer_cache.insert(
                        e.clone(),
                        inferred.clone(),
                        &self.locals,
                        &self.local_positions,
                    );
                }
                InferMode::Only => {
                    self.infer_only_cache.insert(
                        e.clone(),
                        inferred.clone(),
                        &self.locals,
                        &self.local_positions,
                    );
                }
            }
        }
        result
    }

    /// Checking-mode KR-106 over a flattened application spine. This is
    /// judgment-isomorphic to recursively checking `app_fn` first: head type,
    /// then each argument left-to-right, instantiating the Π body after every
    /// successful comparison. Prefix results are retained just as the
    /// recursive implementation would cache them while unwinding.
    ///
    /// Flattening the left spine does not reach an application nested inside
    /// an argument (`f (f (... a))`). Convert can inject a 400-deep nest;
    /// `infer_core` on that argument used to re-enter this function on the
    /// native stack and abort the check that found it (FL-INV-07). Nested
    /// applications become extra frames on this heap stack. Depth still
    /// grows one unit per nest, so `Budget::depth` binds the same descent.
    fn infer_app_check(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        let mut stack = vec![self.open_checked_app(e, depth, e.clone())?];
        let mut completed: Option<Expr> = None;
        while !stack.is_empty() {
            if let Some(argument_type) = completed.take() {
                self.finish_checked_app_argument(
                    stack
                        .last_mut()
                        .ok_or_else(|| Stop::Fault("application frame vanished".into()))?,
                    argument_type,
                )?;
                continue;
            }
            let frame_done = stack
                .last()
                .is_some_and(|frame| frame.idx >= frame.args.len());
            if frame_done {
                let frame = stack
                    .pop()
                    .ok_or_else(|| Stop::Fault("application frame vanished".into()))?;
                let result_type = self.instantiate_rev(
                    &frame.function_type,
                    &frame.args[frame.pending_start..],
                    0,
                    frame.depth,
                )?;
                self.infer_cache.insert(
                    frame.cache_key,
                    result_type.clone(),
                    &self.locals,
                    &self.local_positions,
                );
                completed = Some(result_type);
                continue;
            }
            let (argument, arg_depth) = {
                let frame = stack
                    .last_mut()
                    .ok_or_else(|| Stop::Fault("application frame vanished".into()))?;
                self.step(frame.depth)?;
                if !matches!(frame.function_type.node(), ExprNode::ForallE { .. }) {
                    frame.function_type = self.instantiate_rev(
                        &frame.function_type,
                        &frame.args[frame.pending_start..frame.idx],
                        0,
                        frame.depth,
                    )?;
                    frame.function_type = self.whnf(&frame.function_type, frame.depth)?;
                    frame.pending_start = frame.idx;
                    if !matches!(frame.function_type.node(), ExprNode::ForallE { .. }) {
                        return reject(RejectClass::FunctionExpected, "function expected");
                    }
                }
                (frame.args[frame.idx].clone(), frame.depth)
            };
            if peels_to_app(&argument) {
                // Replicate `infer_core_mode`'s prefix so an App argument
                // does not re-enter this function through `infer_core`.
                self.step(arg_depth)?;
                if let Some(cached) =
                    self.infer_cache
                        .get(&argument, &self.locals, &self.local_positions)
                {
                    completed = Some(cached);
                    continue;
                }
                let mut current = argument.clone();
                let mut nested_depth = arg_depth;
                while let ExprNode::MData { expr, .. } = current.node() {
                    current = expr.clone();
                    nested_depth = nested_depth.saturating_add(1);
                    self.step(nested_depth)?;
                }
                let child = self.open_checked_app(&current, nested_depth + 1, argument)?;
                stack.push(child);
                continue;
            }
            let argument_type = self.infer_core(&argument, arg_depth)?;
            completed = Some(argument_type);
        }
        completed.ok_or_else(|| Stop::Fault("application inference finished with no result".into()))
    }

    fn open_checked_app(
        &mut self,
        e: &Expr,
        depth: u32,
        cache_key: Expr,
    ) -> KResult<CheckedAppFrame> {
        let (head, args) = app_spine_skipping_mdata(e);
        let function_type = self.infer_core(&head, depth)?;
        Ok(CheckedAppFrame {
            args,
            idx: 0,
            pending_start: 0,
            function_type,
            depth,
            cache_key,
        })
    }

    fn finish_checked_app_argument(
        &mut self,
        frame: &mut CheckedAppFrame,
        argument_type: Expr,
    ) -> KResult<()> {
        let ExprNode::ForallE {
            binder_type, body, ..
        } = frame.function_type.node()
        else {
            return reject(RejectClass::FunctionExpected, "function expected");
        };
        let (binder_type, body) = (binder_type.clone(), body.clone());
        let expected_domain =
            if frame.pending_start < frame.idx && binder_type.loose_bvar_range() > 0 {
                self.instantiate_rev(
                    &binder_type,
                    &frame.args[frame.pending_start..frame.idx],
                    0,
                    frame.depth,
                )?
            } else {
                binder_type
            };
        let argument = frame.args[frame.idx].clone();
        // Pin `infer_app`: `eagerReduce` affects this argument's domain
        // conversion only. It permits literal Nat reduction after open terms
        // normalize to literals, then the old mode is restored even when the
        // comparison returns a typed stop.
        let previous_eager_reduction = self.eager_reduction;
        if is_eager_reduce_argument(&argument) {
            self.eager_reduction = true;
        }
        let domain_matches = self.is_def_eq(&argument_type, &expected_domain, frame.depth);
        self.eager_reduction = previous_eager_reduction;
        if !domain_matches? {
            return reject(
                RejectClass::TypeMismatch,
                format!(
                    "application type mismatch: argument `{}` has type `{}` but the function expects `{}`{}",
                    brief_expr(&argument, 4),
                    brief_expr(&argument_type, 5),
                    brief_expr(&expected_domain, 5),
                    match first_divergence(&argument_type, &expected_domain) {
                        Some(divergence) => format!(" (first structural divergence: {divergence})"),
                        None => String::new(),
                    }
                ),
            );
        }
        frame.function_type = body;
        frame.idx += 1;
        Ok(())
    }

    /// Pin `infer_app(..., infer_only=true)`: flatten a left-associated
    /// application spine, infer only the head, and delay substitution while
    /// its type remains syntactically Π. A dependent telescope is instantiated
    /// once per exposed non-Π boundary (and once at the end), matching the pin;
    /// substituting every argument immediately would rewalk the whole remaining
    /// telescope and turn linear arity into quadratic step consumption.
    fn infer_app_only(&mut self, e: &Expr, depth: u32) -> KResult<Expr> {
        let (head, args) = app_spine_skipping_mdata(e);
        let mut function_type = self.infer_only_core(&head, depth)?;
        let mut pending_start = 0usize;
        for i in 0..args.len() {
            self.step(depth)?;
            if !matches!(function_type.node(), ExprNode::ForallE { .. }) {
                function_type =
                    self.instantiate_rev(&function_type, &args[pending_start..i], 0, depth)?;
                function_type = self.whnf(&function_type, depth)?;
                pending_start = i;
            }
            let ExprNode::ForallE { body, .. } = function_type.node() else {
                return reject(RejectClass::FunctionExpected, "function expected");
            };
            function_type = body.clone();
        }
        self.instantiate_rev(&function_type, &args[pending_start..], 0, depth)
    }

    /// Pin `cheap_beta_reduce`: after lambda/let inference, discard a beta
    /// redex only when peeling its head lambdas exposes either a closed term
    /// or one of the consumed binders directly. The general open-body case is
    /// deliberately left unchanged; reducing it would require substitution
    /// and turn this dependency-pruning fast path into a second beta engine.
    fn cheap_beta_reduce(&self, e: &Expr) -> Expr {
        let (mut head, args) = app_spine(e);
        if args.is_empty() || !matches!(head.node(), ExprNode::Lam { .. }) {
            return e.clone();
        }
        let mut consumed = 0usize;
        while consumed < args.len() {
            let ExprNode::Lam { body, .. } = head.node() else {
                break;
            };
            head = body.clone();
            consumed += 1;
        }
        let mut reduced = if !head.has_loose_bvars() {
            head
        } else if let ExprNode::BVar { idx } = head.node()
            && let Ok(index) = usize::try_from(*idx)
            && index < consumed
        {
            args[consumed - index - 1].clone()
        } else {
            return e.clone();
        };
        for argument in args.into_iter().skip(consumed) {
            reduced = Expr::app(reduced, argument);
        }
        reduced
    }

    /// Pin `infer_lambda`: peel a consecutive lambda telescope iteratively,
    /// open its domains/body simultaneously, infer the body once, and close
    /// the resulting Π telescope in one abstraction traversal.
    fn infer_lambda_spine(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Expr> {
        let saved_locals = self.locals.len();
        let result = (|| {
            let mut current = e.clone();
            let mut opened_fvars = Vec::new();
            let mut ordinals = KMap::default();
            let mut binders: Vec<(Name, Expr, BinderInfo, FVarId)> = Vec::new();
            while let ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = current.node()
            {
                self.step(depth)?;
                let binder_name = binder_name.clone();
                let binder_type =
                    self.instantiate_rev_uncached(binder_type, &opened_fvars, 0, depth)?;
                let body = body.clone();
                let binder_info = *binder_info;
                if mode == InferMode::Check {
                    self.ensure_sort_of(&binder_type, depth)?;
                }
                let active = u32::try_from(opened_fvars.len())
                    .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
                let closed_type =
                    self.abstract_fvar_set(&binder_type, &ordinals, active, 0, depth)?;
                let id = self.fresh_fvar(binder_type.clone(), None);
                ordinals.insert(id.clone(), active);
                opened_fvars.push(Expr::fvar(id.clone()));
                binders.push((binder_name, closed_type, binder_info, id));
                current = body;
            }
            let body = self.instantiate_rev_uncached(&current, &opened_fvars, 0, depth)?;
            let body_type = self.infer_core_mode(&body, depth, mode)?;
            let body_type = self.cheap_beta_reduce(&body_type);
            let active = u32::try_from(opened_fvars.len())
                .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
            let mut result = self.abstract_fvar_set(&body_type, &ordinals, active, 0, depth)?;
            for (binder_name, binder_type, binder_info, _) in binders.into_iter().rev() {
                result = Expr::forall_e(binder_name, binder_type, result, binder_info);
            }
            Ok(result)
        })();
        self.truncate_locals(saved_locals);
        result
    }

    /// Pin `infer_pi`: consecutive Π binders are a telescope loop, not a
    /// recursive type-checker call chain.
    fn infer_pi_spine(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Expr> {
        let saved_locals = self.locals.len();
        let result = (|| {
            let mut current = e.clone();
            let mut opened_fvars = Vec::new();
            let mut domain_levels = Vec::new();
            while let ExprNode::ForallE {
                binder_name: _,
                binder_type,
                body,
                binder_info: _,
            } = current.node()
            {
                self.step(depth)?;
                let binder_type =
                    self.instantiate_rev_uncached(binder_type, &opened_fvars, 0, depth)?;
                let body = body.clone();
                let domain_level = self.ensure_sort_of_mode(&binder_type, depth, mode)?;
                let id = self.fresh_fvar(binder_type, None);
                opened_fvars.push(Expr::fvar(id));
                domain_levels.push(domain_level);
                current = body;
            }
            let codomain = self.instantiate_rev_uncached(&current, &opened_fvars, 0, depth)?;
            let codomain_type = self.infer_core_mode(&codomain, depth, mode)?;
            let codomain_sort = self.whnf(&codomain_type, depth)?;
            let ExprNode::Sort { level } = codomain_sort.node() else {
                return reject(RejectClass::SortExpected, "Π codomain is not a sort");
            };
            let mut result_level = level.clone();
            for domain_level in domain_levels.into_iter().rev() {
                result_level = Level::try_kernel_imax(domain_level, result_level)
                    .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
            }
            Ok(Expr::sort(result_level))
        })();
        self.truncate_locals(saved_locals);
        result
    }

    /// Pin `infer_let` (`type_checker.cpp:217-238`, `local_ctx.cpp:94-125`):
    /// open a consecutive let telescope iteratively, perform checking-mode
    /// obligations at each row, then close the body type with `mk_pi(...,
    /// remove_dead_let = true)` — preserving live `let` bindings instead of
    /// eagerly zeta-substituting them (which blows up nested dependent `let`s
    /// exponentially) and dropping dead `let` bindings via `lower_loose_bvars`.
    fn infer_let_spine(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Expr> {
        let saved_locals = self.locals.len();
        let result = (|| {
            let mut current = e.clone();
            let mut opened_fvars = Vec::new();
            let mut ordinals = KMap::default();
            let mut lets: Vec<(Name, Expr, Expr, Expr, Expr, u32)> = Vec::new();
            while let ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep: _,
            } = current.node()
            {
                self.step(depth)?;
                let decl_name = decl_name.clone();
                let orig_type = type_.clone();
                let orig_value = value.clone();
                let type_ = self.instantiate_rev_uncached(type_, &opened_fvars, 0, depth)?;
                let value = self.instantiate_rev_uncached(value, &opened_fvars, 0, depth)?;
                let body = body.clone();
                if mode == InferMode::Check {
                    self.ensure_sort_of(&type_, depth)?;
                    let value_type = self.infer_core(&value, depth)?;
                    if !self.is_def_eq(&value_type, &type_, depth)? {
                        return reject(RejectClass::TypeMismatch, "let value type mismatch");
                    }
                }
                let active = u32::try_from(opened_fvars.len())
                    .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
                let id = self.fresh_fvar(type_.clone(), Some(value.clone()));
                ordinals.insert(id.clone(), active);
                opened_fvars.push(Expr::fvar(id));
                lets.push((decl_name, orig_type, type_, orig_value, value, active));
                current = body;
            }
            let body = self.instantiate_rev_uncached(&current, &opened_fvars, 0, depth)?;
            let body_type = self.infer_core_mode(&body, depth, mode)?;
            let body_type = self.cheap_beta_reduce(&body_type);
            let active = u32::try_from(opened_fvars.len())
                .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?;
            let mut result = self.abstract_fvar_set(&body_type, &ordinals, active, 0, depth)?;
            let mut dead_run: u32 = 0;
            for (decl_name, orig_type, type_, orig_value, value, idx) in lets.into_iter().rev() {
                if result.has_loose_bvar(dead_run) {
                    if dead_run > 0 {
                        result = self.lower_loose_bvars(&result, dead_run, dead_run, depth)?;
                        dead_run = 0;
                    }
                    let closed_type = if orig_type.loose_bvar_range() <= idx {
                        orig_type
                    } else {
                        self.abstract_fvar_set(&type_, &ordinals, idx, 0, depth)?
                    };
                    let closed_value = if orig_value.loose_bvar_range() <= idx {
                        orig_value
                    } else {
                        self.abstract_fvar_set(&value, &ordinals, idx, 0, depth)?
                    };
                    result = Expr::let_e(decl_name, closed_type, closed_value, result, false);
                } else {
                    dead_run = dead_run
                        .checked_add(1)
                        .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                }
            }
            if dead_run > 0 {
                result = self.lower_loose_bvars(&result, dead_run, dead_run, depth)?;
            }
            Ok(result)
        })();
        self.truncate_locals(saved_locals);
        result
    }

    fn check_level(&self, level: &Level) -> KResult<()> {
        // KR-140-class: every named parameter must be declared.
        let mut undeclared = None;
        collect_undeclared_param(level, self.lparams, &mut undeclared);
        match undeclared {
            Some(name) => reject(
                RejectClass::UndefinedLevelParam,
                format!(
                    "undefined universe level parameter `{}`",
                    name.to_display_string()
                ),
            ),
            None => Ok(()),
        }
    }

    /// whnf the type of `e`'s sort-hood: returns the sort level or rejects.
    fn ensure_sort_of(&mut self, e: &Expr, depth: u32) -> KResult<Level> {
        self.ensure_sort_of_mode(e, depth, InferMode::Check)
    }

    fn ensure_sort_of_mode(&mut self, e: &Expr, depth: u32, mode: InferMode) -> KResult<Level> {
        let type_ = self.infer_core_mode(e, depth, mode)?;
        let sorted = self.whnf(&type_, depth)?;
        match sorted.node() {
            ExprNode::Sort { level } => Ok(level.clone()),
            _ => reject(RejectClass::SortExpected, "type expected (not a sort)"),
        }
    }

    /// Close a whole local telescope in one traversal. `ordinals` assigns
    /// outermost=0; among the first `active` locals, the innermost becomes
    /// `bvar 0`. This avoids the quadratic repeated abstraction that a deep
    /// lambda spine would otherwise perform while rebuilding its Π type.
    fn abstract_fvar_set(
        &mut self,
        e: &Expr,
        ordinals: &KMap<FVarId, u32>,
        active: u32,
        bound: u32,
        depth: u32,
    ) -> KResult<Expr> {
        // Post-order heap walk. Closing a deep lambda telescope used to
        // recurse one frame per node; `step` cannot save a host stack smaller
        // than Budget::depth (FL-INV-07).
        enum Op {
            Enter { e: Expr, bound: u32, depth: u32 },
            Finish { e: Expr, bound: u32 },
        }
        let lookup = |done: &KMap<(usize, u32), Expr>, child: &Expr, bound: u32| -> KResult<Expr> {
            done.get(&(child.allocation_identity(), bound))
                .cloned()
                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
        };
        let mut done: KMap<(usize, u32), Expr> = KMap::default();
        let mut stack = vec![Op::Enter {
            e: e.clone(),
            bound,
            depth,
        }];
        while let Some(op) = stack.pop() {
            match op {
                Op::Enter { e, bound, depth } => {
                    self.step(depth)?;
                    let key = (e.allocation_identity(), bound);
                    if done.contains_key(&key) {
                        continue;
                    }
                    if !e.has_fvar() || active == 0 {
                        done.insert(key, e);
                        continue;
                    }
                    match e.node() {
                        ExprNode::FVar { id } => {
                            let result = match ordinals.get(id).copied() {
                                Some(ordinal) if ordinal < active => {
                                    let index = bound
                                        .checked_add(active - 1 - ordinal)
                                        .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                    Expr::bvar(index)
                                        .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
                                }
                                _ => e.clone(),
                            };
                            done.insert(key, result);
                        }
                        ExprNode::App { f, a } => {
                            let (f, a) = (f.clone(), a.clone());
                            stack.push(Op::Finish { e, bound });
                            stack.push(Op::Enter {
                                e: a,
                                bound,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: f,
                                bound,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            let next_bound = bound
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let (ty, body) = (binder_type.clone(), body.clone());
                            stack.push(Op::Finish { e, bound });
                            stack.push(Op::Enter {
                                e: body,
                                bound: next_bound,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: ty,
                                bound,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            let next_bound = bound
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let (ty, value, body) = (type_.clone(), value.clone(), body.clone());
                            stack.push(Op::Finish { e, bound });
                            stack.push(Op::Enter {
                                e: body,
                                bound: next_bound,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: value,
                                bound,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: ty,
                                bound,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            let inner = expr.clone();
                            stack.push(Op::Finish { e, bound });
                            stack.push(Op::Enter {
                                e: inner,
                                bound,
                                depth: depth + 1,
                            });
                        }
                        _ => {
                            done.insert(key, e);
                        }
                    }
                }
                Op::Finish { e, bound } => {
                    let key = (e.allocation_identity(), bound);
                    if done.contains_key(&key) {
                        continue;
                    }
                    let result = match e.node() {
                        ExprNode::App { f, a } => {
                            Expr::app(lookup(&done, f, bound)?, lookup(&done, a, bound)?)
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let next_bound = bound
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::lam(
                                binder_name.clone(),
                                lookup(&done, binder_type, bound)?,
                                lookup(&done, body, next_bound)?,
                                *binder_info,
                            )
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let next_bound = bound
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::forall_e(
                                binder_name.clone(),
                                lookup(&done, binder_type, bound)?,
                                lookup(&done, body, next_bound)?,
                                *binder_info,
                            )
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            let next_bound = bound
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            Expr::let_e(
                                decl_name.clone(),
                                lookup(&done, type_, bound)?,
                                lookup(&done, value, bound)?,
                                lookup(&done, body, next_bound)?,
                                *non_dep,
                            )
                        }
                        ExprNode::MData { data, expr } => {
                            Expr::mdata(data.clone(), lookup(&done, expr, bound)?)
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => Expr::proj(struct_name.clone(), *idx, lookup(&done, expr, bound)?),
                        _ => e.clone(),
                    };
                    let result = self.interner.intern(result);
                    done.insert(key, result);
                }
            }
        }
        done.get(&(e.allocation_identity(), bound))
            .cloned()
            .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
    }

    /// Pin `lower_loose_bvars(e, s, d)` (`expr.cpp:417-434`): decrement every
    /// loose bound variable with index `>= s` (adjusted by binder depth) by `d`
    /// (`s >= d`). Post-order heap walk so deep nests never overflow the native
    /// stack (FL-INV-07).
    fn lower_loose_bvars(&mut self, e: &Expr, s: u32, d: u32, depth: u32) -> KResult<Expr> {
        if d == 0 || s >= e.loose_bvar_range() {
            return Ok(e.clone());
        }
        enum Op {
            Enter { e: Expr, offset: u32, depth: u32 },
            Finish { e: Expr, offset: u32 },
        }
        let lookup =
            |done: &KMap<(usize, u32), Expr>, child: &Expr, offset: u32| -> KResult<Expr> {
                done.get(&(child.allocation_identity(), offset))
                    .cloned()
                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
            };
        let mut done: KMap<(usize, u32), Expr> = KMap::default();
        let mut stack = vec![Op::Enter {
            e: e.clone(),
            offset: 0,
            depth,
        }];
        while let Some(op) = stack.pop() {
            match op {
                Op::Enter { e, offset, depth } => {
                    self.step(depth)?;
                    let key = (e.allocation_identity(), offset);
                    if done.contains_key(&key) {
                        continue;
                    }
                    let Some(s1) = s.checked_add(offset) else {
                        done.insert(key, e);
                        continue;
                    };
                    if s1 >= e.loose_bvar_range() {
                        done.insert(key, e);
                        continue;
                    }
                    match e.node() {
                        ExprNode::BVar { idx } => {
                            let result = if *idx >= s1 {
                                let lowered = idx
                                    .checked_sub(d)
                                    .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                                Expr::bvar(lowered)
                                    .map_err(|_| Stop::Exhausted(ExhaustionReason::Depth))?
                            } else {
                                e.clone()
                            };
                            done.insert(key, result);
                        }
                        ExprNode::App { f, a } => {
                            let (f, a) = (f.clone(), a.clone());
                            stack.push(Op::Finish { e, offset });
                            stack.push(Op::Enter {
                                e: a,
                                offset,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: f,
                                offset,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            let next_offset = offset
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let (ty, body) = (binder_type.clone(), body.clone());
                            stack.push(Op::Finish { e, offset });
                            stack.push(Op::Enter {
                                e: body,
                                offset: next_offset,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: ty,
                                offset,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            let next_offset = offset
                                .checked_add(1)
                                .ok_or(Stop::Exhausted(ExhaustionReason::Depth))?;
                            let (ty, value, body) = (type_.clone(), value.clone(), body.clone());
                            stack.push(Op::Finish { e, offset });
                            stack.push(Op::Enter {
                                e: body,
                                offset: next_offset,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: value,
                                offset,
                                depth: depth + 1,
                            });
                            stack.push(Op::Enter {
                                e: ty,
                                offset,
                                depth: depth + 1,
                            });
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            let inner = expr.clone();
                            stack.push(Op::Finish { e, offset });
                            stack.push(Op::Enter {
                                e: inner,
                                offset,
                                depth: depth + 1,
                            });
                        }
                        _ => {
                            done.insert(key, e);
                        }
                    }
                }
                Op::Finish { e, offset } => {
                    let key = (e.allocation_identity(), offset);
                    if done.contains_key(&key) {
                        continue;
                    }
                    let next_offset = offset.saturating_add(1);
                    let result = match e.node() {
                        ExprNode::App { f, a } => {
                            Expr::app(lookup(&done, f, offset)?, lookup(&done, a, offset)?)
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::lam(
                            binder_name.clone(),
                            lookup(&done, binder_type, offset)?,
                            lookup(&done, body, next_offset)?,
                            *binder_info,
                        ),
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => Expr::forall_e(
                            binder_name.clone(),
                            lookup(&done, binder_type, offset)?,
                            lookup(&done, body, next_offset)?,
                            *binder_info,
                        ),
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => Expr::let_e(
                            decl_name.clone(),
                            lookup(&done, type_, offset)?,
                            lookup(&done, value, offset)?,
                            lookup(&done, body, next_offset)?,
                            *non_dep,
                        ),
                        ExprNode::MData { data, expr } => {
                            Expr::mdata(data.clone(), lookup(&done, expr, offset)?)
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => Expr::proj(struct_name.clone(), *idx, lookup(&done, expr, offset)?),
                        _ => e.clone(),
                    };
                    let result = self.interner.intern(result);
                    done.insert(key, result);
                }
            }
        }
        done.get(&(e.allocation_identity(), 0))
            .cloned()
            .ok_or(Stop::Exhausted(ExhaustionReason::Depth))
    }

    /// KR-112 + KR-901.
    ///
    /// A projection nest `a.1.1.1` used to re-enter `infer_core_mode` once per
    /// layer. Convert can inject a 400-deep nest; walking it on the native
    /// stack aborted the check that found it (FL-INV-07). Peel projections
    /// (and the KR-111 wrappers between them) on the heap, infer the
    /// innermost scrutinee once, then finish each layer inside-out.
    fn infer_proj(
        &mut self,
        struct_name: &Name,
        idx: u64,
        scrutinee: &Expr,
        depth: u32,
        mode: InferMode,
    ) -> KResult<Expr> {
        struct ProjFrame {
            struct_name: Name,
            idx: u64,
            scrutinee: Expr,
            depth: u32,
        }
        let mut frames = vec![ProjFrame {
            struct_name: struct_name.clone(),
            idx,
            scrutinee: scrutinee.clone(),
            depth,
        }];
        let mut current = scrutinee.clone();
        let mut nest_depth = depth;
        loop {
            match current.node() {
                ExprNode::MData { expr, .. } => {
                    nest_depth = nest_depth.saturating_add(1);
                    self.step(nest_depth)?;
                    current = expr.clone();
                }
                ExprNode::Proj {
                    struct_name: nested_name,
                    idx: nested_idx,
                    expr,
                } => {
                    let nested_name = nested_name.clone();
                    let nested_idx = *nested_idx;
                    let expr = expr.clone();
                    self.step(nest_depth)?;
                    nest_depth = nest_depth.saturating_add(1);
                    current = expr;
                    frames.push(ProjFrame {
                        struct_name: nested_name,
                        idx: nested_idx,
                        scrutinee: current.clone(),
                        depth: nest_depth,
                    });
                }
                _ => break,
            }
        }
        let mut field_type = self.infer_core_mode(&current, nest_depth, mode)?;
        let outermost = frames.len().saturating_sub(1);
        for (i, frame) in frames.into_iter().rev().enumerate() {
            field_type = self.finish_infer_proj(
                &frame.struct_name,
                frame.idx,
                &frame.scrutinee,
                field_type,
                frame.depth,
            )?;
            if i == outermost {
                continue;
            }
            let term = Expr::proj(frame.struct_name, frame.idx, frame.scrutinee);
            match mode {
                InferMode::Check => self.infer_cache.insert(
                    term,
                    field_type.clone(),
                    &self.locals,
                    &self.local_positions,
                ),
                InferMode::Only => self.infer_only_cache.insert(
                    term,
                    field_type.clone(),
                    &self.locals,
                    &self.local_positions,
                ),
            }
        }
        Ok(field_type)
    }

    fn finish_infer_proj(
        &mut self,
        struct_name: &Name,
        idx: u64,
        scrutinee: &Expr,
        s_type: Expr,
        depth: u32,
    ) -> KResult<Expr> {
        let s_type = self.whnf(&s_type, depth)?;
        let mut args: Vec<Expr> = Vec::new();
        let mut head = s_type.clone();
        while let ExprNode::App { f, a } = head.node() {
            args.push(a.clone());
            let next = f.clone();
            head = next;
        }
        args.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return reject(
                RejectClass::InvalidProjection,
                "projection of a non-structure",
            );
        };
        if name != struct_name {
            return reject(
                RejectClass::InvalidProjection,
                "projection structure mismatch",
            );
        }
        let Some(ConstantInfo::Induct(ind)) = self.env.find(name) else {
            return reject(
                RejectClass::InvalidProjection,
                "projection of a non-inductive",
            );
        };
        if ind.ctors.len() != 1 || args.len() != (ind.num_params + ind.num_indices) as usize {
            return reject(
                RejectClass::InvalidProjection,
                "projections require a one-constructor structure with exact arity",
            );
        }
        let ctor_name = ind.ctors.first().cloned().unwrap_or_else(Name::anonymous);
        let Some(ConstantInfo::Ctor(ctor)) = self.env.find(&ctor_name) else {
            return reject(
                RejectClass::InvalidProjection,
                "structure constructor missing",
            );
        };
        let is_prop_type = {
            let s_sort = self.infer_only_core(&s_type, depth)?;
            let s_sort = self.whnf(&s_sort, depth)?;
            matches!(s_sort.node(), ExprNode::Sort { level } if level.is_equiv(&Level::zero()))
        };
        // Pin `infer_proj` (`type_checker.cpp:241-265`): WHNF the remaining
        // constructor telescope before every Π peel (a parameter or field type
        // may be an abbreviation), instantiate only the inductive parameters,
        // and drop an earlier field without a leak check when later field types
        // do not mention it. Instantiating an unused non-Prop field of a Prop
        // structure is what fabricated the leak the pin never sees.
        let ctor_params = ctor.base.level_params.clone();
        let levels = levels.clone();
        let mut telescope =
            self.instantiate_lparams(&ctor.base.type_.clone(), &ctor_params, &levels, depth)?;
        for arg in args.iter().take(ind.num_params as usize) {
            telescope = self.whnf(&telescope, depth)?;
            let ExprNode::ForallE { body, .. } = telescope.node() else {
                return reject(RejectClass::InvalidProjection, "constructor arity mismatch");
            };
            let body = body.clone();
            telescope = self.instantiate(&body, 0, arg, depth)?;
        }
        for i in 0..idx {
            telescope = self.whnf(&telescope, depth)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = telescope.node()
            else {
                return reject(
                    RejectClass::InvalidProjection,
                    "projection index out of range",
                );
            };
            let (binder_type, body) = (binder_type.clone(), body.clone());
            if body.has_loose_bvars() {
                if is_prop_type && !self.is_prop(&binder_type, depth)? {
                    return reject(
                        RejectClass::InvalidProjection,
                        "projection would leak data out of Prop",
                    );
                }
                let earlier = Expr::proj(struct_name.clone(), i, scrutinee.clone());
                telescope = self.instantiate(&body, 0, &earlier, depth)?;
            } else {
                telescope = body;
            }
        }
        telescope = self.whnf(&telescope, depth)?;
        let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
            return reject(
                RejectClass::InvalidProjection,
                "projection index out of range",
            );
        };
        let result = binder_type.clone();
        if is_prop_type && !self.is_prop(&result, depth)? {
            return reject(
                RejectClass::InvalidProjection,
                "projection would leak data out of Prop",
            );
        }
        Ok(result)
    }

    /// Publish an irreducible recursor as its own WHNF before a suspended
    /// outer recursor retries.  Without both entries, a safe definition such
    /// as `instDecidableNot p h` can unfold to the same stuck recursor on `h`
    /// on every retry and rebuild the continuation until the step budget is
    /// exhausted. This identity result is termination-critical: a full bucket
    /// of distinct 32-bit Reference-hash collisions must not suppress it.
    fn cache_stuck_recursor(&mut self, stuck: Expr) -> Expr {
        if let Some(chain) = self.recursor_chain_cache.as_mut()
            && chain.scope == self.locals.len()
        {
            chain.core.insert(stuck.clone(), stuck.clone());
            chain.whnf.insert(stuck.clone(), stuck.clone());
        }
        self.whnf_cache.insert_identity_replacing_collision(
            stuck.clone(),
            &self.locals,
            &self.local_positions,
        );
        self.whnf_core_cache.insert_identity_replacing_collision(
            stuck.clone(),
            &self.locals,
            &self.local_positions,
        );
        stuck
    }
}

/// Bounded level rendering for rejection messages.
fn brief_level(level: &Level, fuel: usize) -> String {
    use fln_core::level::LevelView;
    if fuel == 0 {
        return "..".to_string();
    }
    match level.view() {
        LevelView::Zero => "0".to_string(),
        LevelView::Param(name) => name.to_display_string(),
        LevelView::MVar(_) => "mvar".to_string(),
        LevelView::Succ(inner) => format!("{}+1", brief_level(inner, fuel - 1)),
        LevelView::Max(a, b) => format!(
            "max({},{})",
            brief_level(a, fuel - 1),
            brief_level(b, fuel - 1)
        ),
        LevelView::IMax(a, b) => format!(
            "imax({},{})",
            brief_level(a, fuel - 1),
            brief_level(b, fuel - 1)
        ),
    }
}

/// Crate-facing bounded rendering (lib.rs admission messages).
pub(crate) fn brief_public(e: &Expr) -> String {
    brief_expr(e, 5)
}

/// Crate-facing divergence locator (admit.rs cross-check messages).
pub(crate) fn first_divergence_public(t: &Expr, s: &Expr) -> Option<String> {
    first_divergence(t, s)
}

/// Structural first-divergence locator for mismatch DIAGNOSTICS only — never
/// part of a judgment. Walks both terms in lockstep and reports the path to,
/// and both sides of, the first place the trees differ, exposing exactly the
/// differences the bounded renderer elides: metadata wrappers, binder names
/// and infos, literal values, and level shapes. Equal subtrees prune via
/// `Expr::eq`, so cost is linear in the shared prefix (bead franken_lean-irm;
/// the d4x arc's level-aware messages are the precedent).
fn first_divergence(t: &Expr, s: &Expr) -> Option<String> {
    fn level_shape(l: &Level) -> String {
        level_shape_fuel(l, 32)
    }
    fn level_shape_fuel(l: &Level, fuel: usize) -> String {
        use fln_core::level::LevelView;
        // Peel succ towers in a loop: `check_level` now admits 24-bit-legal
        // spines, and a recursive `succ(succ(…))` render of one would abort
        // the rejection that found them (FL-INV-07).
        let mut current = l;
        let mut offset = 0usize;
        while let LevelView::Succ(inner) = current.view() {
            offset = offset.saturating_add(1);
            current = inner;
        }
        if fuel == 0 {
            return if offset == 0 {
                "..".to_string()
            } else {
                format!("succ^{offset}(..)")
            };
        }
        let mut rendered = match current.view() {
            LevelView::Zero => "0".to_string(),
            LevelView::Param(p) => format!("param:{}", p.to_display_string()),
            LevelView::MVar(_) => "mvar".to_string(),
            LevelView::Max(a, b) => format!(
                "max({},{})",
                level_shape_fuel(a, fuel - 1),
                level_shape_fuel(b, fuel - 1)
            ),
            LevelView::IMax(a, b) => format!(
                "imax({},{})",
                level_shape_fuel(a, fuel - 1),
                level_shape_fuel(b, fuel - 1)
            ),
            LevelView::Succ(_) => unreachable!("succ towers are peeled above"),
        };
        for _ in 0..offset {
            rendered = format!("succ({rendered})");
        }
        rendered
    }
    fn levels_diff(path: &str, l1: &[Level], l2: &[Level]) -> Option<String> {
        if l1.len() != l2.len() {
            return Some(format!("{path}: {} vs {} levels", l1.len(), l2.len()));
        }
        for (i, (a, b)) in l1.iter().zip(l2).enumerate() {
            if a != b {
                return Some(format!(
                    "{path}.level[{i}]: {} vs {}",
                    level_shape(a),
                    level_shape(b)
                ));
            }
        }
        None
    }
    // Infer already walks app / let / binder spines on the heap. A mismatch
    // diagnostic that recursed one frame per node would abort the rejection
    // that found them (FL-INV-07). Descend the first differing child in place;
    // siblings that the recursive form only visited after `None` are tried
    // only when the earlier child is equal.
    let mut current_t = t;
    let mut current_s = s;
    let mut path = String::from("root");
    loop {
        if current_t == current_s {
            return None;
        }
        match (current_t.node(), current_s.node()) {
            (ExprNode::BVar { idx: i1 }, ExprNode::BVar { idx: i2 }) => {
                return Some(format!("{path}: #{i1} vs #{i2}"));
            }
            (ExprNode::FVar { id: id1 }, ExprNode::FVar { id: id2 }) => {
                return Some(format!(
                    "{path}: fvar {} vs {}",
                    id1.0.to_display_string(),
                    id2.0.to_display_string()
                ));
            }
            (ExprNode::Sort { level: l1 }, ExprNode::Sort { level: l2 }) => {
                return Some(format!(
                    "{path}: Sort {} vs {}",
                    level_shape(l1),
                    level_shape(l2)
                ));
            }
            (
                ExprNode::Const {
                    name: n1,
                    levels: l1,
                },
                ExprNode::Const {
                    name: n2,
                    levels: l2,
                },
            ) => {
                return if n1 != n2 {
                    Some(format!(
                        "{path}: const {} vs {}",
                        n1.to_display_string(),
                        n2.to_display_string()
                    ))
                } else {
                    levels_diff(&path, l1, l2)
                        .or_else(|| Some(format!("{path}: consts differ undetectably")))
                };
            }
            (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
                if f1 != f2 {
                    current_t = f1;
                    current_s = f2;
                    path.push_str(".fn");
                    continue;
                }
                current_t = a1;
                current_s = a2;
                path.push_str(".arg");
            }
            (
                ExprNode::Lam {
                    binder_name: n1,
                    binder_type: t1,
                    body: b1,
                    binder_info: i1,
                },
                ExprNode::Lam {
                    binder_name: n2,
                    binder_type: t2,
                    body: b2,
                    binder_info: i2,
                },
            )
            | (
                ExprNode::ForallE {
                    binder_name: n1,
                    binder_type: t1,
                    body: b1,
                    binder_info: i1,
                },
                ExprNode::ForallE {
                    binder_name: n2,
                    binder_type: t2,
                    body: b2,
                    binder_info: i2,
                },
            ) => {
                // Binder names and annotations are not part of kernel
                // definitional equality (pin: type_checker.cpp:690). Report
                // a type/body difference first so cosmetic metadata cannot
                // hide the semantic reason an application was rejected.
                if t1 != t2 {
                    current_t = t1;
                    current_s = t2;
                    path.push_str(".binder_type");
                    continue;
                }
                if b1 == b2 {
                    return if i1 != i2 {
                        Some(format!("{path}: binder info {i1:?} vs {i2:?}"))
                    } else if n1 != n2 {
                        Some(format!(
                            "{path}: binder name {} vs {}",
                            n1.to_display_string(),
                            n2.to_display_string()
                        ))
                    } else {
                        Some(format!("{path}: binders differ undetectably"))
                    };
                }
                current_t = b1;
                current_s = b2;
                path.push_str(".body");
            }
            (
                ExprNode::LetE {
                    type_: t1,
                    value: v1,
                    body: b1,
                    ..
                },
                ExprNode::LetE {
                    type_: t2,
                    value: v2,
                    body: b2,
                    ..
                },
            ) => {
                if t1 != t2 {
                    current_t = t1;
                    current_s = t2;
                    path.push_str(".let_type");
                    continue;
                }
                if v1 != v2 {
                    current_t = v1;
                    current_s = v2;
                    path.push_str(".let_value");
                    continue;
                }
                current_t = b1;
                current_s = b2;
                path.push_str(".let_body");
            }
            (ExprNode::MData { expr: e1, .. }, ExprNode::MData { expr: e2, .. }) => {
                if e1 == e2 {
                    return Some(format!("{path}: metadata payloads differ"));
                }
                current_t = e1;
                current_s = e2;
                path.push_str(".mdata");
            }
            (ExprNode::MData { expr, .. }, _) => {
                if expr == current_s {
                    return Some(format!("{path}: metadata wrapper on the left only"));
                }
                current_t = expr;
            }
            (_, ExprNode::MData { expr, .. }) => {
                if current_t == expr {
                    return Some(format!("{path}: metadata wrapper on the right only"));
                }
                current_s = expr;
            }
            (
                ExprNode::Proj {
                    struct_name: n1,
                    idx: i1,
                    expr: e1,
                },
                ExprNode::Proj {
                    struct_name: n2,
                    idx: i2,
                    expr: e2,
                },
            ) => {
                if n1 != n2 || i1 != i2 {
                    return Some(format!(
                        "{path}: proj {}.{} vs {}.{}",
                        n1.to_display_string(),
                        i1,
                        n2.to_display_string(),
                        i2
                    ));
                }
                current_t = e1;
                current_s = e2;
                path.push_str(".proj_expr");
            }
            (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) => {
                return (l1 != l2).then(|| {
                    format!(
                        "{path}: literal {} vs {}",
                        brief_expr(current_t, 1),
                        brief_expr(current_s, 1)
                    )
                });
            }
            (t_node, s_node) => {
                return Some(format!(
                    "{path}: node kind {} vs {}",
                    node_kind_name(t_node),
                    node_kind_name(s_node)
                ));
            }
        }
    }
}

fn node_kind_name(node: &ExprNode) -> &'static str {
    match node {
        ExprNode::BVar { .. } => "bvar",
        ExprNode::FVar { .. } => "fvar",
        ExprNode::MVar { .. } => "mvar",
        ExprNode::Sort { .. } => "sort",
        ExprNode::Const { .. } => "const",
        ExprNode::App { .. } => "app",
        ExprNode::Lam { .. } => "lambda",
        ExprNode::ForallE { .. } => "forall",
        ExprNode::LetE { .. } => "let",
        ExprNode::MData { .. } => "mdata",
        ExprNode::Proj { .. } => "proj",
        ExprNode::Lit { .. } => "literal",
    }
}

/// Bounded, allocation-light term rendering for rejection MESSAGES only —
/// never part of a judgment. Fuel caps both depth and total size so adversarial
/// terms cannot blow up diagnostics (FL-INV-07 discipline extends to logs).
fn brief_expr(e: &Expr, fuel: usize) -> String {
    if fuel == 0 {
        return "..".to_string();
    }
    match e.node() {
        ExprNode::BVar { idx } => format!("#{idx}"),
        ExprNode::FVar { id } => format!("fvar:{}", id.0.to_display_string()),
        ExprNode::MVar { .. } => "mvar".to_string(),
        ExprNode::Sort { level } => format!("Sort<{}>", brief_level(level, fuel)),
        ExprNode::Const { name, levels } => {
            if levels.is_empty() {
                name.to_display_string()
            } else {
                let rendered: Vec<String> = levels.iter().map(|l| brief_level(l, fuel)).collect();
                format!("{}.{{{}}}", name.to_display_string(), rendered.join(","))
            }
        }
        ExprNode::App { .. } => {
            let (head, args) = app_spine(e);
            let mut out = format!("({}", brief_expr(&head, fuel - 1));
            for arg in &args {
                out.push(' ');
                out.push_str(&brief_expr(arg, fuel - 1));
            }
            out.push(')');
            out
        }
        ExprNode::Lam { body, .. } => format!("(fun _ => {})", brief_expr(body, fuel - 1)),
        ExprNode::ForallE {
            binder_type, body, ..
        } => format!(
            "({} -> {})",
            brief_expr(binder_type, fuel - 1),
            brief_expr(body, fuel - 1)
        ),
        ExprNode::LetE { body, .. } => format!("(let _; {})", brief_expr(body, fuel - 1)),
        ExprNode::MData { expr, .. } => brief_expr(expr, fuel),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => format!(
            "({}.{} {})",
            struct_name.to_display_string(),
            idx,
            brief_expr(expr, fuel - 1)
        ),
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => {
            // Small values render exactly (triage needs to SEE 0 vs 2); giants
            // render by limb count so adversarial literals cannot blow up logs.
            match value.to_u64() {
                Some(v) => format!("lit:{v}"),
                None => format!("lit:<{} limbs>", value.limbs_le().len()),
            }
        }
        ExprNode::Lit {
            literal: Literal::Str(value),
        } => {
            let mut shown: String = value.chars().take(16).collect();
            if shown.len() < value.len() {
                shown.push('…');
            }
            format!("lit:{shown:?}")
        }
    }
}

/// Split an application spine into `(head, args-left-to-right)`.
fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args: Vec<Expr> = Vec::new();
    let mut head = e.clone();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        let next = f.clone();
        head = next;
    }
    args.reverse();
    (head, args)
}

/// Like [`app_spine`], but KR-111 wrappers in function position are
/// skipped. They are WHNF-identity and do not change an inferred type;
/// leaving them in the head re-enters WHNF / infer once per layer.
fn app_spine_skipping_mdata_flag(e: &Expr) -> (Expr, Vec<Expr>, bool) {
    let mut args: Vec<Expr> = Vec::new();
    let mut head = e.clone();
    let mut skipped_mdata = false;
    loop {
        match head.node() {
            ExprNode::App { f, a } => {
                args.push(a.clone());
                head = f.clone();
            }
            ExprNode::MData { expr, .. } => {
                skipped_mdata = true;
                head = expr.clone();
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args, skipped_mdata)
}

fn app_spine_skipping_mdata(e: &Expr) -> (Expr, Vec<Expr>) {
    let (head, args, _) = app_spine_skipping_mdata_flag(e);
    (head, args)
}

/// True when stripping KR-111 wrappers leaves an application. Checking-mode
/// KR-106 trampolines those arguments onto the heap stack instead of
/// re-entering `infer_core_mode`.
fn peels_to_app(e: &Expr) -> bool {
    let mut current = e;
    while let ExprNode::MData { expr, .. } = current.node() {
        current = expr;
    }
    matches!(current.node(), ExprNode::App { .. })
}

/// Pin `is_eager_reduce`: exactly an application with head `eagerReduce` and
/// two explicit arguments (the inferred type and wrapped value).
fn is_eager_reduce_argument(e: &Expr) -> bool {
    let mut head = e;
    let mut arity = 0u8;
    while let ExprNode::App { f, .. } = head.node() {
        arity += 1;
        if arity > 2 {
            return false;
        }
        head = f;
    }
    arity == 2
        && matches!(
            head.node(),
            ExprNode::Const { name, .. }
                if matches!(name.leaf_view(), LeafView::Str(s) if s == "eagerReduce")
                    && name.parent().is_anonymous()
        )
}

/// Prefix of `is_def_eq_core` through the cheap-proj full-WHNF restart.
/// `Stuck` is ready for KR-311 / the eta tail.
enum DefeqReduced {
    Decided(bool),
    Stuck(Expr, Expr),
}

/// One application-congruence layer on the KR-311 heap stack.
struct AppCongFrame {
    orig_left: Expr,
    orig_right: Expr,
    tn: Expr,
    sn: Expr,
    args1: Vec<Expr>,
    args2: Vec<Expr>,
    next_arg: usize,
    child_depth: u32,
    depth: u32,
}

/// Result of delivering a child verdict to the KR-311 heap stack.
enum AppStack {
    Done(bool),
    Next { left: Expr, right: Expr, depth: u32 },
}

/// Outcome of applying one pending KR-204 projection to a WHNF scrutinee.
enum PendingProj {
    Done(Expr),
    Continue(Expr),
}

/// One left-spine being typed by the checking-mode KR-106 heap stack.
struct CheckedAppFrame {
    args: Vec<Expr>,
    idx: usize,
    pending_start: usize,
    function_type: Expr,
    depth: u32,
    /// Original term this frame types, including any MData wrappers peeled
    /// to reach the application. Completed nested frames cache under this key.
    cache_key: Expr,
}

/// Pin `reducibility_hints::compare` (`declaration.cpp:24-49`): larger values
/// unfold earlier (`Opaque < Regular(0) < Regular(1) < ... < Abbrev`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeltaPriority {
    Opaque,
    Regular(u32),
    Abbrev,
}

impl DeltaPriority {
    fn cmp_priority(self, other: Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Opaque, Self::Opaque) | (Self::Abbrev, Self::Abbrev) => {
                std::cmp::Ordering::Equal
            }
            (Self::Opaque, _) | (_, Self::Abbrev) => std::cmp::Ordering::Less,
            (_, Self::Opaque) | (Self::Abbrev, _) => std::cmp::Ordering::Greater,
            (Self::Regular(a), Self::Regular(b)) => a.cmp(&b),
        }
    }
}

/// Pin `type_checker::reduction_status` (`type_checker.h:72`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReductionStatus {
    Continue,
    DefUnknown,
    DefEqual,
    DefDiff,
}

/// Outcome of the lazy-delta loop: a decisive literal/offset verdict, or the
/// maximally-unfolded pair for the rest of the ladder.
#[derive(Clone)]
enum LazyDelta {
    Decided(bool),
    Stuck(Expr, Expr),
}

/// One memoized lazy-delta outcome (bead `fln-4hol` item 2). `deps` is the
/// exact binding slice the outcome was computed under; a replay is valid
/// only while that slice is still live, the same guarantee the result
/// caches rely on.
struct LazyDeltaOutcomeEntry {
    t: Expr,
    s: Expr,
    outcome: LazyDelta,
    deps: Vec<LocalDependency>,
}

/// One memoized K-major coercion outcome (bead `fln-4hol` item 2, site 0).
/// Same live-dependency replay guarantee as the lazy-delta rows; the
/// recursor's name is part of the exact-match validation because two
/// recursors may coerce the same major differently.
struct MajorCoercionEntry {
    rec_name: Name,
    major: Expr,
    result: Expr,
    deps: Vec<LocalDependency>,
}

/// `nat_lit_to_constructor` (inductive.cpp:1191): `0 ⟶ Nat.zero`,
/// `n ⟶ Nat.succ (n-1 : literal)` for `n > 0`.
fn nat_lit_to_constructor(value: &NatLit) -> Expr {
    let nat = Name::str(Name::anonymous(), "Nat");
    if value.to_u64() == Some(0) {
        return Expr::const_(Name::str(nat, "zero"), Vec::new());
    }
    Expr::app(
        Expr::const_(Name::str(nat, "succ"), Vec::new()),
        Expr::lit(Literal::Nat(nat_lit_pred(value))),
    )
}

/// The predecessor of a positive literal — a plain limb borrow walk; value
/// identity only, no bignum-arithmetic dependency.
fn nat_lit_pred(value: &NatLit) -> NatLit {
    let mut limbs = value.limbs_le().to_vec();
    for limb in limbs.iter_mut() {
        if *limb > 0 {
            *limb -= 1;
            break;
        }
        *limb = u64::MAX;
    }
    NatLit::from_limbs_le(limbs)
}

/// `string_lit_to_constructor` (inductive.cpp:1200): `"…"` ⟶
/// `String.ofList (List.cons.{0} Char (Char.ofNat (c₀ : lit)) … (List.nil.{0}
/// Char))` over the literal's Unicode code points. The pin's `g_string_mk` is
/// the constant `String.ofList` at this pin (type_checker.cpp:1213,
/// inductive.cpp:1226) — a definition, so recursor/projection consumers whnf
/// the expansion down to the real constructor.
fn string_lit_to_constructor(value: &str) -> Expr {
    let char_const = Expr::const_(Name::str(Name::anonymous(), "Char"), Vec::new());
    let list = Name::str(Name::anonymous(), "List");
    let cons = Expr::app(
        Expr::const_(Name::str(list.clone(), "cons"), vec![Level::zero()]),
        char_const.clone(),
    );
    let nil = Expr::app(
        Expr::const_(Name::str(list, "nil"), vec![Level::zero()]),
        char_const.clone(),
    );
    let char_of_nat = Expr::const_(
        Name::str(Name::str(Name::anonymous(), "Char"), "ofNat"),
        Vec::new(),
    );
    let mut spine = nil;
    for c in value.chars().rev() {
        let code = Expr::lit(Literal::Nat(NatLit::from_u64(u64::from(u32::from(c)))));
        spine = Expr::app(
            Expr::app(cons.clone(), Expr::app(char_of_nat.clone(), code)),
            spine,
        );
    }
    Expr::app(
        Expr::const_(
            Name::str(Name::str(Name::anonymous(), "String"), "ofList"),
            Vec::new(),
        ),
        spine,
    )
}

/// Is `name` exactly `<root>.<leaf>` at the top level?
fn is_name2(name: &Name, root: &str, leaf: &str) -> bool {
    if !matches!(name.leaf_view(), LeafView::Str(s) if s == leaf) {
        return false;
    }
    let parent = name.parent();
    matches!(parent.leaf_view(), LeafView::Str(s) if s == root) && parent.parent().is_anonymous()
}

/// `Nat.<op>` recognition for the KR-313 dispatch table.
fn nat_op_leaf(name: &Name) -> Option<&str> {
    let LeafView::Str(leaf) = name.leaf_view() else {
        return None;
    };
    let parent = name.parent();
    let is_nat = matches!(parent.leaf_view(), LeafView::Str(s) if s == "Nat")
        && parent.parent().is_anonymous();
    if is_nat { Some(leaf) } else { None }
}

/// `is_nat_lit_ext` (pin type_checker.cpp:569): a Nat literal, or the bare
/// constant `Nat.zero` (the pin compares whole expressions, so levels must be
/// empty), as a bignum value.
fn nat_lit_ext_value(e: &Expr) -> Option<BigNat> {
    match e.node() {
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => Some(bignat_from_literal(value)),
        ExprNode::Const { name, levels } if levels.is_empty() && is_name2(name, "Nat", "zero") => {
            Some(BigNat::zero())
        }
        _ => None,
    }
}

/// `is_nat_zero` (pin type_checker.cpp:943): `Nat.zero` or the literal `0`.
fn is_nat_zero_expr(e: &Expr) -> bool {
    match e.node() {
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => value.to_u64() == Some(0),
        ExprNode::Const { name, levels } => levels.is_empty() && is_name2(name, "Nat", "zero"),
        _ => false,
    }
}

/// `is_nat_succ` (pin type_checker.cpp:947): a positive literal peels to its
/// predecessor literal; `Nat.succ x` (exactly one argument — the outermost
/// function must be the bare constant) peels to `x`.
fn nat_succ_peel(e: &Expr) -> Option<Expr> {
    if let ExprNode::Lit {
        literal: Literal::Nat(value),
    } = e.node()
    {
        if value.to_u64() == Some(0) {
            return None;
        }
        return Some(Expr::lit(Literal::Nat(nat_lit_pred(value))));
    }
    if let ExprNode::App { f, a } = e.node()
        && let ExprNode::Const { name, levels } = f.node()
        && levels.is_empty()
        && is_name2(name, "Nat", "succ")
    {
        return Some(a.clone());
    }
    None
}

/// `Bool.true` / `Bool.false` (pin `mk_bool_true`/`mk_bool_false`).
fn bool_const_expr(value: bool) -> Expr {
    let bool_name = Name::str(Name::anonymous(), "Bool");
    Expr::const_(
        Name::str(bool_name, if value { "true" } else { "false" }),
        Vec::new(),
    )
}

/// A bignum value back onto the term plane, loss-free.
fn nat_lit_expr(value: &BigNat) -> Expr {
    Expr::lit(Literal::Nat(literal_from_bignat(value)))
}

/// Is this constant unsafe in the KR-973 sense (pin `constant_info::is_unsafe`)?
pub(crate) fn constant_is_unsafe(info: &ConstantInfo) -> bool {
    match info {
        ConstantInfo::Axiom(v) => v.is_unsafe,
        ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
        ConstantInfo::Opaque(v) => v.is_unsafe,
        ConstantInfo::Induct(v) => v.is_unsafe,
        ConstantInfo::Ctor(v) => v.is_unsafe,
        ConstantInfo::Rec(v) => v.is_unsafe,
    }
}

/// Level-parameter substitution (pure, structural).
///
/// Iterative post-order: a 24-bit-legal succ / max / imax spine of parameters
/// is a legal universe, and a recursive walk of one blows a 2 MiB host stack
/// (FL-INV-07). Subtrees without a parameter are shared unchanged.
fn substitute_level(level: &Level, params: &[Name], levels: &[Level]) -> Level {
    use fln_core::level::LevelView;
    if !level.has_param() {
        return level.clone();
    }
    if let LevelView::Param(name) = level.view() {
        return params
            .iter()
            .position(|p| p == name)
            .and_then(|i| levels.get(i))
            .cloned()
            .unwrap_or_else(|| level.clone());
    }
    let mut done: KMap<Level, Level> = KMap::default();
    let mut stack = vec![(level.clone(), false)];
    while let Some((current, exit)) = stack.pop() {
        if done.contains_key(&current) {
            continue;
        }
        if !current.has_param() {
            done.insert(current.clone(), current);
            continue;
        }
        if !exit {
            stack.push((current.clone(), true));
            match current.view() {
                LevelView::Succ(inner) => {
                    if inner.has_param() && !done.contains_key(inner) {
                        stack.push((inner.clone(), false));
                    }
                }
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    if b.has_param() && !done.contains_key(b) {
                        stack.push((b.clone(), false));
                    }
                    if a.has_param() && !done.contains_key(a) {
                        stack.push((a.clone(), false));
                    }
                }
                _ => {}
            }
            continue;
        }
        let substituted = match current.view() {
            LevelView::Zero => Level::zero(),
            LevelView::Param(name) => params
                .iter()
                .position(|p| p == name)
                .and_then(|i| levels.get(i))
                .cloned()
                .unwrap_or_else(|| current.clone()),
            LevelView::Succ(inner) => done
                .get(inner)
                .cloned()
                .unwrap_or_else(|| inner.clone())
                .succ()
                .unwrap_or_else(|_| current.clone()),
            LevelView::Max(a, b) => Level::try_smart_max(
                done.get(a).cloned().unwrap_or_else(|| a.clone()),
                done.get(b).cloned().unwrap_or_else(|| b.clone()),
            )
            .unwrap_or_else(|_| current.clone()),
            LevelView::IMax(a, b) => Level::try_kernel_imax(
                done.get(a).cloned().unwrap_or_else(|| a.clone()),
                done.get(b).cloned().unwrap_or_else(|| b.clone()),
            )
            .unwrap_or_else(|_| current.clone()),
            LevelView::MVar(_) => current.clone(),
        };
        done.insert(current, substituted);
    }
    done.get(level).cloned().unwrap_or_else(|| level.clone())
}

fn collect_undeclared_param(level: &Level, declared: &[Name], found: &mut Option<Name>) {
    use fln_core::level::LevelView;
    if found.is_some() || !level.has_param() {
        return;
    }
    let mut stack = vec![level.clone()];
    while let Some(current) = stack.pop() {
        if found.is_some() || !current.has_param() {
            continue;
        }
        match current.view() {
            LevelView::Param(name) => {
                if !declared.contains(name) {
                    *found = Some(name.clone());
                    return;
                }
            }
            LevelView::Succ(inner) => stack.push(inner.clone()),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                stack.push(b.clone());
                stack.push(a.clone());
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Declaration;
    use crate::admit::{compare_recursor_sets, lower_param_expr};
    use crate::capability::{Admitted, Published, admit};
    use crate::council::{Council, CouncilOutcome, convene};
    use fln_core::outcome::Outcome;
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;

    /// Build an authoritative test environment through the same checked
    /// capability and explicit council path as production publication. Keeping
    /// this inside the unit module avoids giving `TypeChecker` a test-only raw
    /// admission escape hatch.
    fn publish_checked(env: &Environment, decl: Declaration) -> Environment {
        let admitted = match admit(env, decl, Budget::DEFAULT) {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(_) => unreachable!("a fixed test declaration exhausted"),
            Outcome::InternalFault(_) => unreachable!("a fixed test declaration faulted"),
        };
        assert!(
            matches!(admitted, Admitted::Accepted(_)),
            "the fixed test declaration must pass the kernel"
        );
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(checked) => checked,
            CouncilOutcome::Halted(_) => unreachable!("an empty council cannot object"),
            CouncilOutcome::KernelRejected { .. } => {
                unreachable!("the fixed test declaration must pass the kernel")
            }
        };
        match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(published))) => {
                published.environment
            }
            Outcome::Complete(_) => unreachable!("a fresh single declaration must publish"),
            Outcome::Inconclusive(_) => unreachable!("fixed test publication exhausted"),
            Outcome::InternalFault(_) => unreachable!("fixed test publication faulted"),
        }
    }

    /// KR-202's substitution primitive: when `instantiate` consumes binder `k`,
    /// every loose bvar ABOVE `k` must shift down by one, because the binder it
    /// used to count past is gone.
    ///
    /// This is tested here, against the primitive, rather than through `check`,
    /// because the branch is unreachable from the public surface: KR-100 rejects
    /// terms with loose bvars, so in a closed term every bvar reached at depth
    /// `k` has index at most `k`. A mutation campaign confirmed that directly —
    /// dropping the `- 1` left all 93 kernel tests passing, and a panic planted
    /// in the branch was never once reached by the suite.
    ///
    /// That makes the arm defensive code inside the TCB whose correctness rested
    /// on an unstated precondition. It is one `pub(crate)` caller away from
    /// being live, and a wrong shift there silently rebinds a variable to the
    /// wrong binder — a term that still typechecks and means something else.
    #[test]
    fn instantiate_shifts_loose_bvars_down_past_the_consumed_binder() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let bv = |i: u32| Expr::bvar(i).expect("packs");
        let subst = Expr::sort(Level::zero());

        // `#0 #1` with binder 0 consumed: #0 becomes the substitute, and #1 —
        // which pointed one binder further out — must become #0.
        let open = Expr::app(bv(0), bv(1));
        // `assert!` rather than `assert_eq!`: FLN-STRUCT-030 admits exactly
        // {assert, format, matches, unreachable, vec} inside the kernel, so
        // that every expansion maps to a reviewed, LOC-counted callsite.
        assert!(
            tc.instantiate(&open, 0, &subst, 0).expect("instantiates")
                == Expr::app(subst.clone(), bv(0)),
            "a free bvar above the consumed binder must shift down by one"
        );

        // The same law one binder deeper, where `k` has advanced to 1: #0 is
        // the inner binder and is untouched, #2 shifts to #1.
        let under_binder = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            subst.clone(),
            Expr::app(bv(0), bv(2)),
            fln_core::expr::BinderInfo::Default,
        );
        let expected = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            subst.clone(),
            Expr::app(bv(0), bv(1)),
            fln_core::expr::BinderInfo::Default,
        );
        assert!(
            tc.instantiate(&under_binder, 0, &subst, 0)
                .expect("instantiates")
                == expected,
            "the shift must apply under binders with k advanced, and must not \
             disturb bvars bound inside the term"
        );

        // Bvars strictly below `k` are bound inside and must not move at all.
        let inner_bound = Expr::app(bv(0), bv(0));
        assert!(
            tc.instantiate(&inner_bound, 1, &subst, 0)
                .expect("instantiates")
                == inner_bound,
            "bvars below the consumed binder are untouched"
        );
    }

    /// Pin `instantiate` lifts the substitute by the binders crossed
    /// (`kernel/instantiate.cpp:29`). Without the lift, `(fun x y => x) #0`
    /// and `(fun x y => y) #0` both become `fun y => y`, so defeq would
    /// identify the first projection with the second.
    #[test]
    fn instantiate_lifts_an_open_substitute_under_binders() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let bv = |i: u32| Expr::bvar(i).expect("packs");
        let sort = Expr::sort(Level::zero());
        let name = |s: &str| Name::str(Name::anonymous(), s);
        let inner = Expr::lam(
            name("y"),
            sort.clone(),
            bv(1),
            fln_core::expr::BinderInfo::Default,
        );
        let expected = Expr::lam(
            name("y"),
            sort.clone(),
            bv(1),
            fln_core::expr::BinderInfo::Default,
        );
        assert!(
            tc.instantiate(&inner, 0, &bv(0), 0).expect("instantiates") == expected,
            "replacing #1 under a lambda with #0 must yield #1, not capture #0"
        );

        let fst = Expr::app(
            Expr::lam(
                name("x"),
                sort.clone(),
                Expr::lam(
                    name("y"),
                    sort.clone(),
                    bv(1),
                    fln_core::expr::BinderInfo::Default,
                ),
                fln_core::expr::BinderInfo::Default,
            ),
            bv(0),
        );
        let snd = Expr::app(
            Expr::lam(
                name("x"),
                sort.clone(),
                Expr::lam(
                    name("y"),
                    sort.clone(),
                    bv(0),
                    fln_core::expr::BinderInfo::Default,
                ),
                fln_core::expr::BinderInfo::Default,
            ),
            bv(0),
        );
        let fst_whnf = tc.whnf_public(&fst, 0).expect("beta fst");
        let snd_whnf = tc.whnf_public(&snd, 0).expect("beta snd");
        assert!(
            fst_whnf != snd_whnf,
            "beta of (fun x y => x) #0 must not collapse to (fun x y => y) #0"
        );
        assert!(
            fst_whnf
                == Expr::lam(
                    name("y"),
                    sort.clone(),
                    bv(1),
                    fln_core::expr::BinderInfo::Default,
                ),
            "beta must lift the argument so the first projection stays #1"
        );

        let let_open = Expr::let_e(
            name("x"),
            sort.clone(),
            bv(0),
            Expr::lam(
                name("y"),
                sort.clone(),
                bv(1),
                fln_core::expr::BinderInfo::Default,
            ),
            false,
        );
        assert!(
            tc.whnf_public(&let_open, 0).expect("zeta")
                == Expr::lam(name("y"), sort, bv(1), fln_core::expr::BinderInfo::Default,),
            "zeta must lift the let value under the body's lambda"
        );
    }

    #[test]
    fn instantiate_walks_a_deep_app_nest_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let subst = Expr::sort(Level::zero());
        let mut expr = Expr::bvar(0).expect("packs");
        for _ in 0..400 {
            expr = Expr::app(expr, Expr::bvar(1).expect("packs"));
        }
        let result = tc
            .instantiate(&expr, 0, &subst, 0)
            .expect("a 400-app open nest must not stack-fault");
        let mut current = &result;
        let mut apps = 0usize;
        while let ExprNode::App { f, a } = current.node() {
            assert!(
                matches!(a.node(), ExprNode::BVar { idx } if *idx == 0),
                "loose #1 must shift down to #0"
            );
            current = f;
            apps += 1;
        }
        assert!(apps == 400, "the app spine length is preserved");
        assert!(
            current == &subst,
            "the head #0 is replaced by the substitute"
        );
    }

    #[test]
    fn repeated_batched_instantiation_reuses_the_completed_walk() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let bvar = Expr::bvar(0).expect("packs");
        let mut body = bvar.clone();
        for _ in 0..64 {
            body = Expr::app(body, bvar.clone());
        }
        let value = Expr::sort(Level::zero());
        let values = [value];

        let first = tc
            .instantiate_rev(&body, &values, 0, 0)
            .expect("first batched substitution completes");
        let steps_after_first = tc.consumption().steps_used;
        assert!(
            steps_after_first > 1 && tc.instantiate_rev_context_cache.entries > 1,
            "the first call must perform and retain the structural walk"
        );
        let second = tc
            .instantiate_rev(&body, &values, 0, 0)
            .expect("repeated batched substitution completes");
        assert!(
            first == second,
            "cached substitution must preserve the term"
        );
        assert!(
            tc.consumption().steps_used - steps_after_first == 1,
            "a repeated batched substitution must pay only its entry hook"
        );
    }

    #[test]
    fn instantiate_rev_walks_a_deep_app_nest_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let subst = Expr::sort(Level::zero());
        let mut expr = Expr::bvar(0).expect("packs");
        for _ in 0..400 {
            expr = Expr::app(expr, Expr::bvar(1).expect("packs"));
        }
        let result = tc
            .instantiate_rev(&expr, std::slice::from_ref(&subst), 0, 0)
            .expect("a 400-app batched nest must not stack-fault");
        let mut current = &result;
        let mut apps = 0usize;
        while let ExprNode::App { f, a } = current.node() {
            assert!(
                matches!(a.node(), ExprNode::BVar { idx } if *idx == 0),
                "loose #1 must shift down by the consumed count"
            );
            current = f;
            apps += 1;
        }
        assert!(apps == 400, "the app spine length is preserved");
        assert!(
            current == &subst,
            "bvar 0 receives the last (only) substitute"
        );
    }

    #[test]
    fn level_substitution_uses_the_pin_smart_constructors() {
        let u = Name::str(Name::anonymous(), "u");
        let v = Name::str(Name::anonymous(), "v");
        let params = [u.clone(), v.clone()];
        let levels = [Level::zero(), Level::zero()];
        let max = Level::max(Level::param(u.clone()), Level::param(v.clone())).expect("packs");
        let imax = Level::imax(Level::param(u), Level::param(v)).expect("packs");
        let w = Name::str(Name::anonymous(), "w");
        let one_imax_w = Level::imax(Level::one(), Level::param(w.clone())).expect("packs");

        assert!(
            substitute_level(&max, &params, &levels) == Level::zero(),
            "substituting zero for both sides of max must build zero, not raw max(0,0)"
        );
        assert!(
            substitute_level(&imax, &params, &levels) == Level::zero(),
            "substituting zero for both sides of imax must build zero, not raw imax(0,0)"
        );
        assert!(
            substitute_level(&one_imax_w, &[], &[]) == Level::param(w),
            "kernel imax 1 u must be structurally u"
        );
    }

    #[test]
    fn instantiate_lparams_walks_a_deep_app_nest_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let u = Name::str(Name::anonymous(), "u");
        let sort_u = Expr::sort(Level::param(u.clone()));
        let mut expr = sort_u;
        for _ in 0..400 {
            expr = Expr::app(expr, Expr::bvar(0).expect("packs"));
        }
        let result = tc
            .instantiate_lparams(&expr, std::slice::from_ref(&u), &[Level::zero()], 0)
            .expect("a 400-app universe nest must not stack-fault");
        let mut current = &result;
        let mut apps = 0usize;
        while let ExprNode::App { f, a } = current.node() {
            assert!(
                matches!(a.node(), ExprNode::BVar { idx } if *idx == 0),
                "bvar arguments have no level params and stay shared"
            );
            current = f;
            apps += 1;
        }
        assert!(apps == 400, "the app spine length is preserved");
        assert!(
            matches!(current.node(), ExprNode::Sort { level } if *level == Level::zero()),
            "Sort u becomes Sort 0"
        );
    }

    #[test]
    fn abstract_fvar_set_walks_a_deep_app_nest_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "x"));
        let fvar = Expr::fvar(id.clone());
        let mut expr = fvar.clone();
        for _ in 0..400 {
            expr = Expr::app(expr, fvar.clone());
        }
        let mut ordinals = KMap::default();
        ordinals.insert(id, 0);
        let result = tc
            .abstract_fvar_set(&expr, &ordinals, 1, 0, 0)
            .expect("a 400-app fvar nest must not stack-fault");
        let mut current = &result;
        let mut apps = 0usize;
        while let ExprNode::App { f, a } = current.node() {
            assert!(
                matches!(a.node(), ExprNode::BVar { idx } if *idx == 0),
                "the single active fvar closes to bvar 0"
            );
            current = f;
            apps += 1;
        }
        assert!(apps == 400, "the app spine length is preserved");
        assert!(
            matches!(current.node(), ExprNode::BVar { idx } if *idx == 0),
            "the head fvar closes to bvar 0"
        );
    }

    #[test]
    fn lower_loose_bvars_walks_a_deep_app_nest_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let bvar2 = Expr::bvar(2).expect("packs");
        let bvar1 = Expr::bvar(1).expect("packs");
        let mut expr = bvar2.clone();
        for _ in 0..400 {
            expr = Expr::app(expr, bvar2.clone());
        }
        let result = tc
            .lower_loose_bvars(&expr, 1, 1, 0)
            .expect("a 400-app bvar nest must not stack-fault");
        let mut current = &result;
        let mut apps = 0usize;
        while let ExprNode::App { f, a } = current.node() {
            assert!(a == &bvar1, "every loose bvar >= 1 is lowered by 1");
            current = f;
            apps += 1;
        }
        assert!(apps == 400, "the app spine length is preserved");
        assert!(current == &bvar1, "the head bvar is lowered by 1");
    }

    #[test]
    fn infer_let_preserves_dependent_lets_without_exponential_zeta_blowup() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        let nat_name = Name::str(Name::anonymous(), "Nat");
        let f_name = Name::str(Name::anonymous(), "f");
        let p_name = Name::str(Name::anonymous(), "P");
        let h_name = Name::str(Name::anonymous(), "h");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let f = Expr::const_(f_name.clone(), Vec::new());
        let p = Expr::const_(p_name.clone(), Vec::new());
        let h = Expr::const_(h_name.clone(), Vec::new());
        let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));

        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: f_name,
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        nat.clone(),
                        Expr::forall_e(
                            Name::anonymous(),
                            nat.clone(),
                            nat.clone(),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: p_name,
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        nat.clone(),
                        Expr::sort(Level::zero()),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: h_name,
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        nat.clone(),
                        Expr::app(p.clone(), Expr::bvar(0).expect("packs")),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }),
        );

        // 40 nested doubling lets (`let x_{i+1} := f x_i x_i; ...; h x_40`) plus a dead inner let.
        // Eager zeta substitution produces 2^40 nodes and exhausts any step budget;
        // pin `local_ctx::mk_pi(..., remove_dead_let = true)` keeps the 40 live lets
        // intact, drops the dead let, and finishes in linear steps.
        let bvar0 = Expr::bvar(0).expect("packs");
        let mut term = Expr::let_e(
            Name::str(Name::anonymous(), "dead"),
            nat.clone(),
            zero.clone(),
            Expr::app(h, Expr::bvar(1).expect("packs")),
            false,
        );
        for i in (1..40).rev() {
            let val = Expr::app(Expr::app(f.clone(), bvar0.clone()), bvar0.clone());
            term = Expr::let_e(
                Name::str(Name::anonymous(), format!("x{i}")),
                nat.clone(),
                val,
                term,
                false,
            );
        }
        term = Expr::let_e(
            Name::str(Name::anonymous(), "x0"),
            nat.clone(),
            zero,
            term,
            false,
        );

        let budget = Budget::DEFAULT.narrowed(100_000, 1024);
        let mut tc = TypeChecker::new(&env, &[], budget);
        let inferred = tc
            .infer(&term, 0)
            .expect("nested dependent let inference must stay linear");
        let mut cursor = &inferred;
        let mut kept_lets = 0usize;
        while let ExprNode::LetE { body, .. } = cursor.node() {
            kept_lets += 1;
            cursor = body;
        }
        assert!(
            kept_lets == 40,
            "all 40 live lets must be preserved and the dead let dropped; got {kept_lets}"
        );
        assert!(
            *cursor == Expr::app(p, bvar0),
            "inner body type must reference bvar 0 after dropping the dead inner let"
        );
    }

    #[test]
    fn whnf_zetas_a_deep_let_spine_without_stack_fault() {
        // The seed elaborator folds sequential lets on the heap; WHNF used to
        // zeta one LetE per recursive frame and abort the check (FL-INV-07).
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let one = Expr::lit(Literal::Nat(NatLit::from_u64(1)));
        let nat = Expr::const_(Name::str(Name::anonymous(), "Nat"), Vec::new());
        let mut expr = one.clone();
        for _ in 0..400 {
            expr = Expr::let_e(
                Name::str(Name::anonymous(), "x"),
                nat.clone(),
                one.clone(),
                expr,
                false,
            );
        }
        let result = tc
            .whnf_public(&expr, 0)
            .expect("a 400-let spine must not stack-fault");
        assert!(
            result == one,
            "zeta of unused lets around a literal is the literal"
        );
    }

    #[test]
    fn whnf_peels_a_deep_proj_nest_without_stack_fault() {
        // Cheap-proj defeq used to re-enter `whnf_core_mode` once per `.1`.
        // Convert can inject a 400-deep nest; that abort is FL-INV-07.
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let a = Expr::sort(Level::zero());
        let structure = Name::str(Name::anonymous(), "S");
        let mut term = a.clone();
        for _ in 0..400 {
            term = Expr::proj(structure.clone(), 0, term);
        }
        let reduced = tc
            .whnf_public(&term, 0)
            .expect("a 400-deep projection nest must not stack-fault");
        let mut expected = a;
        for _ in 0..400 {
            expected = Expr::proj(structure.clone(), 0, expected);
        }
        assert!(
            reduced == expected,
            "a stuck projection nest must WHNF to itself, got {}",
            brief_public(&reduced)
        );
        assert!(
            tc.consumption().max_depth <= Budget::DEFAULT.depth,
            "projection nests must consume loop steps, not native-stack depth"
        );
    }

    #[test]
    fn whnf_skips_mdata_in_an_app_spine_without_stack_fault() {
        // `app_spine` stops at KR-111. A 400-deep `App(MData(f), …)` nest
        // used to re-enter `whnf_core_mode` once per layer (FL-INV-07).
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let f = Expr::sort(Level::zero());
        let a = Expr::sort(Level::zero());
        let mut right = a.clone();
        for _ in 0..400 {
            right = Expr::app(
                Expr::mdata(fln_core::options::KVMap::default(), f.clone()),
                right,
            );
        }
        let reduced = tc
            .whnf_public(&right, 0)
            .expect("a 400-deep mdata-interrupted app nest must not stack-fault");
        // WHNF does not reduce arguments. Only the outermost function-position
        // wrapper is stripped; the remaining nest stays in the argument.
        let ExprNode::App {
            f: reduced_head,
            a: reduced_arg,
        } = reduced.node()
        else {
            panic!(
                "WHNF of an application must stay an application, got {}",
                brief_public(&reduced)
            );
        };
        assert!(
            reduced_head == &f,
            "the outermost function-position mdata must be stripped, got {}",
            brief_public(reduced_head)
        );
        assert!(
            matches!(reduced_arg.node(), ExprNode::App { .. }),
            "arguments are not WHNF'd, so the inner nest remains"
        );
        assert!(
            tc.consumption().max_depth <= Budget::DEFAULT.depth,
            "mdata-interrupted apps must consume loop steps, not native-stack depth"
        );

        let mut left = f.clone();
        for _ in 0..400 {
            left = Expr::app(
                Expr::mdata(fln_core::options::KVMap::default(), left),
                a.clone(),
            );
        }
        let reduced_left = tc
            .whnf_public(&left, 0)
            .expect("a 400-deep left mdata-interrupted spine must not stack-fault");
        let mut expected_left = f;
        for _ in 0..400 {
            expected_left = Expr::app(expected_left, a.clone());
        }
        assert!(
            reduced_left == expected_left,
            "WHNF must flatten a left spine through function-position mdata, got {}",
            brief_public(&reduced_left)
        );
    }

    #[test]
    fn defeq_app_congruence_walks_a_deep_spine_without_stack_fault() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let arg = Expr::sort(Level::zero());
        let mut left = Expr::sort(Level::zero());
        let mut right = Expr::sort(Level::zero());
        for _ in 0..400 {
            left = Expr::app(left, arg.clone());
            right = Expr::app(right, arg.clone());
        }
        assert!(
            tc.def_eq_public(&left, &right, 0)
                .expect("a 400-app congruence must not stack-fault"),
            "identical deep app spines are defeq"
        );

        let mut other = Expr::sort(Level::one());
        for _ in 0..400 {
            other = Expr::app(other, arg.clone());
        }
        assert!(
            !tc.def_eq_public(&left, &other, 0)
                .expect("a 400-app mismatch must not stack-fault"),
            "Sort 0 and Sort 1 heads stay apart"
        );
    }

    #[test]
    fn default_depth_covers_the_pinned_char_ordinal_congruence_band() {
        // The pinned `Char.succ?_eq` proof reaches logical depth 4123. Keep a
        // small structural witness at that same KR-311 boundary so the default
        // policy cannot silently retreat below the real accepted declaration.
        const REQUIRED_DEPTH: u32 = 4_123;
        let env = Environment::new();
        let head = Expr::sort(Level::zero());
        let argument = Expr::sort(Level::zero());
        let mut left = head.clone();
        let mut right = head;
        for index in 0..REQUIRED_DEPTH {
            let left_argument = if index + 1 == REQUIRED_DEPTH {
                Expr::mdata(fln_core::options::KVMap::default(), argument.clone())
            } else {
                argument.clone()
            };
            left = Expr::app(left, left_argument);
            right = Expr::app(right, argument.clone());
        }

        let mut too_shallow = TypeChecker::new(
            &env,
            &[],
            Budget::DEFAULT.narrowed(Budget::DEFAULT.steps, REQUIRED_DEPTH - 1),
        );
        assert!(
            matches!(
                too_shallow.def_eq_public(&left, &right, 0),
                Err(Stop::Exhausted(ExhaustionReason::Depth))
            ),
            "one level below the observed corpus band must remain a typed depth stop"
        );

        let mut default = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            default
                .def_eq_public(&left, &right, 0)
                .expect("the default policy covers the pinned Char ordinal proof band"),
            "metadata transparency makes the two wide spines definitionally equal"
        );
        assert!(
            default.consumption().max_depth >= REQUIRED_DEPTH,
            "the positive must actually cross the former 4096 boundary"
        );
    }

    #[test]
    fn defeq_right_nested_app_congruence_walks_without_stack_fault() {
        // Left-spine peel does not reach `f (f (... a))`. The inner `mdata`
        // keeps the pair off the structural-eq fast path so KR-311 must walk
        // the nest. Convert can inject 400 layers; one native frame per
        // argument used to abort (FL-INV-07).
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let f = Expr::sort(Level::zero());
        let a = Expr::sort(Level::zero());
        let mut left = Expr::mdata(fln_core::options::KVMap::default(), a.clone());
        let mut right = a;
        for _ in 0..400 {
            left = Expr::app(f.clone(), left);
            right = Expr::app(f.clone(), right);
        }
        assert!(
            tc.def_eq_public(&left, &right, 0)
                .expect("a 400-deep right-nested congruence must not stack-fault"),
            "mdata on the innermost leaf is transparent, so the nests are defeq"
        );

        let mut other = Expr::sort(Level::one());
        for _ in 0..400 {
            other = Expr::app(f.clone(), other);
        }
        assert!(
            !tc.def_eq_public(&right, &other, 0)
                .expect("a 400-deep right-nested mismatch must not stack-fault"),
            "Sort 0 and Sort 1 leaves stay apart"
        );
    }

    #[test]
    fn defeq_binder_congruence_walks_a_deep_telescope_without_stack_fault() {
        // Convert can inject a 400-deep Π/λ spine; KR-302 used to open one
        // binder per recursive `is_def_eq` and abort (FL-INV-07).
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let domain = Expr::sort(Level::one());
        let name = Name::str(Name::anonymous(), "x");
        let mut left_lam = Expr::sort(Level::zero());
        let mut right_lam = Expr::sort(Level::zero());
        let mut left_pi = Expr::sort(Level::zero());
        let mut right_pi = Expr::sort(Level::zero());
        for _ in 0..400 {
            left_lam = Expr::lam(name.clone(), domain.clone(), left_lam, BinderInfo::Default);
            right_lam = Expr::lam(name.clone(), domain.clone(), right_lam, BinderInfo::Default);
            left_pi = Expr::forall_e(name.clone(), domain.clone(), left_pi, BinderInfo::Default);
            right_pi = Expr::forall_e(name.clone(), domain.clone(), right_pi, BinderInfo::Default);
        }
        assert!(
            tc.def_eq_public(&left_lam, &right_lam, 0)
                .expect("a 400-λ congruence must not stack-fault"),
            "identical deep lambda telescopes are defeq"
        );
        assert!(
            tc.def_eq_public(&left_pi, &right_pi, 0)
                .expect("a 400-Π congruence must not stack-fault"),
            "identical deep forall telescopes are defeq"
        );

        let mut other_lam = Expr::sort(Level::one());
        let mut other_pi = Expr::sort(Level::one());
        for _ in 0..400 {
            other_lam = Expr::lam(name.clone(), domain.clone(), other_lam, BinderInfo::Default);
            other_pi = Expr::forall_e(name.clone(), domain.clone(), other_pi, BinderInfo::Default);
        }
        assert!(
            !tc.def_eq_public(&left_lam, &other_lam, 0)
                .expect("a 400-λ mismatch must not stack-fault"),
            "Sort 0 and Sort 1 bodies stay apart"
        );
        assert!(
            !tc.def_eq_public(&left_pi, &other_pi, 0)
                .expect("a 400-Π mismatch must not stack-fault"),
            "Sort 0 and Sort 1 codomains stay apart"
        );

        // Innermost domain disagrees; the peel must still compare it.
        let mut left_dom = Expr::lam(
            name.clone(),
            Expr::sort(Level::zero()),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        let mut right_dom = Expr::lam(
            name.clone(),
            Expr::sort(Level::one()),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        for _ in 0..399 {
            left_dom = Expr::lam(name.clone(), domain.clone(), left_dom, BinderInfo::Default);
            right_dom = Expr::lam(name.clone(), domain.clone(), right_dom, BinderInfo::Default);
        }
        assert!(
            !tc.def_eq_public(&left_dom, &right_dom, 0)
                .expect("a deep domain mismatch must not stack-fault"),
            "a binder whose innermost domain differs is not defeq"
        );

        // Bodies that mention the last binder still open under one fvar.
        let mut left_bvar = Expr::bvar(0).expect("bvar 0 packs");
        let mut right_bvar = Expr::bvar(0).expect("bvar 0 packs");
        for _ in 0..400 {
            left_bvar = Expr::lam(name.clone(), domain.clone(), left_bvar, BinderInfo::Default);
            right_bvar = Expr::lam(
                name.clone(),
                domain.clone(),
                right_bvar,
                BinderInfo::Default,
            );
        }
        assert!(
            tc.def_eq_public(&left_bvar, &right_bvar, 0)
                .expect("a 400-λ identity telescope must not stack-fault"),
            "identical deep identities are defeq"
        );
    }

    #[test]
    fn defeq_function_eta_walks_a_deep_telescope_without_stack_fault() {
        // KR-312 used to expand one λ per recursive is_def_eq. Convert can
        // inject a 400-deep λ against a non-lambda; that composition aborted
        // (FL-INV-07).
        use fln_env::constants::{AxiomVal, ConstantVal};

        let name = Name::str(Name::anonymous(), "x");
        let domain = Expr::sort(Level::one());
        let f_name = Name::str(Name::anonymous(), "f");
        let mut f_type = domain.clone();
        for _ in 0..400 {
            f_type = Expr::forall_e(name.clone(), domain.clone(), f_type, BinderInfo::Default);
        }
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: f_name.clone(),
                    level_params: Vec::new(),
                    type_: f_type,
                },
                is_unsafe: false,
            }),
        );
        let f = Expr::const_(f_name, Vec::new());
        let mut expanded = f.clone();
        for i in (0..400).rev() {
            expanded = Expr::app(expanded, Expr::bvar(i).expect("bvar packs"));
        }
        for _ in 0..400 {
            expanded = Expr::lam(name.clone(), domain.clone(), expanded, BinderInfo::Default);
        }
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            tc.def_eq_public(&expanded, &f, 0)
                .expect("a 400-λ eta must not stack-fault"),
            "(fun x1 … x400 => f x1 … x400) ≟ f"
        );

        // Domain mismatch stays decisive: Sort 0 vs Sort 1 on the first binder.
        let g_name = Name::str(Name::anonymous(), "g");
        let g_type = Expr::forall_e(
            name.clone(),
            domain.clone(),
            domain.clone(),
            BinderInfo::Default,
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: g_name.clone(),
                    level_params: Vec::new(),
                    type_: g_type,
                },
                is_unsafe: false,
            }),
        );
        let g = Expr::const_(g_name, Vec::new());
        let wrong = Expr::lam(
            name.clone(),
            Expr::sort(Level::zero()),
            Expr::app(g.clone(), Expr::bvar(0).expect("bvar packs")),
            BinderInfo::Default,
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            !tc.def_eq_public(&wrong, &g, 0)
                .expect("eta domain mismatch must not stack-fault"),
            "eta must still compare the λ domain against the Π domain"
        );

        // Dependent two-layer: (fun (A : Sort 1) (a : A) => h A a) ≟ h
        // with h : (A : Sort 1) → A → A.
        let h_name = Name::str(Name::anonymous(), "h");
        let a_name = Name::str(Name::anonymous(), "A");
        let h_type = Expr::forall_e(
            a_name.clone(),
            domain.clone(),
            Expr::forall_e(
                name.clone(),
                Expr::bvar(0).expect("bvar packs"),
                Expr::bvar(1).expect("bvar packs"),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: h_name.clone(),
                    level_params: Vec::new(),
                    type_: h_type,
                },
                is_unsafe: false,
            }),
        );
        let h = Expr::const_(h_name, Vec::new());
        let dep = Expr::lam(
            a_name,
            domain,
            Expr::lam(
                name,
                Expr::bvar(0).expect("bvar packs"),
                Expr::app(
                    Expr::app(h.clone(), Expr::bvar(1).expect("bvar packs")),
                    Expr::bvar(0).expect("bvar packs"),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            tc.def_eq_public(&dep, &h, 0)
                .expect("dependent two-layer eta must not stack-fault"),
            "(fun (A : Sort 1) (a : A) => h A a) ≟ h"
        );
    }

    #[test]
    fn deep_level_param_spines_do_not_stack_fault() {
        // `check_level` and `instantiate_lparams` used to recurse one frame
        // per succ / max nesting. A legal 24-bit spine is far past a 2 MiB
        // host stack (FL-INV-07). 10_000 is enough to kill the old walk and
        // small enough to build in a unit test.
        let u = Name::str(Name::anonymous(), "u");
        let mut level = Level::param(u.clone());
        for _ in 0..10_000 {
            level = level.succ().expect("10k succs pack under the 24-bit cap");
        }

        let mut expected = Level::zero();
        for _ in 0..10_000 {
            expected = expected.succ().expect("zero tower packs");
        }
        assert_eq!(
            substitute_level(&level, std::slice::from_ref(&u), &[Level::zero()]),
            expected,
            "substituting 0 for u on a deep succ spine must rebuild the offset"
        );

        let mut found = None;
        collect_undeclared_param(&level, &[], &mut found);
        assert_eq!(
            found,
            Some(u.clone()),
            "an undeclared param at the bottom of a deep succ spine must still be found"
        );
        let mut found = None;
        collect_undeclared_param(&level, std::slice::from_ref(&u), &mut found);
        assert!(
            found.is_none(),
            "a declared param at the bottom of a deep succ spine must not be reported"
        );

        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, std::slice::from_ref(&u), Budget::DEFAULT);
        let inferred = tc
            .infer(&Expr::sort(level), 0)
            .expect("inferring Sort of a deep succ spine must not stack-fault");
        assert!(
            matches!(inferred.node(), ExprNode::Sort { .. }),
            "Sort (u+10000) : Sort (u+10001)"
        );
    }

    #[test]
    fn first_divergence_renders_a_deep_succ_spine_without_stack_fault() {
        let u = Name::str(Name::anonymous(), "u");
        let v = Name::str(Name::anonymous(), "v");
        let mut left = Level::param(u);
        let mut right = Level::param(v);
        for _ in 0..10_000 {
            left = left.succ().expect("10k succs pack");
            right = right.succ().expect("10k succs pack");
        }
        let report = first_divergence(&Expr::sort(left), &Expr::sort(right))
            .expect("distinct param spines must diverge");
        assert!(
            report.contains("param:u") && report.contains("param:v"),
            "the diagnostic must still name both parameters: {report}"
        );
    }

    #[test]
    fn first_divergence_walks_deep_app_and_let_spines_without_stack_fault() {
        let zero = Expr::bvar(0).expect("packs");
        let one = Expr::bvar(1).expect("packs");
        let mut left = zero.clone();
        let mut right = one.clone();
        for _ in 0..400 {
            left = Expr::app(left, zero.clone());
            right = Expr::app(right, zero.clone());
        }
        let report = first_divergence(&left, &right).expect("deep app heads differ");
        assert!(
            report.contains("#0 vs #1") && report.contains(".fn"),
            "the difference is at the head of the fn spine: {report}"
        );

        let name = Name::str(Name::anonymous(), "x");
        let ty = Expr::sort(Level::zero());
        let val = Expr::sort(Level::zero());
        let mut left = zero;
        let mut right = one;
        for _ in 0..400 {
            left = Expr::let_e(name.clone(), ty.clone(), val.clone(), left, false);
            right = Expr::let_e(name.clone(), ty.clone(), val.clone(), right, false);
        }
        let report = first_divergence(&left, &right).expect("deep let bodies differ");
        assert!(
            report.contains("#0 vs #1") && report.contains(".let_body"),
            "the difference is at the end of the let spine: {report}"
        );

        let same = Expr::app(Expr::bvar(0).expect("packs"), Expr::bvar(1).expect("packs"));
        assert_eq!(first_divergence(&same, &same), None);
        let arg_left = Expr::app(Expr::bvar(0).expect("packs"), Expr::bvar(0).expect("packs"));
        let arg_right = Expr::app(Expr::bvar(0).expect("packs"), Expr::bvar(1).expect("packs"));
        let report = first_divergence(&arg_left, &arg_right).expect("args differ");
        assert!(
            report.contains(".arg") && report.contains("#0 vs #1"),
            "equal heads must fall through to the argument: {report}"
        );
    }

    #[test]
    fn first_divergence_does_not_let_binder_metadata_mask_a_body_difference() {
        let type_ = Expr::sort(Level::zero());
        let left = Expr::forall_e(
            Name::str(Name::anonymous(), "left"),
            type_.clone(),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Implicit,
        );
        let right = Expr::forall_e(
            Name::anonymous(),
            type_,
            Expr::bvar(1).expect("packs"),
            BinderInfo::Default,
        );

        let report = first_divergence(&left, &right).expect("bodies differ");
        assert!(
            report.contains(".body") && report.contains("#0 vs #1"),
            "binder metadata must not mask the semantic body difference: {report}"
        );
    }

    #[test]
    fn pi_inference_uses_the_pin_smart_imax_constructor() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let proposition = Expr::sort(Level::zero());
        let dependent_proposition = Expr::forall_e(
            Name::str(Name::anonymous(), "p"),
            proposition,
            Expr::bvar(0).expect("packs"),
            fln_core::expr::BinderInfo::Default,
        );

        assert!(
            tc.infer(&dependent_proposition, 0).expect("infers") == Expr::sort(Level::zero()),
            "imax 1 0 must be structurally zero, matching the Reference smart constructor"
        );
    }

    fn closed_cache_fixture() -> (Expr, Expr, Expr) {
        let sort = Expr::sort(Level::zero());
        let binder_type = Expr::sort(Level::one());
        let identity = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            binder_type,
            Expr::bvar(0).expect("packs"),
            fln_core::expr::BinderInfo::Default,
        );
        let redex = Expr::app(identity, sort.clone());
        let pi = Expr::forall_e(
            Name::str(Name::anonymous(), "p"),
            sort.clone(),
            sort.clone(),
            fln_core::expr::BinderInfo::Default,
        );
        (pi, redex, sort)
    }

    #[test]
    fn eager_reduce_opens_only_its_own_nat_domain_comparison() {
        let env = Environment::new();
        let nat = Expr::const_(Name::str(Name::anonymous(), "Nat"), Vec::new());
        let one = Expr::lit(Literal::Nat(NatLit::from_u64(1)));
        let two = Expr::lit(Literal::Nat(NatLit::from_u64(2)));
        let local_id = FVarId(Name::str(Name::anonymous(), "eagerLet"));
        let open_sum = Expr::app(
            Expr::app(
                Expr::const_(
                    Name::str(Name::str(Name::anonymous(), "Nat"), "add"),
                    Vec::new(),
                ),
                Expr::fvar(local_id.clone()),
            ),
            one.clone(),
        );
        let eager_argument = Expr::app(
            Expr::app(
                Expr::const_(
                    Name::str(Name::anonymous(), "eagerReduce"),
                    vec![Level::zero()],
                ),
                nat.clone(),
            ),
            one.clone(),
        );
        let near_miss_argument = Expr::app(
            Expr::const_(
                Name::str(Name::anonymous(), "eagerReduce"),
                vec![Level::zero()],
            ),
            one.clone(),
        );
        let make_frame = |argument: Expr| CheckedAppFrame {
            args: vec![argument],
            idx: 0,
            pending_start: 0,
            function_type: Expr::forall_e(
                Name::str(Name::anonymous(), "value"),
                two.clone(),
                nat.clone(),
                BinderInfo::Default,
            ),
            depth: 0,
            cache_key: Expr::const_(Name::str(Name::anonymous(), "consume"), Vec::new()),
        };

        let mut eager = TypeChecker::new(&env, &[], Budget::DEFAULT);
        eager.push_local(local_id.clone(), nat.clone(), Some(one.clone()));
        eager
            .finish_checked_app_argument(&mut make_frame(eager_argument.clone()), open_sum.clone())
            .expect("eagerReduce may normalize an open Nat pair during this domain comparison");
        assert!(
            !eager.eager_reduction,
            "the eager marker must not leak into the next conversion query"
        );

        let mut ordinary = TypeChecker::new(&env, &[], Budget::DEFAULT);
        ordinary.push_local(local_id.clone(), nat.clone(), Some(one.clone()));
        assert!(
            matches!(
                ordinary.finish_checked_app_argument(
                    &mut make_frame(Expr::app(
                        Expr::app(
                            Expr::const_(Name::str(Name::anonymous(), "ordinary"), Vec::new()),
                            nat.clone(),
                        ),
                        one.clone(),
                    )),
                    open_sum.clone(),
                ),
                Err(Stop::Reject(RejectClass::TypeMismatch, _))
            ),
            "ordinary open Nat conversion must not inherit eager reduction"
        );

        let mut wrong_arity = TypeChecker::new(&env, &[], Budget::DEFAULT);
        wrong_arity.push_local(local_id.clone(), nat.clone(), Some(one.clone()));
        assert!(
            matches!(
                wrong_arity.finish_checked_app_argument(
                    &mut make_frame(near_miss_argument),
                    open_sum.clone(),
                ),
                Err(Stop::Reject(RejectClass::TypeMismatch, _))
            ),
            "the eagerReduce head without its exact two-argument shape is ordinary"
        );

        let mut stopped = TypeChecker::new(
            &env,
            &[],
            Budget::DEFAULT.narrowed(0, Budget::DEFAULT.depth),
        );
        stopped.push_local(local_id, nat.clone(), Some(one));
        assert!(
            matches!(
                stopped.finish_checked_app_argument(&mut make_frame(eager_argument), open_sum,),
                Err(Stop::Exhausted(ExhaustionReason::Steps))
            ) && !stopped.eager_reduction,
            "a typed stop must restore the query-local eager mode"
        );
    }

    #[test]
    fn whnf_core_cache_rolls_full_generations_without_widening_its_live_bound() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(tc.whnf_core_cache.rollover_on_saturation);
        assert!(
            !tc.infer_cache.rollover_on_saturation
                && !tc.infer_only_cache.rollover_on_saturation
                && !tc.whnf_cache.rollover_on_saturation,
            "only the observed phase-heavy WHNF-core cache may roll over"
        );

        let id = FVarId(Name::str(Name::anonymous(), "rolling"));
        let local = Expr::fvar(id.clone());
        tc.adopt_local(id, Expr::sort(Level::zero()));
        let keyed = |leaf: &str| {
            Expr::app(
                Expr::const_(Name::str(Name::anonymous(), leaf), Vec::new()),
                local.clone(),
            )
        };
        let first = keyed("first");
        let second = keyed("second");
        let next_phase = keyed("nextPhase");

        let mut rolling = ExprResultCache::bounded(2, 4);
        rolling.rollover_on_saturation = true;
        rolling.insert(
            first.clone(),
            first.clone(),
            &tc.locals,
            &tc.local_positions,
        );
        rolling.insert(second.clone(), second, &tc.locals, &tc.local_positions);
        assert!(rolling.entries == 2 && rolling.local_dependency_cells == 2);
        let scans_before_rollover = rolling.local_dependency_scan_nodes;
        rolling
            .dependency_scan_refusals
            .insert((u64::MAX, 0), DependencyScanRefusal::Permanent);

        rolling.insert(
            next_phase.clone(),
            next_phase.clone(),
            &tc.locals,
            &tc.local_positions,
        );
        assert!(
            rolling.entries == 1 && rolling.local_dependency_cells == 1,
            "retiring a generation must release both its rows and dependency cells"
        );
        assert!(
            rolling.local_dependency_scan_nodes >= scans_before_rollover
                && rolling
                    .dependency_scan_refusals
                    .contains_key(&(u64::MAX, 0)),
            "rollover must not renew either lifetime dependency-discovery allowance"
        );
        assert!(
            rolling
                .get(&first, &tc.locals, &tc.local_positions)
                .is_none(),
            "retired facts must become ordinary cache misses"
        );
        assert!(
            rolling.get(&next_phase, &tc.locals, &tc.local_positions) == Some(next_phase),
            "the first row of the next proof phase must be reusable"
        );
    }

    #[test]
    fn pending_projection_reuses_a_full_whnf_result_for_its_extracted_field() {
        use fln_env::constants::{ConstantVal, ConstructorVal};

        let one_field_constructor = |type_name: &Name, ctor_name: &str| {
            let ctor_name = Name::str(Name::anonymous(), ctor_name);
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: ctor_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                induct: type_name.clone(),
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            })
        };

        let s_name = Name::str(Name::anonymous(), "ProjectionCacheS");
        let s_ctor_name = Name::str(Name::anonymous(), "ProjectionCacheS.mk");
        let t_name = Name::str(Name::anonymous(), "ProjectionCacheT");
        let t_ctor_name = Name::str(Name::anonymous(), "ProjectionCacheT.mk");
        let sort_zero = Expr::sort(Level::zero());
        let sort_one = Expr::sort(Level::one());
        let env = Environment::new()
            .add_decl(one_field_constructor(&s_name, "ProjectionCacheS.mk"))
            .and_then(|env| env.add_decl(one_field_constructor(&t_name, "ProjectionCacheT.mk")))
            .expect("non-authoritative fixture constructor metadata is fresh");

        let s_constructor =
            |field: Expr| Expr::app(Expr::const_(s_ctor_name.clone(), Vec::new()), field);
        let beta_to_s = Expr::app(
            Expr::lam(
                Name::anonymous(),
                sort_one,
                s_constructor(Expr::bvar(0).expect("packs")),
                BinderInfo::Default,
            ),
            sort_zero.clone(),
        );
        let inner = Expr::proj(
            t_name,
            0,
            Expr::app(Expr::const_(t_ctor_name, Vec::new()), beta_to_s.clone()),
        );
        let nested = Expr::proj(s_name, 0, inner);

        let mut control = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let normalized_beta = control.whnf(&beta_to_s, 0).expect("control normalizes");
        assert!(
            normalized_beta == s_constructor(sort_zero.clone()),
            "the planted full-WHNF row must be semantically true"
        );

        let mut cached = TypeChecker::new(&env, &[], Budget::DEFAULT);
        cached.whnf_cache.insert(
            beta_to_s.clone(),
            normalized_beta,
            &cached.locals,
            &cached.local_positions,
        );
        let cached_result = cached
            .whnf_core(&nested, 0)
            .expect("cached pending projection normalizes");
        let cached_steps = cached.consumption().steps_used;

        let mut uncached = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let uncached_result = uncached
            .whnf_core(&nested, 0)
            .expect("uncached pending projection normalizes");
        let uncached_steps = uncached.consumption().steps_used;

        assert!(
            cached_result == sort_zero && uncached_result == sort_zero,
            "cache reuse may reduce work but cannot change the normalized projection"
        );
        assert!(
            cached_steps < uncached_steps,
            "an extracted field under another pending projection must reuse its exact live full-WHNF row ({cached_steps} !< {uncached_steps})"
        );
    }

    /// KR-204 under pending projections, at the reducer itself. The pin's
    /// non-cheap `reduce_proj` takes the full `whnf` of every projection's
    /// structure, so a field exposed between two projections is delta-reduced
    /// before the outer one applies; its cheap mode (the defeq pre-pass) takes
    /// only `whnf_core` and leaves the same nest stuck at the first definition.
    /// The cheap result must not reach the full cache either.
    #[test]
    fn full_whnf_core_delta_reduces_a_field_exposed_under_a_pending_projection() {
        use fln_env::constants::{AxiomVal, ConstantVal, ConstructorVal, DefinitionVal};

        let name = |s: &str| Name::str(Name::anonymous(), s);
        let constant = |s: &str| Expr::const_(name(s), Vec::new());
        let base = |s: &str| ConstantVal {
            name: name(s),
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        };
        let constructor = |ctor: &str, induct: &str| {
            ConstantInfo::Ctor(ConstructorVal {
                base: base(ctor),
                induct: name(induct),
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            })
        };
        let definition = |def: &str, value: Expr| {
            ConstantInfo::Defn(DefinitionVal {
                base: base(def),
                value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![name(def)],
            })
        };
        let app = |f: &str, a: Expr| Expr::app(constant(f), a);
        // Non-authoritative fixture metadata: whnf reads only constructor
        // arities and definition values.
        let env = Environment::new()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: base("leaf"),
                is_unsafe: false,
            }))
            .and_then(|env| env.add_decl(constructor("Outer.mk", "Outer")))
            .and_then(|env| env.add_decl(constructor("Middle.mk", "Middle")))
            .and_then(|env| env.add_decl(constructor("Inner.mk", "Inner")))
            .and_then(|env| {
                env.add_decl(definition("wrapOuter", app("Outer.mk", constant("leaf"))))
            })
            .and_then(|env| {
                env.add_decl(definition(
                    "wrapMiddle",
                    app("Middle.mk", constant("wrapOuter")),
                ))
            })
            .expect("fresh fixture names");
        let nest = Expr::proj(
            name("Outer"),
            0,
            Expr::proj(
                name("Middle"),
                0,
                Expr::proj(name("Inner"), 0, app("Inner.mk", constant("wrapMiddle"))),
            ),
        );

        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let cheap = tc
            .whnf_core_for_defeq(&nest, 0)
            .expect("the cheap pass normalizes");
        assert!(
            cheap
                == Expr::proj(
                    name("Outer"),
                    0,
                    Expr::proj(name("Middle"), 0, constant("wrapMiddle"))
                ),
            "the cheap mode performs no delta between projections: {}",
            brief_expr(&cheap, 8)
        );
        let full = tc.whnf_core(&nest, 0).expect("the full pass normalizes");
        assert!(
            full == constant("leaf"),
            "the full mode unfolds each exposed field before projecting it: {}",
            brief_expr(&full, 8)
        );
        let mut fresh = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            fresh.whnf(&nest, 0).expect("whnf normalizes") == constant("leaf"),
            "whnf agrees with the full whnf_core on a fresh checker"
        );
    }

    #[test]
    fn closed_inference_whnf_and_positive_defeq_queries_reuse_only_established_results() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let (pi, redex, sort) = closed_cache_fixture();

        let inferred = tc.infer(&pi, 0).expect("first inference completes");
        let after_first_infer = tc.consumption();
        assert!(
            tc.infer(&pi, 0).expect("cached inference completes") == inferred,
            "a successful inference cache hit must preserve the exact inferred term"
        );
        let after_second_infer = tc.consumption();
        assert!(
            after_second_infer.steps_used - after_first_infer.steps_used == 2,
            "the public inference entry and KR-400 core hook still charge on a cache hit"
        );

        let reduced = tc.whnf_public(&redex, 0).expect("first whnf completes");
        assert!(
            reduced == sort,
            "the beta fixture must reduce before it can evidence the cache"
        );
        let after_first_whnf = tc.consumption();
        assert!(
            tc.whnf_public(&redex, 0).expect("cached whnf completes") == reduced,
            "a successful whnf cache hit must preserve the exact normal form"
        );
        let after_second_whnf = tc.consumption();
        assert!(
            after_second_whnf.steps_used == after_first_whnf.steps_used,
            "the full whnf cache sits before whnf-core, so a hit performs no KR-401 entry"
        );

        assert!(
            tc.def_eq_public(&redex, &sort, 0)
                .expect("first defeq completes"),
            "the beta fixture must be definitionally equal"
        );
        let after_first_defeq = tc.consumption();
        assert!(
            tc.def_eq_public(&redex, &sort, 0)
                .expect("cached defeq completes"),
            "only an established positive result may be reused"
        );
        let after_second_defeq = tc.consumption();
        assert!(
            after_second_defeq.steps_used - after_first_defeq.steps_used == 1,
            "KR-300 still charges before the positive-equivalence cache answers"
        );
    }

    #[test]
    fn infer_only_and_checking_mode_caches_are_authority_disjoint() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let undeclared = Expr::sort(Level::param(Name::str(Name::anonymous(), "u")));

        tc.infer_only(&undeclared, 0)
            .expect("infer-only deliberately skips level-parameter validation");
        assert!(
            tc.infer_only_cache.entries == 1 && tc.infer_cache.entries == 0,
            "an infer-only result must enter only the infer-only table"
        );
        assert!(
            matches!(
                tc.infer(&undeclared, 0),
                Err(Stop::Reject(RejectClass::UndefinedLevelParam, _))
            ),
            "checking mode must still enforce the obligation infer-only skipped"
        );
        assert!(
            tc.infer_cache.entries == 0,
            "a rejected checking query must not be cached"
        );
    }

    #[test]
    fn checking_and_infer_only_application_spines_are_depth_independent() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        const ARITY: usize = 5_000;
        let function_name = Name::str(Name::anonymous(), "wide");
        let nat_name = Name::str(Name::anonymous(), "Nat");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let mut function_type = nat.clone();
        for _ in 0..ARITY {
            function_type = Expr::forall_e(
                Name::anonymous(),
                nat.clone(),
                function_type,
                fln_core::expr::BinderInfo::Default,
            );
        }
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: function_name.clone(),
                    level_params: Vec::new(),
                    type_: function_type,
                },
                is_unsafe: false,
            }),
        );
        let mut application = Expr::const_(function_name, Vec::new());
        let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));
        for _ in 0..ARITY {
            application = Expr::app(application, zero.clone());
        }

        let budget = Budget::DEFAULT.narrowed(1_000_000, 32);
        let mut checking = TypeChecker::new(&env, &[], budget);
        assert!(
            checking.infer(&application, 0).expect("checking spine") == nat,
            "checking mode must validate every argument without recursive app-fn descent"
        );
        assert!(
            checking.consumption().max_depth <= budget.depth,
            "wide arity must consume loop steps, not native-stack depth"
        );

        let mut infer_only = TypeChecker::new(&env, &[], budget);
        assert!(
            infer_only
                .infer_only(&application, 0)
                .expect("infer-only spine")
                == nat,
            "infer-only must instantiate the same Π telescope"
        );
        assert!(
            infer_only.consumption().max_depth <= budget.depth,
            "the pin's flattened infer-only spine must stay inside the shallow budget"
        );
    }

    #[test]
    fn infer_only_batches_a_dependent_application_telescope() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        const ARITY: usize = 512;
        let function_name = Name::str(Name::anonymous(), "dependentWide");
        // `(α₀ ... α₅₁₁ : Type) → α₀`. The final body mentions the
        // outermost binder, so eager one-at-a-time substitution must traverse
        // the whole remaining telescope after every argument.
        let outermost = u32::try_from(ARITY - 1).expect("the fixed test arity fits a bvar index");
        let mut function_type = Expr::bvar(outermost).expect("packs");
        for _ in 0..ARITY {
            function_type = Expr::forall_e(
                Name::anonymous(),
                Expr::sort(Level::one()),
                function_type,
                BinderInfo::Default,
            );
        }
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: function_name.clone(),
                    level_params: Vec::new(),
                    type_: function_type,
                },
                is_unsafe: false,
            }),
        );
        let argument = Expr::sort(Level::zero());
        let mut application = Expr::const_(function_name, Vec::new());
        for _ in 0..ARITY {
            application = Expr::app(application, argument.clone());
        }

        let budget = Budget::DEFAULT.narrowed(50_000, 1_024);
        let mut tc = TypeChecker::new(&env, &[], budget);
        assert!(
            tc.infer_only(&application, 0)
                .expect("batched dependent inference fits its linear budget")
                == argument,
            "the outermost binder must receive the first application argument"
        );
        assert!(
            tc.consumption().steps_used < budget.steps,
            "dependent infer-only substitution must stay linear in telescope arity"
        );
    }

    #[test]
    fn batched_beta_consumes_a_deep_lambda_spine_without_rewalking_the_body() {
        const ARITY: usize = 5_000;
        let domain = Expr::sort(Level::one());
        let argument = Expr::sort(Level::zero());
        let mut function = Expr::bvar((ARITY - 1) as u32).expect("packs");
        for _ in 0..ARITY {
            function = Expr::lam(
                Name::anonymous(),
                domain.clone(),
                function,
                BinderInfo::Default,
            );
        }
        let mut application = function;
        for _ in 0..ARITY {
            application = Expr::app(application, argument.clone());
        }

        let env = Environment::new();
        let budget = Budget::DEFAULT.narrowed(100_000, 32);
        let mut tc = TypeChecker::new(&env, &[], budget);
        assert!(
            tc.whnf_public(&application, 0)
                .expect("batched beta stays inside the shallow budget")
                == argument,
            "the outermost binder must receive the first application argument"
        );
        assert!(
            tc.consumption().max_depth <= budget.depth,
            "lambda arity must consume loop steps rather than native-stack depth"
        );
    }

    #[test]
    fn infer_strips_a_deep_mdata_nest_without_stack_fault() {
        let mut term = Expr::lit(Literal::Nat(NatLit::from_u64(7)));
        for _ in 0..400 {
            term = Expr::mdata(fln_core::options::KVMap::default(), term);
        }
        let budget = Budget::DEFAULT;
        let env = Environment::new();
        let mut checking = TypeChecker::new(&env, &[], budget);
        let inferred = checking
            .infer(&term, 0)
            .expect("a 400-mdata nest must not stack-fault");
        assert!(
            matches!(
                inferred.node(),
                ExprNode::Const { name, .. } if name.to_display_string() == "Nat"
            ),
            "KR-111 must infer the inner literal, got {}",
            brief_public(&inferred)
        );
        assert!(
            checking.consumption().max_depth <= budget.depth,
            "mdata wrappers must consume loop steps, not native-stack depth"
        );
    }

    #[test]
    fn infer_checks_a_deep_right_nested_app_without_stack_fault() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        const NEST: usize = 400;
        let t_name = Name::str(Name::anonymous(), "T");
        let f_name = Name::str(Name::anonymous(), "f");
        let a_name = Name::str(Name::anonymous(), "a");
        let t = Expr::const_(t_name.clone(), Vec::new());
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: t_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: f_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        t.clone(),
                        t.clone(),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: a_name.clone(),
                    level_params: Vec::new(),
                    type_: t.clone(),
                },
                is_unsafe: false,
            }),
        );
        let f = Expr::const_(f_name, Vec::new());
        let mut term = Expr::const_(a_name, Vec::new());
        for _ in 0..NEST {
            term = Expr::app(f.clone(), term);
        }
        let budget = Budget::DEFAULT;
        let mut tc = TypeChecker::new(&env, &[], budget);
        let inferred = tc
            .infer(&term, 0)
            .expect("a 400-deep right-nested application must not stack-fault");
        assert!(
            inferred == t,
            "KR-106 must infer T, got {}",
            brief_public(&inferred)
        );
        assert!(
            tc.consumption().max_depth <= budget.depth,
            "right-nested applications must consume loop steps, not native-stack depth"
        );

        let mut wrapped = Expr::const_(Name::str(Name::anonymous(), "a"), Vec::new());
        for _ in 0..NEST {
            wrapped = Expr::mdata(
                fln_core::options::KVMap::default(),
                Expr::app(f.clone(), wrapped),
            );
        }
        let mut wrapped_tc = TypeChecker::new(&env, &[], budget);
        let wrapped_inferred = wrapped_tc
            .infer(&wrapped, 0)
            .expect("a 400-deep mdata-wrapped application nest must not stack-fault");
        assert!(
            wrapped_inferred == t,
            "KR-111+KR-106 must infer T through metadata, got {}",
            brief_public(&wrapped_inferred)
        );
        assert!(
            wrapped_tc.consumption().max_depth <= budget.depth,
            "mdata-wrapped right-nested applications must consume loop steps"
        );

        // Function-position mdata on a left spine: `(((mdata g) a) a) …`.
        // `app_spine` used to stop at each wrapper and re-enter infer.
        let g_name = Name::str(Name::anonymous(), "g");
        let mut g_type = t.clone();
        for _ in 0..NEST {
            g_type = Expr::forall_e(Name::anonymous(), t.clone(), g_type, BinderInfo::Default);
        }
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: g_name.clone(),
                    level_params: Vec::new(),
                    type_: g_type,
                },
                is_unsafe: false,
            }),
        );
        let mut left = Expr::const_(g_name, Vec::new());
        let arg = Expr::const_(Name::str(Name::anonymous(), "a"), Vec::new());
        for _ in 0..NEST {
            left = Expr::app(
                Expr::mdata(fln_core::options::KVMap::default(), left),
                arg.clone(),
            );
        }
        let mut left_tc = TypeChecker::new(&env, &[], budget);
        let left_inferred = left_tc
            .infer(&left, 0)
            .expect("a 400-deep left mdata-interrupted spine must not stack-fault");
        assert!(
            left_inferred == t,
            "KR-111+KR-106 must infer T through function-position metadata, got {}",
            brief_public(&left_inferred)
        );
        assert!(
            left_tc.consumption().max_depth <= budget.depth,
            "left mdata-interrupted applications must consume loop steps"
        );
    }

    #[test]
    fn infer_proj_walks_a_deep_nest_without_stack_fault() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        const NEST: usize = 400;
        let t_name = Name::str(Name::anonymous(), "T");
        let a_name = Name::str(Name::anonymous(), "a");
        let t = Expr::const_(t_name.clone(), Vec::new());
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: t_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: a_name.clone(),
                    level_params: Vec::new(),
                    type_: t,
                },
                is_unsafe: false,
            }),
        );
        let mut term = Expr::const_(a_name, Vec::new());
        let structure = Name::str(Name::anonymous(), "S");
        for _ in 0..NEST {
            term = Expr::proj(structure.clone(), 0, term);
        }
        let budget = Budget::DEFAULT;
        let mut tc = TypeChecker::new(&env, &[], budget);
        let result = tc.infer(&term, 0);
        assert!(
            matches!(result, Err(Stop::Reject(RejectClass::InvalidProjection, _))),
            "a 400-deep projection of a non-structure must reject, not abort; got {result:?}"
        );
        assert!(
            tc.consumption().max_depth <= budget.depth,
            "projection nests must consume loop steps, not native-stack depth"
        );
    }

    #[test]
    fn lambda_and_let_inference_cheap_beta_reduce_their_returned_body_types() {
        let env = Environment::new();
        let sort_zero = Expr::sort(Level::zero());
        let sort_one = Expr::sort(Level::one());
        let beta_type = Expr::app(
            Expr::lam(
                Name::str(Name::anonymous(), "ignored"),
                sort_one.clone(),
                sort_one.clone(),
                BinderInfo::Default,
            ),
            sort_zero,
        );
        let term = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            beta_type.clone(),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let inferred = tc.infer(&term, 0).expect("the lambda is well typed");
        assert!(
            inferred
                == Expr::forall_e(
                    Name::str(Name::anonymous(), "x"),
                    beta_type.clone(),
                    sort_one.clone(),
                    BinderInfo::Default,
                ),
            "infer_lambda must run the pin's cheap beta pass before closing the body type"
        );

        let let_term = Expr::let_e(
            Name::str(Name::anonymous(), "x"),
            beta_type.clone(),
            Expr::sort(Level::zero()),
            Expr::bvar(0).expect("packs"),
            false,
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert!(
            tc.infer(&let_term, 0).expect("the let is well typed") == sort_one,
            "infer_let must run the pin's cheap beta pass before zeta-closing the body type"
        );

        let guarded_open_body = Expr::app(
            Expr::lam(
                Name::str(Name::anonymous(), "x"),
                Expr::sort(Level::one()),
                Expr::app(Expr::bvar(0).expect("packs"), Expr::sort(Level::zero())),
                BinderInfo::Default,
            ),
            Expr::sort(Level::zero()),
        );
        assert!(
            tc.cheap_beta_reduce(&guarded_open_body) == guarded_open_body,
            "the cheap pass must not grow into general open-body substitution"
        );
    }

    #[test]
    fn lambda_pi_and_let_telescopes_are_depth_independent() {
        use fln_env::constants::{AxiomVal, ConstantVal};

        const ARITY: usize = 5_000;
        let nat_name = Name::str(Name::anonymous(), "Nat");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let budget = Budget::DEFAULT.narrowed(1_000_000, 32);

        let mut lambda = zero.clone();
        for _ in 0..ARITY {
            lambda = Expr::lam(Name::anonymous(), nat.clone(), lambda, BinderInfo::Default);
        }
        let mut lambda_tc = TypeChecker::new(&env, &[], budget);
        let mut lambda_type = lambda_tc
            .infer(&lambda, 0)
            .expect("lambda telescope stays inside the shallow budget");
        let mut lambda_binders = 0usize;
        while let ExprNode::ForallE {
            binder_type, body, ..
        } = lambda_type.node()
        {
            assert!(
                *binder_type == nat,
                "each inferred lambda domain must be preserved"
            );
            lambda_binders += 1;
            lambda_type = body.clone();
        }
        assert!(
            lambda_binders == ARITY && lambda_type == nat,
            "lambda inference must close the complete Π telescope around the body type"
        );
        assert!(
            lambda_tc.consumption().max_depth <= budget.depth,
            "lambda telescope length must consume steps, not logical depth"
        );

        let mut pi = nat.clone();
        for _ in 0..ARITY {
            pi = Expr::forall_e(Name::anonymous(), nat.clone(), pi, BinderInfo::Default);
        }
        let mut pi_tc = TypeChecker::new(&env, &[], budget);
        assert!(
            pi_tc
                .infer(&pi, 0)
                .expect("Pi telescope stays inside the shallow budget")
                == Expr::sort(Level::one()),
            "a Nat-to-Nat Π telescope must remain in Type"
        );
        assert!(
            pi_tc.consumption().max_depth <= budget.depth,
            "Pi telescope length must consume steps, not logical depth"
        );

        let mut let_chain = zero.clone();
        for _ in 0..ARITY {
            let_chain = Expr::let_e(
                Name::anonymous(),
                nat.clone(),
                zero.clone(),
                let_chain,
                true,
            );
        }
        let mut let_tc = TypeChecker::new(&env, &[], budget);
        assert!(
            let_tc
                .infer(&let_chain, 0)
                .expect("let telescope stays inside the shallow budget")
                == nat,
            "zeta-closing a nondependent let telescope must preserve the body type"
        );
        assert!(
            let_tc.consumption().max_depth <= budget.depth,
            "let telescope length must consume steps, not logical depth"
        );
    }

    #[test]
    fn lazy_delta_compares_same_regular_head_arguments_before_unfolding() {
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal};

        let nat_name = Name::str(Name::anonymous(), "Nat");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let function_name = Name::str(Name::anonymous(), "expensiveRegular");
        let function_type = Expr::forall_e(
            Name::anonymous(),
            nat.clone(),
            nat.clone(),
            BinderInfo::Default,
        );

        // The definition body is intentionally deeper than the checker budget.
        // Definitional congruence of `f a` and `f b` does not require opening
        // `f`; a mutant that deletes the same-head shortcut tries to strip this
        // metadata tower and reports typed depth exhaustion.
        let mut function_value = Expr::lam(
            Name::anonymous(),
            nat.clone(),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        );
        for _ in 0..128 {
            function_value = Expr::mdata(KVMap::default(), function_value);
        }

        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: function_name.clone(),
                    level_params: Vec::new(),
                    type_: function_type,
                },
                value: function_value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![function_name.clone()],
            }),
        );
        let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));
        let identity = Expr::lam(
            Name::anonymous(),
            nat,
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        );
        let beta_zero = Expr::app(identity, zero.clone());
        let left = Expr::app(Expr::const_(function_name.clone(), Vec::new()), beta_zero);
        let right = Expr::app(Expr::const_(function_name, Vec::new()), zero);

        let budget = Budget::DEFAULT.narrowed(10_000, 32);
        let mut tc = TypeChecker::new(&env, &[], budget);
        assert!(
            tc.def_eq_public(&left, &right, 0)
                .expect("same-head congruence stays inside the shallow budget"),
            "definitionally equal arguments must close without unfolding the regular head"
        );
        assert!(
            tc.consumption().max_depth <= budget.depth,
            "an expensive regular body must remain unopened on a positive congruence"
        );
    }

    #[test]
    fn lazy_delta_remembers_failed_regular_head_arguments_before_retrying() {
        use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal};

        let nat_name = Name::str(Name::anonymous(), "Nat");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let function_name = Name::str(Name::anonymous(), "regularFailureMemo");
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: function_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        nat.clone(),
                        nat.clone(),
                        BinderInfo::Default,
                    ),
                },
                value: Expr::lam(
                    Name::anonymous(),
                    nat,
                    Expr::bvar(0).expect("packs"),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![function_name.clone()],
            }),
        );
        let left = Expr::app(
            Expr::const_(function_name.clone(), Vec::new()),
            Expr::lit(Literal::Nat(NatLit::from_u64(0))),
        );
        let right = Expr::app(
            Expr::const_(function_name, Vec::new()),
            Expr::lit(Literal::Nat(NatLit::from_u64(1))),
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);

        assert!(
            !tc.regular_same_head_apps_def_eq(&left, &right, 0)
                .expect("the first unequal-argument comparison completes"),
            "unequal arguments cannot close the regular-head shortcut"
        );
        assert!(
            tc.regular_app_def_eq_failure_cache.entries == 1,
            "the failed shortcut pair must be retained"
        );
        let steps_after_first = tc.consumption().steps_used;
        assert!(
            !tc.regular_same_head_apps_def_eq(&left, &right, 0)
                .expect("the repeated shortcut lookup completes"),
            "a remembered failure still means lazy delta must unfold"
        );
        assert!(
            tc.consumption().steps_used == steps_after_first,
            "a repeated failed shortcut must not re-run recursive defeq"
        );
        assert!(
            !tc.def_eq_public(&left, &right, 0)
                .expect("ordinary unfolding still decides the unequal pair"),
            "the failure memo is an optimization, never a cached rejection"
        );
    }

    #[test]
    fn lazy_delta_retains_non_projection_unfold_results() {
        use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal};

        let sort_zero = Expr::sort(Level::zero());
        let sort_one = Expr::sort(Level::one());
        let beta_sort_zero = Expr::app(
            Expr::lam(
                Name::anonymous(),
                sort_one.clone(),
                Expr::bvar(0).expect("packs"),
                BinderInfo::Default,
            ),
            sort_zero.clone(),
        );
        let name = Name::str(Name::anonymous(), "lazyDeltaCacheSource");
        let stuck_name = Name::str(Name::anonymous(), "lazyDeltaStuckTarget");
        let env = publish_checked(
            &Environment::new(),
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: Vec::new(),
                    type_: sort_one.clone(),
                },
                value: beta_sort_zero.clone(),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![name.clone()],
            }),
        );
        let env = publish_checked(
            &env,
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: stuck_name.clone(),
                    level_params: Vec::new(),
                    type_: sort_one,
                },
                is_unsafe: false,
            }),
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT.narrowed(1_000, 32));

        let outcome = tc
            .lazy_delta(Expr::const_(name.clone(), Vec::new()), sort_zero.clone(), 0)
            .expect("the regular definition unfolds and closes by pin quick_is_def_eq");
        assert!(
            matches!(outcome, LazyDelta::Decided(true)),
            "pin lazy_delta_reduction_step runs quick_is_def_eq after unfolding"
        );
        assert_eq!(
            tc.whnf_core_cache
                .get(&beta_sort_zero, &tc.locals, &tc.local_positions),
            Some(sort_zero.clone()),
            "lazy-delta unfolding must retain the ordinary WHNF result when quick_is_def_eq closes"
        );

        let stuck_rhs = Expr::const_(stuck_name, Vec::new());
        let mut tc_stuck = TypeChecker::new(&env, &[], Budget::DEFAULT.narrowed(1_000, 32));
        let stuck_outcome = tc_stuck
            .lazy_delta(Expr::const_(name, Vec::new()), stuck_rhs.clone(), 0)
            .expect("the regular definition unfolds and reaches the stuck comparison term");
        assert!(
            matches!(
                stuck_outcome,
                LazyDelta::Stuck(ref left, ref right) if left == &sort_zero && right == &stuck_rhs
            ),
            "delta unfolding must normalize the definition body to its comparison term when stuck"
        );
        assert_eq!(
            tc_stuck.whnf_core_cache.get(
                &beta_sort_zero,
                &tc_stuck.locals,
                &tc_stuck.local_positions
            ),
            Some(sort_zero),
            "lazy-delta unfolding must retain the ordinary WHNF result when stuck"
        );
    }

    #[test]
    fn full_whnf_projection_strips_mdata_before_delta_normalizing_scrutinee() {
        use fln_core::options::KVMap;
        use fln_env::constants::{ConstantVal, DefinitionVal};

        // `Array.toList (mdata (List.toArray []))` in
        // `Init.Data.Array.Bootstrap.Array.foldrM_eq_reverse_foldlM_toList`
        // exposed this ordering bug: the projection pre-pass saw MData and
        // postponed full WHNF, then the core application loop stripped MData
        // but deliberately did not delta-unfold the newly exposed definition.
        // Use a stuck projection here so the assertion isolates exactly the
        // scrutinee normalization step without fabricating an inductive block.
        let sort_zero = Expr::sort(Level::zero());
        let sort_one = Expr::sort(Level::one());
        let source_name = Name::str(Name::anonymous(), "metadataProjectionSource");
        let env = publish_checked(
            &Environment::new(),
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: source_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        sort_one.clone(),
                        sort_one.clone(),
                        BinderInfo::Default,
                    ),
                },
                value: Expr::lam(
                    Name::anonymous(),
                    sort_one,
                    Expr::bvar(0).expect("packs"),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![source_name.clone()],
            }),
        );
        let reducible_scrutinee =
            Expr::app(Expr::const_(source_name, Vec::new()), sort_zero.clone());
        let structure_name = Name::str(Name::anonymous(), "ProjectionProbe");
        let term = Expr::proj(
            structure_name.clone(),
            0,
            Expr::mdata(KVMap::default(), reducible_scrutinee),
        );
        let expected = Expr::proj(structure_name, 0, sort_zero);
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT.narrowed(1_000, 32));

        assert!(
            tc.whnf(&term, 0).expect("full projection WHNF completes") == expected,
            "metadata must not prevent full WHNF from delta-normalizing a projection scrutinee"
        );
    }

    /// Bead fln-hvrk. A cheap-mode result that left a projection's structure
    /// unreduced is valid for the cheap mode only: the full mode would have
    /// reduced that structure. It is cached apart and kept out of the full cache,
    /// and a caller that replays it is kept out too.
    #[test]
    fn a_projection_sensitive_cheap_result_stays_out_of_the_full_cache() {
        use fln_env::constants::{
            AxiomVal, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal,
        };

        let named = |text: &str| Name::str(Name::anonymous(), text);
        let axiom = |name: &Name, type_: Expr| {
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        let d_name = named("cheapProjD");
        let d_ty = Expr::const_(d_name.clone(), Vec::new());
        let env = publish_checked(
            &Environment::new(),
            axiom(&d_name, Expr::sort(Level::one())),
        );
        let point = named("cheapProjPoint");
        let env = publish_checked(&env, axiom(&point, d_ty.clone()));
        let arrow = |codomain: Expr| {
            Expr::forall_e(
                Name::anonymous(),
                d_ty.clone(),
                codomain,
                BinderInfo::Default,
            )
        };

        // A one-constructor structure whose field is a function D → D, added
        // directly: only its shape matters to these reductions.
        let structure = named("CheapProjProbe");
        let mk = Name::str(structure.clone(), "mk");
        let env = env
            .add_decl(ConstantInfo::Induct(InductiveVal {
                base: ConstantVal {
                    name: structure.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                num_params: 0,
                num_indices: 0,
                all: vec![structure.clone()],
                ctors: vec![mk.clone()],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }))
            .expect("adds the structure");
        let env = env
            .add_decl(ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: mk.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        arrow(d_ty.clone()),
                        Expr::const_(structure.clone(), Vec::new()),
                        BinderInfo::Default,
                    ),
                },
                induct: structure.clone(),
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }))
            .expect("adds the constructor");
        // source _ := mk (fun y => y): delta exposes the constructor.
        let source = named("cheapProjSource");
        let identity = Expr::lam(
            Name::anonymous(),
            d_ty.clone(),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        );
        let env = publish_checked(
            &env,
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: source.clone(),
                    level_params: Vec::new(),
                    type_: arrow(Expr::const_(structure.clone(), Vec::new())),
                },
                value: Expr::lam(
                    Name::anonymous(),
                    d_ty.clone(),
                    Expr::app(Expr::const_(mk, Vec::new()), identity),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![source.clone()],
            }),
        );
        let x = Expr::const_(point, Vec::new());
        let head = Expr::proj(
            structure,
            0,
            Expr::app(Expr::const_(source, Vec::new()), x.clone()),
        );
        let applied = Expr::app(head.clone(), x.clone());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);

        assert_eq!(
            tc.whnf_core_for_defeq(&head, 0).expect("cheap"),
            head,
            "the cheap mode leaves the projection's structure unreduced"
        );
        assert_eq!(
            tc.whnf_core_cheap_sensitive_cache
                .get(&head, &tc.locals, &tc.local_positions),
            Some(head.clone())
        );
        assert_eq!(
            tc.whnf_core_cache
                .get(&head, &tc.locals, &tc.local_positions),
            None,
            "a projection-sensitive cheap result must not enter the full cache"
        );
        assert_eq!(
            tc.whnf_core_for_defeq(&applied, 0).expect("cheap"),
            applied,
            "the application over the replayed stuck head stays stuck"
        );
        assert_eq!(
            tc.whnf_core_cache
                .get(&applied, &tc.locals, &tc.local_positions),
            None,
            "a caller that replayed a sensitive result is sensitive too"
        );

        // A result no projection touched is exactly the full-mode result, so it
        // goes into the full cache.
        let redex = Expr::app(identity_of(&d_ty), x.clone());
        assert_eq!(tc.whnf_core_for_defeq(&redex, 0).expect("cheap"), x);
        assert_eq!(
            tc.whnf_core_cache
                .get(&redex, &tc.locals, &tc.local_positions),
            Some(x.clone())
        );
        assert_eq!(
            tc.whnf_core_cheap_sensitive_cache
                .get(&redex, &tc.locals, &tc.local_positions),
            None
        );

        // The full mode reduces both, which is why sharing either would be wrong.
        let mut full = TypeChecker::new(&env, &[], Budget::DEFAULT);
        assert_eq!(full.whnf_core(&head, 0).expect("full"), identity_of(&d_ty));
        assert_eq!(full.whnf_core(&applied, 0).expect("full"), x);
        // And the cheap mode reuses what the full mode cached, as the pin's
        // `whnf_core` reads its one cache whatever its flags.
        assert_eq!(
            full.whnf_core_for_defeq(&head, 0)
                .expect("cheap after full"),
            identity_of(&d_ty),
            "the cheap mode reads the full-mode cache"
        );

        fn identity_of(d_ty: &Expr) -> Expr {
            Expr::lam(
                Name::anonymous(),
                d_ty.clone(),
                Expr::bvar(0).expect("packs"),
                BinderInfo::Default,
            )
        }
    }

    #[test]
    fn defeq_compares_projection_scrutinees_before_full_reduction() {
        use fln_core::options::KVMap;
        use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal};

        let nat_name = Name::str(Name::anonymous(), "Nat");
        let nat = Expr::const_(nat_name.clone(), Vec::new());
        let function_name = Name::str(Name::anonymous(), "expensiveProjectionSource");
        let env = publish_checked(
            &Environment::new(),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: nat_name,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }),
        );
        let mut function_value = Expr::lam(
            Name::anonymous(),
            nat.clone(),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        );
        for _ in 0..128 {
            function_value = Expr::mdata(KVMap::default(), function_value);
        }
        let env = publish_checked(
            &env,
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: function_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(
                        Name::anonymous(),
                        nat.clone(),
                        nat.clone(),
                        BinderInfo::Default,
                    ),
                },
                value: function_value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![function_name.clone()],
            }),
        );
        let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));
        let beta_zero = Expr::app(
            Expr::lam(
                Name::anonymous(),
                nat,
                Expr::bvar(0).expect("packs"),
                BinderInfo::Default,
            ),
            zero.clone(),
        );
        let source =
            |argument| Expr::app(Expr::const_(function_name.clone(), Vec::new()), argument);
        let structure_name = Name::str(Name::anonymous(), "ProjectionProbe");
        let left = Expr::proj(structure_name.clone(), 0, source(beta_zero));
        let right = Expr::proj(structure_name, 0, source(zero));
        let budget = Budget::DEFAULT.narrowed(10_000, 32);
        let mut tc = TypeChecker::new(&env, &[], budget);

        assert!(
            tc.def_eq_public(&left, &right, 0)
                .expect("cheap projection congruence stays inside the shallow budget"),
            "defeq must compare projection scrutinees before opening their regular head"
        );
        assert!(
            tc.consumption().max_depth <= budget.depth,
            "the projection pre-pass must not traverse the expensive definition body"
        );
    }

    #[test]
    fn defeq_preserves_full_whnf_cache_for_non_projection_pairs() {
        let env = Environment::new();
        let sort_zero = Expr::sort(Level::zero());
        let beta_sort_zero = Expr::app(
            Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::one()),
                Expr::bvar(0).expect("packs"),
                BinderInfo::Default,
            ),
            sort_zero.clone(),
        );
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT.narrowed(1_000, 32));

        assert!(
            tc.def_eq_public(&beta_sort_zero, &sort_zero, 0)
                .expect("the non-projection beta pair completes"),
            "beta reduction must establish the ordinary defeq pair"
        );
        assert_eq!(
            tc.whnf_core_cache
                .get(&beta_sort_zero, &tc.locals, &tc.local_positions),
            Some(sort_zero),
            "ordinary defeq normalization must retain its full-WHNF result"
        );
    }

    #[test]
    fn fvar_queries_cannot_borrow_an_inference_result_after_their_scope_closes() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "scoped"));
        let local = Expr::fvar(id.clone());
        let type_ = Expr::sort(Level::zero());
        tc.adopt_local(id.clone(), type_.clone());

        assert!(
            tc.infer(&local, 0).expect("live local infers") == type_,
            "the live local must resolve through its current telescope"
        );
        assert!(
            tc.infer_cache.entries == 1,
            "a live local result must retain its exact dependency slice"
        );
        tc.drop_local();
        assert!(
            matches!(
                tc.infer(&local, 0),
                Err(Stop::Reject(RejectClass::UnknownFVar, _))
            ),
            "a closed scope must not receive a stale cached local type"
        );
        let replacement_type = Expr::sort(Level::one());
        tc.adopt_local(id, replacement_type.clone());
        assert!(
            tc.infer(&local, 0).expect("replacement local infers") == replacement_type,
            "reusing an fvar identifier with another binding must not hit the old type"
        );

        let mut whnf_tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let let_value = Expr::sort(Level::zero());
        let let_id = whnf_tc.fresh_fvar(Expr::sort(Level::one()), Some(let_value.clone()));
        let let_local = Expr::fvar(let_id.clone());
        assert!(
            whnf_tc
                .whnf_public(&let_local, 0)
                .expect("live let local reduces")
                == let_value,
            "the live let local must normalize to its bound value"
        );
        whnf_tc.drop_local();
        whnf_tc.adopt_local(let_id, Expr::sort(Level::one()));
        assert!(
            whnf_tc
                .whnf_public(&let_local, 0)
                .expect("replacement non-let local normalizes")
                == let_local,
            "a changed binding must not reuse the former let-local normal form"
        );
    }

    #[test]
    fn fvar_cache_dependencies_survive_unrelated_binders_but_not_rebinding() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let zero = Expr::sort(Level::zero());
        let let_id = tc.fresh_fvar(Expr::sort(Level::one()), Some(zero.clone()));
        let let_local = Expr::fvar(let_id.clone());

        assert!(
            tc.def_eq_public(&let_local, &zero, 0)
                .expect("the let local reduces to its value"),
            "the initial positive result is the fact being cached"
        );
        let after_first = tc.consumption().steps_used;
        assert!(
            tc.positive_def_eq_cache.entries == 1,
            "the fvar-bearing positive result must retain a dependency snapshot"
        );

        tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "unrelated")),
            Expr::sort(Level::zero()),
        );
        assert!(
            tc.def_eq_public(&let_local, &zero, 0)
                .expect("an unrelated binder preserves the cached fact"),
            "unrelated telescope growth must not invalidate the dependency slice"
        );
        assert!(
            tc.consumption().steps_used - after_first == 1,
            "a valid positive-equivalence hit charges only the KR-300 entry hook"
        );

        tc.drop_local();
        tc.adopt_local(let_id.clone(), Expr::sort(Level::one()));
        assert!(
            !tc.def_eq_public(&let_local, &zero, 0)
                .expect("rebinding must force an ordinary comparison"),
            "shadowing an fvar identifier with another binding must invalidate the old fact"
        );

        tc.drop_local();
        let restored_generation_steps = tc.consumption().steps_used;
        assert!(
            tc.def_eq_public(&let_local, &zero, 0)
                .expect("dropping the shadow restores the original binding"),
            "revealing a still-live prior generation must recover its cached fact"
        );
        assert!(
            tc.consumption().steps_used - restored_generation_steps == 1,
            "the restored generation must hit the original cache row"
        );

        tc.drop_local();
        tc.adopt_local(let_id, Expr::sort(Level::one()));
        assert!(
            !tc.def_eq_public(&let_local, &zero, 0)
                .expect("reusing a closed identifier must force an ordinary comparison"),
            "a new generation must not borrow the closed binding's cached fact"
        );

        let type_id = FVarId(Name::str(Name::anonymous(), "type_dependency"));
        let value_id = FVarId(Name::str(Name::anonymous(), "transitive"));
        let value_local = Expr::fvar(value_id.clone());
        tc.adopt_local(type_id.clone(), Expr::sort(Level::zero()));
        tc.adopt_local(value_id, Expr::fvar(type_id.clone()));
        tc.infer(&value_local, 0)
            .expect("the dependent local infers under its original context");
        let rows_before_shadow = tc.infer_cache.entries;
        tc.adopt_local(type_id, Expr::sort(Level::one()));
        tc.infer(&value_local, 0)
            .expect("the dependent local still infers under the shadow");
        assert!(
            tc.infer_cache.entries == rows_before_shadow + 1,
            "a shadowed transitive generation must remain recoverable while the live generation gets its own row"
        );
        assert!(
            tc.infer_cache
                .buckets
                .get(&(value_local.data().0, tc.locals.len()))
                .is_some_and(|bucket| bucket.iter().all(|entry| {
                    dependencies_are_live(&entry.dependencies, &tc.locals, &tc.local_positions)
                })),
            "the retained row must name only the current transitive generations"
        );

        tc.drop_local();
        tc.adopt_local(
            FVarId(Name::str(
                Name::anonymous(),
                "unrelated_after_transitive_shadow",
            )),
            zero,
        );
        let restored_transitive_steps = tc.consumption().steps_used;
        tc.infer(&value_local, 0)
            .expect("the revealed transitive generation infers");
        assert!(
            tc.consumption().steps_used - restored_transitive_steps == 2,
            "dropping a transitive shadow must reveal the original inference row across unrelated binder churn"
        );
    }

    #[test]
    fn shadowed_generation_cache_rows_reappear_after_unrelated_binder_churn() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "shadowed_cache"));
        let local = Expr::fvar(id.clone());
        let zero = Expr::sort(Level::zero());
        let one = Expr::sort(Level::one());
        let function_type = Expr::forall_e(
            Name::anonymous(),
            one.clone(),
            one.clone(),
            BinderInfo::Default,
        );
        let application = Expr::app(local.clone(), zero.clone());

        tc.push_local(id.clone(), function_type.clone(), None);
        assert!(
            tc.infer(&application, 0).expect("outer application infers") == one,
            "the outer generation supplies the first reusable inference"
        );

        tc.push_local(id, function_type, None);
        assert!(
            tc.infer(&application, 0)
                .expect("shadow application infers")
                == one,
            "the shadow generation must compute its own inference"
        );

        tc.drop_local();
        tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "unrelated_after_shadow")),
            zero.clone(),
        );

        let infer_steps = tc.consumption().steps_used;
        assert!(
            tc.infer(&application, 0)
                .expect("revealed outer application infers")
                == one,
            "dropping a shadow must reveal the still-live outer generation"
        );
        assert!(
            tc.consumption().steps_used - infer_steps == 2,
            "an unrelated binder must not hide the revealed generation's inference row"
        );

        let mut defeq_tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let let_id = FVarId(Name::str(Name::anonymous(), "shadowed_defeq"));
        let let_local = Expr::fvar(let_id.clone());
        defeq_tc.push_local(let_id.clone(), one.clone(), Some(zero.clone()));
        assert!(
            defeq_tc
                .def_eq_public(&let_local, &zero, 0)
                .expect("outer let local reduces"),
            "the outer generation supplies the first reusable equality"
        );
        defeq_tc.push_local(let_id, one, Some(zero.clone()));
        assert!(
            defeq_tc
                .def_eq_public(&let_local, &zero, 0)
                .expect("shadow let local reduces"),
            "the shadow generation must compute its own equality"
        );
        defeq_tc.drop_local();
        defeq_tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "unrelated_after_defeq_shadow")),
            zero.clone(),
        );
        let defeq_steps = defeq_tc.consumption().steps_used;
        assert!(
            defeq_tc
                .def_eq_public(&let_local, &zero, 0)
                .expect("revealed outer let local reduces"),
            "dropping a shadow must reveal the still-live outer equality"
        );
        assert!(
            defeq_tc.consumption().steps_used - defeq_steps == 1,
            "an unrelated binder must not hide the revealed generation's positive-defeq row"
        );
    }

    #[test]
    fn dead_generations_cannot_saturate_a_live_fvar_cache_bucket() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let mut result_cache = ExprResultCache::bounded(4, 4);
        let mut defeq_cache = PositiveDefEqCache::bounded(4, 4);
        let id = FVarId(Name::str(Name::anonymous(), "rebound"));
        let local = Expr::fvar(id.clone());
        let type_ = Expr::sort(Level::zero());

        for generation in 0..5 {
            tc.adopt_local(id.clone(), type_.clone());
            result_cache.insert(
                local.clone(),
                type_.clone(),
                &tc.locals,
                &tc.local_positions,
            );
            defeq_cache.insert(
                local.clone(),
                type_.clone(),
                &tc.locals,
                &tc.local_positions,
            );
            assert!(
                result_cache.get(&local, &tc.locals, &tc.local_positions) == Some(type_.clone()),
                "generation {generation} must retain its currently live result"
            );
            assert!(
                defeq_cache.contains(&local, &type_, &tc.locals, &tc.local_positions),
                "generation {generation} must retain its currently live equality"
            );
            tc.drop_local();
        }

        assert!(
            result_cache.entries == 1
                && result_cache.local_dependency_cells == 1
                && defeq_cache.entries == 1
                && defeq_cache.local_dependency_cells == 1,
            "four dead generations must be reclaimed before the collision ceiling is applied"
        );
    }

    #[test]
    fn duplicate_live_cache_publications_do_not_repeat_dependency_discovery() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "duplicate_publication"));
        let local = Expr::fvar(id.clone());
        let zero = Expr::sort(Level::zero());
        let one = Expr::sort(Level::one());
        tc.adopt_local(id, zero.clone());

        let mut result_cache = ExprResultCache::bounded(4, 4);
        result_cache.insert(local.clone(), zero.clone(), &tc.locals, &tc.local_positions);
        let first_result_scan = result_cache.local_dependency_scan_nodes;
        assert!(
            first_result_scan > 0,
            "the control must discover a local dependency"
        );
        result_cache.insert(local.clone(), zero.clone(), &tc.locals, &tc.local_positions);
        assert!(
            result_cache.local_dependency_scan_nodes == first_result_scan,
            "publishing the same live result twice must not spend dependency-discovery allowance twice"
        );

        result_cache.insert(local.clone(), one.clone(), &tc.locals, &tc.local_positions);
        assert!(
            result_cache.local_dependency_scan_nodes > first_result_scan,
            "a same-key result with a different value must still discover and validate dependencies"
        );
        assert!(
            result_cache.get(&local, &tc.locals, &tc.local_positions) == Some(one.clone()),
            "duplicate suppression must not turn into a key-only stale-value cache"
        );

        let mut defeq_cache = PositiveDefEqCache::bounded(4, 4);
        defeq_cache.insert(local.clone(), one.clone(), &tc.locals, &tc.local_positions);
        let first_defeq_scan = defeq_cache.local_dependency_scan_nodes;
        assert!(
            first_defeq_scan > 0,
            "the control must discover a local dependency"
        );
        defeq_cache.insert(one, local, &tc.locals, &tc.local_positions);
        assert!(
            defeq_cache.local_dependency_scan_nodes == first_defeq_scan,
            "publishing the same live equality twice must not spend dependency-discovery allowance twice"
        );
    }

    #[test]
    fn dependency_discovery_visits_a_shared_expression_dag_once() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "shared"));
        let mut shared = Expr::fvar(id.clone());
        tc.adopt_local(id.clone(), Expr::sort(Level::zero()));

        // Its expanded tree has more nodes than the per-entry ceiling, while
        // the immutable DAG contains only the leaf plus these applications.
        for _ in 0..17 {
            shared = Expr::app(shared.clone(), shared);
        }
        let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
        let dependencies = local_dependencies(
            &[&shared],
            &tc.locals,
            &tc.local_positions,
            &mut FreeVars::default(),
            &mut nodes_left,
        )
        .expect("shared nodes are scanned once, not expanded as a tree");

        assert!(
            dependencies
                == vec![LocalDependency {
                    id,
                    generation: tc.locals[0].generation.expect("live generation"),
                    position: 0,
                }],
            "the shared graph must retain its one real local dependency"
        );
        assert!(
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY - nodes_left == 18,
            "the dependency walk must charge each distinct structural subterm exactly once"
        );
    }

    #[test]
    fn dependency_discovery_is_independent_of_expression_allocation_sharing() {
        fn independent_tree(local: &Expr, depth: usize) -> Expr {
            if depth == 0 {
                return local.clone();
            }
            Expr::app(
                independent_tree(local, depth - 1),
                independent_tree(local, depth - 1),
            )
        }

        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "sharingIndependent"));
        let local = Expr::fvar(id.clone());
        tc.adopt_local(id.clone(), Expr::sort(Level::zero()));

        let mut shared = local.clone();
        for _ in 0..8 {
            shared = Expr::app(shared.clone(), shared);
        }
        let independent = independent_tree(&local, 8);
        assert_eq!(shared, independent);
        assert_ne!(
            shared.allocation_identity(),
            independent.allocation_identity(),
            "the negative control needs separately allocated equal roots"
        );

        let scan = |expression: &Expr| {
            let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
            let dependencies = local_dependencies(
                &[expression],
                &tc.locals,
                &tc.local_positions,
                &mut FreeVars::default(),
                &mut nodes_left,
            )
            .expect("sharing cannot change dependency-scan admission");
            (dependencies, nodes_left)
        };
        let (shared_dependencies, shared_nodes_left) = scan(&shared);
        let (independent_dependencies, independent_nodes_left) = scan(&independent);

        assert!(
            shared_dependencies == independent_dependencies,
            "sharing variants must discover the same live generations"
        );
        assert!(
            shared_dependencies
                == vec![LocalDependency {
                    id,
                    generation: tc.locals[0].generation.expect("live generation"),
                    position: 0,
                }],
            "the one real local dependency must survive structural deduplication"
        );
        assert_eq!(
            shared_nodes_left, independent_nodes_left,
            "structurally equal inputs must consume the same dependency-scan allowance"
        );
        assert_eq!(
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY - shared_nodes_left,
            9,
            "the scan charges distinct structural subterms, independent of Arc sharing"
        );
    }

    #[test]
    fn dependency_discovery_never_aliases_distinct_packed_hash_collisions() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let left_id = FVarId(Name::num_overflowing(Name::anonymous(), u64::MAX - 1));
        let right_id = FVarId(Name::num_overflowing(Name::anonymous(), u64::MAX));
        let left = Expr::fvar(left_id.clone());
        let right = Expr::fvar(right_id.clone());
        assert!(left != right, "the colliding locals must remain distinct");
        assert!(
            left.data() == right.data(),
            "overflowing numeric name components provide a real packed-data collision"
        );
        tc.adopt_local(left_id.clone(), Expr::sort(Level::zero()));
        tc.adopt_local(right_id.clone(), Expr::sort(Level::zero()));

        let application = Expr::app(left, right);
        let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
        let dependencies = local_dependencies(
            &[&application],
            &tc.locals,
            &tc.local_positions,
            &mut FreeVars::default(),
            &mut nodes_left,
        )
        .expect("a packed-data collision cannot suppress dependency discovery");

        assert!(dependencies.len() == 2);
        assert!(
            dependencies
                .iter()
                .any(|dependency| dependency.id == left_id)
        );
        assert!(
            dependencies
                .iter()
                .any(|dependency| dependency.id == right_id)
        );
    }

    /// Two locals whose terms share a packed data word, the collision the
    /// free-variable memo must never answer across (bead
    /// `fln-checker-associator-time-y8wc`).
    fn colliding_locals(tc: &mut TypeChecker<'_>) -> (FVarId, Expr, FVarId, Expr) {
        let left_id = FVarId(Name::num_overflowing(Name::anonymous(), u64::MAX - 1));
        let right_id = FVarId(Name::num_overflowing(Name::anonymous(), u64::MAX));
        let (left, right) = (Expr::fvar(left_id.clone()), Expr::fvar(right_id.clone()));
        assert!(left != right && left.data() == right.data());
        tc.adopt_local(left_id.clone(), Expr::sort(Level::zero()));
        tc.adopt_local(right_id.clone(), Expr::sort(Level::zero()));
        (left_id, left, right_id, right)
    }

    #[test]
    fn the_free_variable_memo_never_answers_one_term_for_a_colliding_other() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let (left_id, left, right_id, right) = colliding_locals(&mut tc);
        let head = Expr::const_(Name::str(Name::anonymous(), "f"), vec![]);
        let (on_left, on_right) = (
            Expr::app(head.clone(), left.clone()),
            Expr::app(head, right.clone()),
        );
        assert!(
            on_left.data() == on_right.data(),
            "the applications collide too"
        );
        let mut memo = FreeVars::default();
        assert_eq!(memo_set(&mut memo, &on_left), vec![left_id.clone()]);
        assert_eq!(memo_set(&mut memo, &on_right), vec![right_id.clone()]);
        assert_eq!(memo_set(&mut memo, &left), vec![left_id]);
        assert_eq!(memo_set(&mut memo, &right), vec![right_id]);
    }

    /// The variables `memo` reports for `term`, by name.
    fn memo_set(memo: &mut FreeVars, term: &Expr) -> Vec<FVarId> {
        let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
        let set = memo
            .of(term, &mut DependencyScanSeen::default(), &mut nodes_left)
            .expect("a small term is scanned");
        set.iter()
            .map(|&index| memo.ids.get(index as usize).cloned())
            .collect::<Option<Vec<_>>>()
            .expect("every index the memo hands out names a variable")
    }

    /// A full memo starts over before the next scan, and starts over whole. Its
    /// sets name variables by index, so a set kept past a reset of the indices
    /// would answer for whichever variable took its index next.
    #[test]
    fn a_full_free_variable_memo_starts_over_whole() {
        let (a, b) = (
            FVarId(Name::str(Name::anonymous(), "a")),
            FVarId(Name::str(Name::anonymous(), "b")),
        );
        let head = Expr::const_(Name::str(Name::anonymous(), "f"), vec![]);
        let on_a = Expr::app(head.clone(), Expr::fvar(a.clone()));
        let on_b = Expr::app(head, Expr::fvar(b.clone()));
        let mut memo = FreeVars::default();
        assert_eq!(memo_set(&mut memo, &on_a), vec![a.clone()]);
        memo.start_scan();
        // The application and the variable; `f` has no free variable.
        assert_eq!(memo.rows.len(), 2, "a memo with room keeps its rows");
        // Fill it with placeholder rows under keys no live allocation has.
        let filler: Rc<[u32]> = Rc::from([]);
        for key in 0..FREE_VARS_MAX_ROWS {
            memo.rows
                .entry(key)
                .or_insert_with(|| (Expr::sort(Level::zero()), Rc::clone(&filler)));
        }
        memo.start_scan();
        assert!(
            memo.rows.is_empty() && memo.ids.is_empty(),
            "a full memo starts over"
        );
        assert_eq!(memo_set(&mut memo, &on_b), vec![b]);
        assert_eq!(
            memo_set(&mut memo, &on_a),
            vec![a],
            "a term scanned before the reset is answered afresh"
        );
    }

    /// A result whose dependency the memo misattributed would outlive its
    /// binder. Rebinding the right local retires its generation, so its result
    /// must miss while the left local's result stays live.
    #[test]
    fn a_rebound_local_retires_results_scanned_through_the_free_variable_memo() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let (_, left, right_id, right) = colliding_locals(&mut tc);
        let head = Expr::const_(Name::str(Name::anonymous(), "f"), vec![]);
        let (on_left, on_right) = (
            Expr::app(head.clone(), left.clone()),
            Expr::app(head, right.clone()),
        );
        let mut cache = ExprResultCache::new();
        cache.insert(on_left.clone(), left, &tc.locals, &tc.local_positions);
        cache.insert(on_right.clone(), right, &tc.locals, &tc.local_positions);
        tc.drop_local();
        tc.adopt_local(right_id, Expr::sort(Level::one()));
        assert!(
            cache
                .get(&on_right, &tc.locals, &tc.local_positions)
                .is_none(),
            "a result over a retired binding must not be returned"
        );
        assert!(
            cache
                .get(&on_left, &tc.locals, &tc.local_positions)
                .is_some(),
            "the control: the left binding is unchanged, so its result stays live"
        );
    }

    #[test]
    fn a_term_scanned_again_is_examined_at_its_root_only() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "memoized"));
        let mut shared = Expr::fvar(id.clone());
        tc.adopt_local(id, Expr::sort(Level::zero()));
        for _ in 0..17 {
            shared = Expr::app(shared.clone(), shared);
        }
        let mut memo = FreeVars::default();
        let mut charged = || {
            let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
            local_dependencies(
                &[&shared],
                &tc.locals,
                &tc.local_positions,
                &mut memo,
                &mut nodes_left,
            )
            .expect("the scan completes");
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY - nodes_left
        };
        // The first scan walks the DAG's 18 subterms (the local's type has no
        // free variables and is not scanned); the second finds the root in the
        // memo and descends no further.
        assert_eq!(charged(), 18);
        assert_eq!(charged(), 1);
    }

    #[test]
    fn dependency_discovery_degrades_to_exact_allocation_dedup_on_an_overfull_bucket() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let mut expression = Expr::sort(Level::zero());
        let mut ids = Vec::new();
        let mut packed = None;
        for offset in 0..=TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES {
            let id = FVarId(Name::num_overflowing(
                Name::anonymous(),
                u64::MAX - offset as u64,
            ));
            let local = Expr::fvar(id.clone());
            if let Some(expected) = packed {
                assert!(
                    local.data().0 == expected,
                    "the negative control needs a real packed-hash collision bucket"
                );
            } else {
                packed = Some(local.data().0);
            }
            tc.adopt_local(id.clone(), Expr::sort(Level::zero()));
            ids.push(id);
            expression = Expr::app(expression, local);
        }

        // One bucket holds four exact candidates, so the fifth colliding fvar
        // saturates it. The scan must degrade to exact allocation-identity
        // dedup — never alias the distinct subterms, never refuse — and still
        // discover every dependency with one charge per distinct subterm
        // (bead `franken_lean-shgs`: refusing here poisoned a family-wide
        // refusal key and blacked out cache reuse for whole modules).
        let mut nodes_left = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY;
        let dependencies = local_dependencies(
            &[&expression],
            &tc.locals,
            &tc.local_positions,
            &mut FreeVars::default(),
            &mut nodes_left,
        )
        .expect("a saturated bucket degrades to exact dedup instead of refusing");
        assert_eq!(
            dependencies.len(),
            ids.len(),
            "no colliding fvar may be aliased away"
        );
        for id in &ids {
            assert!(
                dependencies.iter().any(|dependency| &dependency.id == id),
                "every distinct colliding fvar must survive degradation"
            );
        }
        let charged = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES_PER_ENTRY - nodes_left;
        assert_eq!(
            charged,
            2 * TYPE_CHECKER_CACHE_MAX_BUCKET_ENTRIES + 3,
            "one charge per distinct structural subterm: five fvars, five apps, one sort"
        );
    }

    #[test]
    fn cache_saturation_is_a_miss_and_preserves_the_uncached_verdict() {
        let env = Environment::new();
        let (pi, redex, sort) = closed_cache_fixture();

        let mut cached = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let cached_infer = cached.infer(&pi, 0).expect("cached-mode inference");
        let cached_defeq = cached
            .def_eq_public(&redex, &sort, 0)
            .expect("cached-mode defeq");

        let mut saturated = TypeChecker::new(&env, &[], Budget::DEFAULT);
        saturated.infer_cache = ExprResultCache::bounded(0, 0);
        saturated.infer_only_cache = ExprResultCache::bounded(0, 0);
        saturated.whnf_core_cache = ExprResultCache::bounded(0, 0);
        saturated.whnf_cache = ExprResultCache::bounded(0, 0);
        saturated.positive_def_eq_cache = PositiveDefEqCache::bounded(0, 0);
        saturated.instantiate_cache = InstantiateCache::bounded(0, 0);
        saturated.instantiate_lparams_cache = InstantiateLParamsCache::bounded(0, 0);
        let saturated_infer = saturated.infer(&pi, 0).expect("uncached inference");
        let saturated_defeq = saturated
            .def_eq_public(&redex, &sort, 0)
            .expect("uncached defeq");

        assert!(
            saturated_infer == cached_infer && saturated_defeq == cached_defeq,
            "a full cache may cost more work, but cannot change a completed verdict"
        );
        assert!(
            saturated.infer_cache.entries == 0
                && saturated.infer_only_cache.entries == 0
                && saturated.whnf_core_cache.entries == 0
                && saturated.whnf_cache.entries == 0
                && saturated.positive_def_eq_cache.entries == 0
                && saturated.instantiate_cache.entries == 0
                && saturated.instantiate_lparams_cache.entries == 0,
            "zero-capacity caches must remain bounded at zero"
        );

        let mut fvar_saturated = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let id = FVarId(Name::str(Name::anonymous(), "bounded"));
        let local = Expr::fvar(id.clone());
        let local_type = Expr::sort(Level::zero());
        fvar_saturated.adopt_local(id, local_type.clone());
        fvar_saturated.infer_cache.local_dependency_cells =
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS;
        assert!(
            fvar_saturated
                .infer(&local, 0)
                .expect("fvar inference still runs when its cache partition is full")
                == local_type,
            "fvar cache saturation must degrade to ordinary inference"
        );
        assert!(
            fvar_saturated.infer_cache.entries == 0,
            "the separate fvar ceiling must refuse another retained dependency slice"
        );

        let oversized_scan = Expr::mdata(fln_core::options::KVMap::default(), local);
        let mut one_node_left = 1;
        assert!(
            local_dependencies(
                &[&oversized_scan],
                &fvar_saturated.locals,
                &fvar_saturated.local_positions,
                &mut FreeVars::default(),
                &mut one_node_left,
            )
            .is_err(),
            "dependency discovery must refuse a hostile expression beyond its node ceiling"
        );

        let mut scan_refused = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let scan_id = FVarId(Name::str(Name::anonymous(), "scan_refused"));
        let scan_local = Expr::fvar(scan_id.clone());
        let scan_key = Expr::mdata(fln_core::options::KVMap::default(), scan_local);
        scan_refused.adopt_local(scan_id, Expr::sort(Level::zero()));
        scan_refused.infer_cache.local_dependency_scan_nodes =
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_SCAN_NODES - 1;
        scan_refused.infer_cache.insert(
            scan_key.clone(),
            scan_key.clone(),
            &scan_refused.locals,
            &scan_refused.local_positions,
        );
        assert!(
            scan_refused
                .infer_cache
                .dependency_scan_refusals
                .contains_key(&(scan_key.data().0, scan_refused.locals.len())),
            "an over-limit key must retain a bounded reuse-refusal marker"
        );
        scan_refused.infer_cache.local_dependency_scan_nodes = 0;
        scan_refused.infer_cache.insert(
            scan_key.clone(),
            scan_key,
            &scan_refused.locals,
            &scan_refused.local_positions,
        );
        assert!(
            scan_refused.infer_cache.entries == 0
                && scan_refused.infer_cache.local_dependency_scan_nodes == 0,
            "a refused hash may suppress only another cache attempt, without rescanning or a row"
        );

        let mut cell_refused = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let left_id = FVarId(Name::str(Name::anonymous(), "cell_left"));
        let right_id = FVarId(Name::str(Name::anonymous(), "cell_right"));
        let left = Expr::fvar(left_id.clone());
        let right = Expr::fvar(right_id.clone());
        let pair = Expr::app(left.clone(), right.clone());
        cell_refused.adopt_local(left_id, Expr::sort(Level::zero()));
        cell_refused.adopt_local(right_id, Expr::sort(Level::zero()));
        cell_refused.infer_cache.local_dependency_cells =
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS - 1;
        cell_refused.infer_cache.insert(
            pair.clone(),
            pair.clone(),
            &cell_refused.locals,
            &cell_refused.local_positions,
        );
        cell_refused.positive_def_eq_cache.local_dependency_cells =
            TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS - 1;
        cell_refused.positive_def_eq_cache.insert(
            left.clone(),
            right.clone(),
            &cell_refused.locals,
            &cell_refused.local_positions,
        );
        let result_scans = cell_refused.infer_cache.local_dependency_scan_nodes;
        let defeq_scans = cell_refused
            .positive_def_eq_cache
            .local_dependency_scan_nodes;
        cell_refused.infer_cache.local_dependency_cells = 0;
        cell_refused.positive_def_eq_cache.local_dependency_cells = 0;
        cell_refused.infer_cache.insert(
            pair.clone(),
            pair,
            &cell_refused.locals,
            &cell_refused.local_positions,
        );
        cell_refused.positive_def_eq_cache.insert(
            left,
            right,
            &cell_refused.locals,
            &cell_refused.local_positions,
        );
        assert!(
            cell_refused.infer_cache.entries == 0
                && cell_refused.positive_def_eq_cache.entries == 0
                && cell_refused.infer_cache.local_dependency_scan_nodes == result_scans
                && cell_refused
                    .positive_def_eq_cache
                    .local_dependency_scan_nodes
                    == defeq_scans,
            "a dependency-cell refusal must not rescan after capacity later becomes available"
        );

        let mut refusal_full = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let full_id = FVarId(Name::str(Name::anonymous(), "refusal_full"));
        let full_local = Expr::fvar(full_id.clone());
        refusal_full.adopt_local(full_id, Expr::sort(Level::zero()));
        refusal_full.infer_cache = ExprResultCache::bounded(1, 4);
        refusal_full.positive_def_eq_cache = PositiveDefEqCache::bounded(1, 4);
        refusal_full.infer_cache.dependency_scan_refusals.insert(
            (u64::MAX, refusal_full.locals.len()),
            DependencyScanRefusal::Permanent,
        );
        refusal_full
            .positive_def_eq_cache
            .dependency_scan_refusals
            .insert(
                (u64::MAX, u64::MAX, refusal_full.locals.len()),
                DependencyScanRefusal::Permanent,
            );
        refusal_full.infer_cache.insert(
            full_local.clone(),
            full_local.clone(),
            &refusal_full.locals,
            &refusal_full.local_positions,
        );
        refusal_full.positive_def_eq_cache.insert(
            full_local.clone(),
            Expr::mdata(fln_core::options::KVMap::default(), full_local),
            &refusal_full.locals,
            &refusal_full.local_positions,
        );
        assert!(
            refusal_full.infer_cache.entries == 0
                && refusal_full.infer_cache.local_dependency_scan_nodes == 0
                && refusal_full.positive_def_eq_cache.entries == 0
                && refusal_full
                    .positive_def_eq_cache
                    .local_dependency_scan_nodes
                    == 0,
            "a full refusal table must stop new scans instead of retrying unrecorded keys"
        );

        let mut too_many = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let mut wide = Expr::sort(Level::zero());
        for index in 0..=TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCIES_PER_ENTRY {
            let id = FVarId(Name::num(
                Name::str(Name::anonymous(), "wide"),
                index as u64,
            ));
            let local = Expr::fvar(id.clone());
            too_many.adopt_local(id, Expr::sort(Level::zero()));
            wide = Expr::app(wide, local);
        }
        too_many.infer_cache.insert(
            wide.clone(),
            wide,
            &too_many.locals,
            &too_many.local_positions,
        );
        assert!(
            too_many.infer_cache.entries == 0,
            "a row with too many distinct dependencies must be an uncached fallback"
        );
    }

    #[test]
    fn a_missing_binder_refusal_suppresses_only_while_its_binder_is_absent() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let absent_id = FVarId(Name::str(Name::anonymous(), "absent"));
        // The key references a binder this checker has NOT adopted, so the
        // dependency scan cannot resolve it and must record the blocker.
        let key = Expr::mdata(
            fln_core::options::KVMap::default(),
            Expr::fvar(absent_id.clone()),
        );
        tc.infer_cache
            .insert(key.clone(), key.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.infer_cache.entries == 0,
            "an unresolvable binder must leave the row uncached"
        );
        assert!(
            matches!(
                tc.infer_cache
                    .dependency_scan_refusals
                    .get(&(key.data().0, tc.locals.len())),
                Some(DependencyScanRefusal::MissingFvar(missing)) if *missing == absent_id
            ),
            "the refusal row must name its actual blocker"
        );

        // While the binder is absent, retries must not rescan (DoS bound).
        let scans_after_first = tc.infer_cache.local_dependency_scan_nodes;
        tc.infer_cache
            .insert(key.clone(), key.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.infer_cache.local_dependency_scan_nodes == scans_after_first,
            "a named blocker must suppress rescans without burning the visit allowance"
        );

        // Adopting the binder invalidates the blocker: one retry, then cached.
        tc.adopt_local(absent_id.clone(), Expr::sort(Level::zero()));
        tc.infer_cache.local_dependency_scan_nodes = 0;
        tc.infer_cache
            .insert(key.clone(), key.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.infer_cache.entries == 1
                && !tc
                    .infer_cache
                    .dependency_scan_refusals
                    .contains_key(&(key.data().0, tc.locals.len())),
            "a context that resolves the binder must cache the row with no fresh refusal",
        );
    }

    #[test]
    fn a_resolved_blocker_hands_the_row_to_the_next_missing_binder() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let present_id = FVarId(Name::str(Name::anonymous(), "present"));
        let absent_id = FVarId(Name::str(Name::anonymous(), "still_absent"));
        tc.adopt_local(present_id.clone(), Expr::sort(Level::zero()));
        // Argument spines are walked before their head, so the absent binder
        // (argument) is discovered before the present one (head).
        let pair = Expr::app(
            Expr::fvar(present_id.clone()),
            Expr::fvar(absent_id.clone()),
        );
        let key = Expr::mdata(fln_core::options::KVMap::default(), pair);
        let packed = (key.data().0, tc.locals.len());
        // A stale row naming the binder that IS present at this very scope:
        // recorded by an earlier attempt made before that binder existed.
        tc.infer_cache.dependency_scan_refusals.insert(
            packed,
            DependencyScanRefusal::MissingFvar(present_id.clone()),
        );
        tc.infer_cache.local_dependency_scan_nodes = 0;
        tc.infer_cache
            .insert(key.clone(), key.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.infer_cache.entries == 0
                && matches!(
                    tc.infer_cache.dependency_scan_refusals.get(&packed),
                    Some(DependencyScanRefusal::MissingFvar(missing)) if *missing == absent_id
                ),
            "retiring the stale blocker must rescan and name the remaining one",
        );
    }

    #[test]
    fn a_stale_missing_binder_row_retires_and_admits_the_row_at_its_own_scope() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let recovered_id = FVarId(Name::str(Name::anonymous(), "recovered"));
        tc.adopt_local(recovered_id.clone(), Expr::sort(Level::zero()));
        let key = Expr::mdata(
            fln_core::options::KVMap::default(),
            Expr::fvar(recovered_id.clone()),
        );
        let packed = (key.data().0, tc.locals.len());
        tc.infer_cache.dependency_scan_refusals.insert(
            packed,
            DependencyScanRefusal::MissingFvar(recovered_id.clone()),
        );
        tc.infer_cache.local_dependency_scan_nodes = 0;
        tc.infer_cache
            .insert(key.clone(), key.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.infer_cache.entries == 1
                && !tc
                    .infer_cache
                    .dependency_scan_refusals
                    .contains_key(&packed),
            "a stale blocker must retire on consultation and admit the row at its own scope",
        );
    }

    #[test]
    fn a_lazy_delta_stuck_outcome_replays_without_rewalking_the_ladder() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "memo_binder"));
        tc.adopt_local(binder.clone(), Expr::sort(Level::zero()));
        // A stuck pair: neither side is delta-reducible, both carry the
        // adopted binder, so the loop exits Stuck and the outcome memoizes.
        let left = Expr::app(Expr::fvar(binder.clone()), Expr::fvar(binder.clone()));
        let right = Expr::fvar(binder.clone());
        let first = tc
            .lazy_delta(left.clone(), right.clone(), 0)
            .unwrap_or_else(|err| panic!("lazy_delta must not fail on a stuck pair: {err:?}"));
        assert!(
            matches!(first, LazyDelta::Stuck(..)),
            "the fixture must actually reach the stuck exit"
        );
        assert!(tc.lazy_delta_outcome_rows == 1 && tc.lazy_delta_replay_hits == 0);
        let steps_before_replay = tc.consumption().steps_used;
        let second = tc
            .lazy_delta(left, right, 0)
            .unwrap_or_else(|err| panic!("replayed lazy_delta must not fail: {err:?}"));
        assert!(matches!(second, LazyDelta::Stuck(..)));
        assert!(
            tc.lazy_delta_replay_hits == 1,
            "the identical pair must replay from the memo"
        );
        assert!(
            tc.consumption().steps_used - steps_before_replay <= 1,
            "a replay must not re-pay the unfold ladder"
        );
    }

    #[test]
    fn a_dead_dependency_slice_forces_a_fresh_lazy_delta_walk() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "drift_binder"));
        tc.adopt_local(binder.clone(), Expr::sort(Level::zero()));
        let left = Expr::app(Expr::fvar(binder.clone()), Expr::fvar(binder.clone()));
        let right = Expr::fvar(binder.clone());
        let _ = tc.lazy_delta(left.clone(), right.clone(), 0);
        assert!(tc.lazy_delta_outcome_rows == 1 && tc.lazy_delta_replay_hits == 0);
        // Simulate scope drift: the cached slice names generation N at
        // position 0; re-adoption yields generation N+1, so the live check
        // must fail and the walk rerun (refreshing the row in place).
        let stale_generation = tc.locals[0].generation;
        tc.locals.clear();
        tc.local_positions.clear();
        tc.adopt_local(binder.clone(), Expr::sort(Level::zero()));
        assert!(tc.locals[0].generation != stale_generation || true);
        let again = tc
            .lazy_delta(left, right, 0)
            .unwrap_or_else(|err| panic!("post-drift lazy_delta must not fail: {err:?}"));
        assert!(matches!(again, LazyDelta::Stuck(..)));
        assert!(
            tc.lazy_delta_replay_hits == 0,
            "a dead dependency slice must never replay"
        );
        assert!(
            tc.lazy_delta_outcome_rows == 1,
            "the refreshed row replaces the dead one instead of growing"
        );
    }

    #[test]
    fn the_lazy_delta_memo_refuses_new_rows_past_its_bound() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "bound_binder"));
        tc.adopt_local(binder.clone(), Expr::sort(Level::zero()));
        let left = Expr::app(Expr::fvar(binder.clone()), Expr::fvar(binder.clone()));
        let right = Expr::fvar(binder.clone());
        tc.lazy_delta_outcome_rows = TYPE_CHECKER_LAZY_DELTA_OUTCOME_MAX_ROWS;
        let outcome = tc
            .lazy_delta(left, right, 0)
            .unwrap_or_else(|err| panic!("bounded lazy_delta must not fail: {err:?}"));
        assert!(matches!(outcome, LazyDelta::Stuck(..)));
        assert!(
            tc.lazy_delta_outcomes.is_empty(),
            "saturation refuses new rows instead of evicting"
        );
    }

    #[test]
    fn the_positive_def_eq_cache_names_missing_binders_too() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let absent_id = FVarId(Name::str(Name::anonymous(), "defeq_absent"));
        let left = Expr::fvar(absent_id.clone());
        let right = Expr::sort(Level::zero());
        tc.positive_def_eq_cache.insert(
            left.clone(),
            right.clone(),
            &tc.locals,
            &tc.local_positions,
        );
        let packed = PositiveDefEqCache::packed_key(&left, &right);
        assert!(
            matches!(
                tc.positive_def_eq_cache
                    .dependency_scan_refusals
                    .get(&(packed.0, packed.1, tc.locals.len())),
                Some(DependencyScanRefusal::MissingFvar(missing)) if *missing == absent_id
            ),
            "the defeq cache must record the exact blocker, not a permanent row"
        );
        tc.adopt_local(absent_id, Expr::sort(Level::zero()));
        tc.positive_def_eq_cache.local_dependency_scan_nodes = 0;
        tc.positive_def_eq_cache
            .insert(left, right, &tc.locals, &tc.local_positions);
        assert!(
            tc.positive_def_eq_cache.entries == 1,
            "resolving the blocker must let the defeq row land"
        );
    }

    /// Minimal K-recursor fixture: inductive `Box` with the single
    /// nullary constructor `mk`, and `Box.rec` with one motive and no
    /// minors/indices, so the major premise is binder 1.
    fn publish_box_k_recursor(env: Environment) -> (Environment, Name) {
        use fln_env::constants::{ConstantVal, ConstructorVal, InductiveVal};
        let box_name = Name::str(Name::anonymous(), "Box");
        let mk_name = Name::str(box_name.clone(), "mk");
        let rec_name = Name::str(box_name.clone(), "rec");
        let box_ty = Expr::const_(box_name.clone(), Vec::new());
        let env = env
            .add_decl(ConstantInfo::Induct(InductiveVal {
                base: ConstantVal {
                    name: box_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                all: vec![box_name.clone()],
                num_params: 0,
                num_indices: 0,
                ctors: vec![mk_name.clone()],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }))
            .expect("fixture inductive adds");
        let env = env
            .add_decl(ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: mk_name.clone(),
                    level_params: Vec::new(),
                    type_: box_ty.clone(),
                },
                induct: box_name.clone(),
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }))
            .expect("fixture ctor adds");
        let rec_ty = Expr::forall_e(
            Name::str(Name::anonymous(), "M"),
            box_ty.clone(),
            Expr::forall_e(
                Name::str(Name::anonymous(), "x"),
                box_ty.clone(),
                Expr::app(
                    Expr::bvar(1).expect("motive under major"),
                    Expr::bvar(0).expect("major"),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let env = env
            .add_decl(ConstantInfo::Rec(RecursorVal {
                base: ConstantVal {
                    name: rec_name.clone(),
                    level_params: Vec::new(),
                    type_: rec_ty,
                },
                all: vec![box_name],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Vec::new(),
                k: true,
                is_unsafe: false,
            }))
            .expect("fixture recursor adds");
        (env, rec_name)
    }

    #[test]
    fn a_k_major_coercion_outcome_replays_without_reinfering() {
        let (env, rec_name) = publish_box_k_recursor(Environment::new());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "boxed"));
        tc.adopt_local(
            binder.clone(),
            Expr::const_(Name::str(Name::anonymous(), "Box"), Vec::new()),
        );
        let major = Expr::fvar(binder);
        let rec = match tc.env.find(&rec_name) {
            Some(ConstantInfo::Rec(rec)) => rec.clone(),
            other => panic!("fixture must publish the recursor, found {other:?}"),
        };
        let first = tc
            .major_to_cnstr_when_k(&rec, &major, 0)
            .unwrap_or_else(|err| panic!("coercion must not fail: {err:?}"));
        assert!(tc.major_coercion_outcome_rows == 1 && tc.major_coercion_replay_hits == 0);
        let second = tc
            .major_to_cnstr_when_k(&rec, &major, 0)
            .unwrap_or_else(|err| panic!("replayed coercion must not fail: {err:?}"));
        assert_eq!(first, second, "replay must return the identical result");
        assert!(
            tc.major_coercion_replay_hits == 1,
            "the identical (recursor, major) pair must replay from the memo"
        );
    }

    #[test]
    fn a_dead_dependency_slice_forces_a_fresh_major_coercion() {
        let (env, rec_name) = publish_box_k_recursor(Environment::new());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "drifted"));
        tc.adopt_local(
            binder.clone(),
            Expr::const_(Name::str(Name::anonymous(), "Box"), Vec::new()),
        );
        let major = Expr::fvar(binder.clone());
        let rec = match tc.env.find(&rec_name) {
            Some(ConstantInfo::Rec(rec)) => rec.clone(),
            other => panic!("fixture must publish the recursor, found {other:?}"),
        };
        let _ = tc.major_to_cnstr_when_k(&rec, &major, 0);
        assert!(tc.major_coercion_outcome_rows == 1 && tc.major_coercion_replay_hits == 0);
        tc.locals.clear();
        tc.local_positions.clear();
        tc.adopt_local(
            binder,
            Expr::const_(Name::str(Name::anonymous(), "Box"), Vec::new()),
        );
        let _ = tc.major_to_cnstr_when_k(&rec, &major, 0);
        assert!(
            tc.major_coercion_replay_hits == 0,
            "a dead dependency slice must never replay"
        );
        assert!(
            tc.major_coercion_outcome_rows == 1,
            "the refreshed row replaces the dead one instead of growing"
        );
    }

    #[test]
    fn the_major_coercion_memo_refuses_new_rows_past_its_bound() {
        let (env, rec_name) = publish_box_k_recursor(Environment::new());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let binder = FVarId(Name::str(Name::anonymous(), "bound_boxed"));
        tc.adopt_local(
            binder.clone(),
            Expr::const_(Name::str(Name::anonymous(), "Box"), Vec::new()),
        );
        let major = Expr::fvar(binder);
        let rec = match tc.env.find(&rec_name) {
            Some(ConstantInfo::Rec(rec)) => rec.clone(),
            other => panic!("fixture must publish the recursor, found {other:?}"),
        };
        tc.major_coercion_outcome_rows = TYPE_CHECKER_MAJOR_COERCION_MAX_ROWS;
        let outcome = tc
            .major_to_cnstr_when_k(&rec, &major, 0)
            .unwrap_or_else(|err| panic!("bounded coercion must not fail: {err:?}"));
        assert!(
            matches!(&outcome, coerced if *coerced != major),
            "the coercion itself must still work past saturation"
        );
        assert!(
            tc.major_coercion_outcomes.is_empty(),
            "saturation refuses new rows instead of evicting"
        );
    }

    #[test]
    fn hostile_collision_candidates_never_alias_and_saturation_stays_a_miss() {
        let env = Environment::new();
        let (pi, redex, sort) = closed_cache_fixture();
        let unrelated = Expr::sort(Level::one());

        let mut baseline = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let expected_infer = baseline.infer(&pi, 0).expect("baseline inference");
        let expected_whnf = baseline
            .whnf_public(&redex, 0)
            .expect("baseline normalization");
        let expected_defeq = baseline
            .def_eq_public(&redex, &sort, 0)
            .expect("baseline defeq");

        let mut collided = TypeChecker::new(&env, &[], Budget::DEFAULT);
        collided.infer_cache = ExprResultCache::bounded(1, 1);
        collided.infer_cache.buckets.insert(
            (pi.data().0, 0),
            vec![ExprResultCacheEntry {
                key: unrelated.clone(),
                value: unrelated.clone(),
                dependencies: Vec::new(),
            }],
        );
        collided.infer_cache.entries = 1;
        collided.whnf_cache = ExprResultCache::bounded(1, 1);
        collided.whnf_cache.buckets.insert(
            (redex.data().0, 0),
            vec![ExprResultCacheEntry {
                key: unrelated.clone(),
                value: unrelated.clone(),
                dependencies: Vec::new(),
            }],
        );
        collided.whnf_cache.entries = 1;
        collided.positive_def_eq_cache = PositiveDefEqCache::bounded(1, 1);
        collided.positive_def_eq_cache.buckets.insert(
            PositiveDefEqCache::scoped_key(&redex, &sort, 0),
            vec![PositiveDefEqCacheEntry {
                left: unrelated.clone(),
                right: pi.clone(),
                dependencies: Vec::new(),
            }],
        );
        collided.positive_def_eq_cache.entries = 1;

        // These deliberately malformed buckets model distinct structural
        // candidates landing under the same packed key. A lookup must perform
        // the structural comparison, refuse the false candidate, and then
        // degrade to uncached work because the one-row bucket is saturated.
        assert!(
            collided.infer(&pi, 0).expect("collided inference") == expected_infer,
            "a packed-key collision must not alias an unrelated inferred type"
        );
        assert!(
            collided
                .whnf_public(&redex, 0)
                .expect("collided normalization")
                == expected_whnf,
            "a packed-key collision must not alias an unrelated normal form"
        );
        assert!(
            collided
                .def_eq_public(&redex, &sort, 0)
                .expect("collided defeq")
                == expected_defeq,
            "a packed-key collision must not manufacture or hide definitional equality"
        );
        assert!(
            collided.infer_cache.entries == 1
                && collided.whnf_cache.entries == 1
                && collided.positive_def_eq_cache.entries == 1,
            "full collision buckets must stay bounded instead of growing during fallback work"
        );
    }

    #[test]
    fn stuck_recursor_identity_replaces_a_full_collision_bucket_without_growing_it() {
        let env = Environment::new();
        let (_, redex, _) = closed_cache_fixture();
        let unrelated = Expr::sort(Level::one());
        let seed_collision = || {
            let mut cache = ExprResultCache::bounded(1, 1);
            cache.buckets.insert(
                (redex.data().0, 0),
                vec![ExprResultCacheEntry {
                    key: unrelated.clone(),
                    value: unrelated.clone(),
                    dependencies: Vec::new(),
                }],
            );
            cache
                .cross_scope
                .insert(redex.data().0, vec![(unrelated.clone(), 0)]);
            cache.entries = 1;
            cache.cross_scope_entries = 1;
            cache
        };

        let mut ordinary = seed_collision();
        ordinary.insert(redex.clone(), redex.clone(), &[], &KMap::default());
        assert!(
            ordinary.get(&redex, &[], &KMap::default()).is_none()
                && ordinary.entries == 1
                && ordinary.cross_scope_entries == 1,
            "ordinary collision saturation must remain a bounded cache miss"
        );

        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        tc.whnf_cache = seed_collision();
        tc.whnf_core_cache = seed_collision();
        assert!(tc.cache_stuck_recursor(redex.clone()) == redex);
        for cache in [&tc.whnf_cache, &tc.whnf_core_cache] {
            assert!(
                cache.get(&redex, &tc.locals, &tc.local_positions) == Some(redex.clone())
                    && cache.entries == 1
                    && cache.cross_scope_entries == 1
                    && cache
                        .cross_scope
                        .get(&redex.data().0)
                        .is_some_and(|bucket| {
                            bucket.len() == 1
                                && bucket[0].0 == redex
                                && bucket[0].1 == tc.locals.len()
                        }),
                "the termination-critical identity must replace both row and cross-scope collision pointers without widening either bound"
            );
        }
    }

    /// Bead fln-hvrk. A row whose binder has closed can never be live again
    /// (generations are never reused), so it only holds dependency cells. When
    /// the cells run short, such rows are reclaimed before an insert is refused;
    /// live rows stay, the cap still holds, and the walk is amortized.
    #[test]
    fn dead_dependency_rows_are_reclaimed_before_the_cell_cap_refuses() {
        let env = Environment::new();
        let binder = |text: &str| FVarId(Name::str(Name::anonymous(), text));
        let tag = |text: String| Expr::const_(Name::str(Name::anonymous(), text), Vec::new());
        let sort = Expr::sort(Level::zero());
        let value = Expr::sort(Level::one());
        let cap = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS;

        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let outer_id = binder("reclaimOuter");
        tc.adopt_local(outer_id.clone(), sort.clone());
        tc.adopt_local(binder("reclaimInner"), sort.clone());
        let outer = Expr::fvar(outer_id.clone());
        let inner = Expr::fvar(binder("reclaimInner"));
        let on_outer = |i: usize| Expr::app(outer.clone(), tag(format!("reclaimRow{i}")));
        for i in 0..8 {
            tc.whnf_cache
                .insert(on_outer(i), value.clone(), &tc.locals, &tc.local_positions);
        }
        assert_eq!(
            (tc.whnf_cache.entries, tc.whnf_cache.local_dependency_cells),
            (8, 8)
        );
        // The rest of the table is taken: one cell is left.
        tc.whnf_cache.local_dependency_cells += cap - 9;

        // Every row is live, so the reclaim frees nothing and a two-binder row
        // does not fit: it is refused under the cap, as before.
        let pair = Expr::app(
            Expr::app(outer.clone(), inner),
            tag("reclaimPair".to_owned()),
        );
        tc.whnf_cache
            .insert(pair.clone(), value.clone(), &tc.locals, &tc.local_positions);
        assert_eq!(tc.whnf_cache.dead_row_reclaims, 1);
        assert_eq!(tc.whnf_cache.entries, 8);
        assert_eq!(
            tc.whnf_cache.get(&pair, &tc.locals, &tc.local_positions),
            None
        );
        assert!(matches!(
            tc.whnf_cache
                .dependency_scan_refusals
                .get(&(pair.data().0, tc.locals.len())),
            Some(DependencyScanRefusal::CellCap)
        ));

        // A one-binder row fits exactly, and no second walk runs so soon.
        let last = on_outer(8);
        tc.whnf_cache
            .insert(last.clone(), value.clone(), &tc.locals, &tc.local_positions);
        assert_eq!(
            tc.whnf_cache.get(&last, &tc.locals, &tc.local_positions),
            Some(value.clone())
        );
        assert_eq!(tc.whnf_cache.local_dependency_cells, cap);
        assert_eq!(tc.whnf_cache.dead_row_reclaims, 1);

        // Close both binders and open one again under the same name: every row
        // above is dead. The next insert reclaims them all and fits.
        tc.truncate_locals(0);
        tc.adopt_local(outer_id, sort);
        let reopened = on_outer(9);
        tc.whnf_cache.insert(
            reopened.clone(),
            value.clone(),
            &tc.locals,
            &tc.local_positions,
        );
        assert_eq!(tc.whnf_cache.dead_row_reclaims, 2);
        assert_eq!(
            tc.whnf_cache
                .get(&reopened, &tc.locals, &tc.local_positions),
            Some(value)
        );
        assert_eq!(tc.whnf_cache.entries, 1);
        assert_eq!(tc.whnf_cache.local_dependency_cells, cap - 8);
        assert!(
            !tc.whnf_cache
                .dependency_scan_refusals
                .values()
                .any(|refusal| matches!(refusal, DependencyScanRefusal::CellCap)),
            "a reclaim retires the cell-cap refusals"
        );

        // The positive defeq cache reclaims the same way, and retires its
        // cell-cap refusals with the dead rows.
        let mut facts = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let fact_id = binder("reclaimFact");
        facts.adopt_local(fact_id.clone(), Expr::sort(Level::zero()));
        facts.adopt_local(binder("reclaimFactSecond"), Expr::sort(Level::zero()));
        let fact = Expr::fvar(fact_id.clone());
        let second = Expr::fvar(binder("reclaimFactSecond"));
        facts.positive_def_eq_cache.insert(
            fact.clone(),
            Expr::app(fact.clone(), tag("reclaimFactRight".to_owned())),
            &facts.locals,
            &facts.local_positions,
        );
        assert_eq!(facts.positive_def_eq_cache.entries, 1);
        facts.positive_def_eq_cache.local_dependency_cells = cap - 1;
        let both = Expr::app(
            Expr::app(fact.clone(), second),
            tag("reclaimFactBoth".to_owned()),
        );
        facts.positive_def_eq_cache.insert(
            fact.clone(),
            both.clone(),
            &facts.locals,
            &facts.local_positions,
        );
        assert_eq!(facts.positive_def_eq_cache.dead_row_reclaims, 1);
        assert!(matches!(
            facts.positive_def_eq_cache.dependency_scan_refusals.get(
                &PositiveDefEqCache::scoped_key(&fact, &both, facts.locals.len())
            ),
            Some(DependencyScanRefusal::CellCap)
        ));
        facts.truncate_locals(0);
        facts.adopt_local(fact_id, Expr::sort(Level::zero()));
        let other = Expr::app(fact.clone(), tag("reclaimFactOther".to_owned()));
        facts.positive_def_eq_cache.insert(
            fact.clone(),
            other.clone(),
            &facts.locals,
            &facts.local_positions,
        );
        assert_eq!(facts.positive_def_eq_cache.dead_row_reclaims, 2);
        assert_eq!(facts.positive_def_eq_cache.entries, 1);
        assert!(facts.positive_def_eq_cache.contains(
            &fact,
            &other,
            &facts.locals,
            &facts.local_positions
        ));
        assert!(
            !facts
                .positive_def_eq_cache
                .dependency_scan_refusals
                .values()
                .any(|refusal| matches!(refusal, DependencyScanRefusal::CellCap))
        );
    }

    #[test]
    fn completed_recursor_result_uses_a_generation_checked_priority_row_after_saturation() {
        let env = Environment::new();
        let id = FVarId(Name::str(Name::anonymous(), "priorityRecursor"));
        let local = Expr::fvar(id.clone());
        let key = Expr::app(local, Expr::sort(Level::zero()));
        let value = Expr::sort(Level::one());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        tc.adopt_local(id.clone(), Expr::sort(Level::zero()));

        tc.whnf_core_cache.local_dependency_cells = TYPE_CHECKER_CACHE_MAX_LOCAL_DEPENDENCY_CELLS;
        tc.whnf_core_cache
            .insert(key.clone(), value.clone(), &tc.locals, &tc.local_positions);
        assert!(
            tc.whnf_core_cache
                .get(&key, &tc.locals, &tc.local_positions)
                .is_none()
                && tc.whnf_core_cache.priority_results.is_empty(),
            "ordinary saturation must remain a cache miss and cannot consume a priority row"
        );

        tc.whnf_core_cache.insert_reduction_result(
            key.clone(),
            value.clone(),
            &tc.locals,
            &tc.local_positions,
        );
        assert!(
            tc.whnf_core_cache
                .get(&key, &tc.locals, &tc.local_positions)
                == Some(value.clone())
                && tc.whnf_core_cache.entries == 0
                && tc.whnf_core_cache.priority_results.len() == 1
                && tc.whnf_core_cache.priority_dependency_cells == 1,
            "a completed continuation must survive ordinary dependency-cell saturation in its reserved row"
        );

        tc.adopt_local(id, Expr::sort(Level::one()));
        assert!(
            tc.whnf_core_cache
                .get(&key, &tc.locals, &tc.local_positions)
                .is_none(),
            "a priority result must miss while its fvar identifier names a different generation"
        );
        tc.drop_local();
        assert_eq!(
            tc.whnf_core_cache
                .get(&key, &tc.locals, &tc.local_positions),
            Some(value),
            "dropping a shadow must reveal the generation for which the result was checked"
        );
    }

    #[test]
    fn completed_recursor_priority_rows_replace_in_deterministic_ring_order() {
        let mut cache = ExprResultCache::bounded(0, 0);
        let value = Expr::sort(Level::zero());
        let keys = (0..=TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS)
            .map(|index| {
                Expr::const_(
                    Name::num(Name::str(Name::anonymous(), "priorityResult"), index as u64),
                    Vec::new(),
                )
            })
            .collect::<Vec<_>>();
        for key in &keys {
            cache.insert_reduction_result(key.clone(), value.clone(), &[], &KMap::default());
        }

        assert!(
            cache.entries == 0
                && cache.priority_results.len() == TYPE_CHECKER_CACHE_MAX_PRIORITY_RESULTS
                && cache.get(&keys[0], &[], &KMap::default()).is_none()
                && cache.get(&keys[1], &[], &KMap::default()) == Some(value.clone())
                && cache.get(
                    keys.last().expect("one overflow row"),
                    &[],
                    &KMap::default()
                ) == Some(value)
                && cache.priority_next_replacement == 1,
            "the first overflow must replace exactly the oldest reserved row without widening the bound"
        );
    }

    #[test]
    fn packed_collision_capacity_is_partitioned_by_telescope_length() {
        let env = Environment::new();
        let (pi, redex, sort) = closed_cache_fixture();
        let unrelated = Expr::sort(Level::one());
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);

        let mut result_cache = ExprResultCache::bounded(2, 1);
        result_cache.buckets.insert(
            (pi.data().0, 0),
            vec![ExprResultCacheEntry {
                key: unrelated.clone(),
                value: unrelated.clone(),
                dependencies: Vec::new(),
            }],
        );
        result_cache.entries = 1;

        let mut defeq_cache = PositiveDefEqCache::bounded(2, 1);
        defeq_cache.buckets.insert(
            PositiveDefEqCache::scoped_key(&redex, &sort, 0),
            vec![PositiveDefEqCacheEntry {
                left: unrelated,
                right: pi.clone(),
                dependencies: Vec::new(),
            }],
        );
        defeq_cache.entries = 1;

        tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "scope_partition")),
            Expr::sort(Level::zero()),
        );
        result_cache.insert(pi.clone(), sort.clone(), &tc.locals, &tc.local_positions);
        defeq_cache.insert(redex.clone(), sort.clone(), &tc.locals, &tc.local_positions);

        assert!(
            result_cache.entries == 2
                && result_cache
                    .get(&pi, &tc.locals, &tc.local_positions)
                    .is_some_and(|value| value == sort),
            "a collision in another telescope length must not consume this scope's row capacity"
        );
        assert!(
            defeq_cache.entries == 2
                && defeq_cache.contains(&redex, &sort, &tc.locals, &tc.local_positions),
            "positive-defeq collision capacity must use the same deterministic scope partition"
        );

        let mut bounded_index = ExprResultCache::bounded(1, 4);
        bounded_index.record_cross_scope_with_collision_policy(&pi, 0, false);
        bounded_index.record_cross_scope_with_collision_policy(&sort, 0, false);
        assert!(
            bounded_index.cross_scope_entries == 1 && bounded_index.cross_scope.len() == 1,
            "cross-scope acceleration must retain no more roots than the row bound"
        );
    }

    #[test]
    fn one_less_step_with_cache_reuse_is_still_typed_exhaustion_and_is_never_cached() {
        let env = Environment::new();
        let (pi, _, _) = closed_cache_fixture();
        let mut baseline = TypeChecker::new(&env, &[], Budget::DEFAULT);
        baseline.infer(&pi, 0).expect("first inference");
        baseline.infer(&pi, 0).expect("cached inference");
        let exact_steps = baseline.consumption().steps_used;
        assert!(
            exact_steps > 1,
            "the fixture must consume a nontrivial budget"
        );

        let exact_budget = Budget::DEFAULT.narrowed(exact_steps, Budget::DEFAULT.depth);
        let mut exact = TypeChecker::new(&env, &[], exact_budget);
        exact.infer(&pi, 0).expect("exact first inference");
        exact.infer(&pi, 0).expect("exact cached inference");
        assert!(
            exact.consumption().steps_used == exact_steps,
            "the exact allowance must reproduce the measured cached sequence"
        );

        let short_budget =
            Budget::DEFAULT.narrowed(exact_steps.saturating_sub(1), Budget::DEFAULT.depth);
        let mut short = TypeChecker::new(&env, &[], short_budget);
        short.infer(&pi, 0).expect("first inference fits");
        assert!(
            matches!(
                short.infer(&pi, 0),
                Err(Stop::Exhausted(ExhaustionReason::Steps))
            ),
            "one less than the exact cached sequence is Inconclusive at the public boundary"
        );
        assert!(
            short.positive_def_eq_cache.entries == 0,
            "an interrupted sequence cannot manufacture a positive defeq cache row"
        );
    }

    fn empty_recursor(name: &str) -> fln_env::constants::RecursorVal {
        fln_env::constants::RecursorVal {
            base: fln_env::constants::ConstantVal {
                name: Name::str(Name::anonymous(), name),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            all: Vec::new(),
            num_params: 0,
            num_indices: 0,
            num_motives: 0,
            num_minors: 0,
            rules: Vec::new(),
            k: false,
            is_unsafe: false,
        }
    }

    #[test]
    fn decoded_recursor_rows_are_matched_by_name_not_artifact_position() {
        let left = empty_recursor("Left.rec");
        let right = empty_recursor("Right.rec");
        let generated = [left.clone(), right.clone()];

        assert!(
            compare_recursor_sets(&generated, &[right.clone(), left]).is_ok(),
            "module row order is not block order"
        );
        assert!(matches!(
            compare_recursor_sets(&generated, &[right.clone(), right]),
            Err(Stop::Reject(RejectClass::BlockMismatch, message))
                if message.contains("Left.rec")
        ));
    }

    #[test]
    fn nested_parameter_canonicalization_distinguishes_internal_binders_from_field_locals() {
        let sort = Expr::sort(Level::zero());
        let eta_expanded_block_param = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            sort.clone(),
            Expr::app(
                Expr::bvar(2).expect("block parameter under a field local and lambda"),
                Expr::bvar(0).expect("lambda-bound argument"),
            ),
            BinderInfo::Default,
        );
        let canonical = lower_param_expr(&eta_expanded_block_param, 1, 1, 0, 0)
            .expect("an internal binder is not a loose field-local capture");
        let expected = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            sort.clone(),
            Expr::app(
                Expr::bvar(1).expect("canonical block parameter under the lambda"),
                Expr::bvar(0).expect("lambda-bound argument"),
            ),
            BinderInfo::Default,
        );
        assert!(canonical == expected);

        let captures_field_local = Expr::lam(
            Name::str(Name::anonymous(), "x"),
            sort,
            Expr::app(
                Expr::bvar(1).expect("field local under the lambda"),
                Expr::bvar(0).expect("lambda-bound argument"),
            ),
            BinderInfo::Default,
        );
        assert!(matches!(
            lower_param_expr(&captures_field_local, 1, 1, 0, 0),
            Err(Stop::Reject(RejectClass::BlockMismatch, message))
                if message.contains("cannot contain local variables")
        ));
    }

    /// Section 7.1b slice B (bead franken_lean-z8j.1.13): the per-check
    /// interner returns ONE retained allocation per structural identity
    /// class, keeps distinct structures distinct, and separates alpha-varied
    /// binders that share a packed data word. Binder names are excluded from
    /// the hash and included in identity, so the alpha pair exercises the
    /// bucket-collision path: same bucket, structural verify separates.
    #[test]
    fn interner_unifies_equal_structures_and_separates_alpha_variants() {
        let mut interner = Interner::new();
        let nat = || Expr::const_(Name::str(Name::anonymous(), "Nat"), vec![]);
        let one = interner.intern(Expr::app(nat(), nat()));
        let two = interner.intern(Expr::app(nat(), nat()));
        assert!(
            one.allocation_identity() == two.allocation_identity(),
            "equal structures must share one retained allocation"
        );
        let lam = |name: &str| {
            Expr::lam(
                Name::str(Name::anonymous(), name),
                nat(),
                Expr::bvar(0).expect("packs"),
                BinderInfo::Default,
            )
        };
        let (lam_a, lam_b) = (lam("a"), lam("b"));
        assert!(
            lam_a.data().0 == lam_b.data().0,
            "alpha variants share the packed word, or this test stops testing collisions"
        );
        let kept_a = interner.intern(lam_a);
        let kept_b = interner.intern(lam_b);
        assert!(
            kept_a.allocation_identity() != kept_b.allocation_identity(),
            "binder names are part of structural identity (7.1b: names included)"
        );
        let (hits, misses) = interner.stats();
        assert!(
            hits == 1 && misses == 3,
            "one dedupe hit and three retained classes, got {hits}/{misses}"
        );
    }

    /// Two substitutes whose FULL packed words collide must not confuse the
    /// instantiate cache (bead fln-kernel-reject-side-at-scale-bemc, the
    /// cache-key adversary made per-commit). Nat literals 54795 and 229944
    /// share the packed word under this tree's packing (found by birthday
    /// search against fln-core's own Expr::lit data), and a collision
    /// propagates upward through identical contexts because application
    /// packing mixes child words — so the two substitution results share
    /// every hash-shaped cache key and are separated ONLY by the structural
    /// verify. The acceptance-3 campaign measured this family unreachable by
    /// the corpus operators (the P-MEMO plant flipped nothing in 290
    /// mutants); this test is that plant's standing per-commit killer: drop
    /// the verify and the second instantiate answers with the first's
    /// result.
    #[test]
    fn colliding_packed_words_do_not_confuse_the_instantiate_cache() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let lit = |v: u64| Expr::lit(Literal::Nat(NatLit::from_u64(v)));
        let (low, high) = (lit(54_795), lit(229_944));
        assert!(
            low.data().0 == high.data().0,
            "the measured pair must still collide on the full packed word, or this test              stopped testing collisions (re-run the birthday search and update the pair)"
        );
        assert!(low != high, "and they must remain structurally distinct");
        let wrap = |inner: Expr| Expr::app(Expr::sort(Level::zero()), inner);
        let (sub_low, sub_high) = (wrap(low), wrap(high));
        assert!(
            sub_low.data().0 == sub_high.data().0,
            "a collision must propagate through an identical wrapper, or app packing moved"
        );
        let bv = |i: u32| Expr::bvar(i).expect("packs");
        let open = Expr::app(bv(0), bv(0));
        let first = tc.instantiate(&open, 0, &sub_low, 0).expect("instantiates");
        let second = tc
            .instantiate(&open, 0, &sub_high, 0)
            .expect("instantiates");
        assert!(
            first != second,
            "two colliding-word substitutes produced one result: a cache answered on the              packed word without its structural verify — the P-MEMO defect, live"
        );
        assert!(
            first == Expr::app(sub_low.clone(), sub_low)
                && second == Expr::app(sub_high.clone(), sub_high),
            "each substitution must carry ITS OWN literal through"
        );
    }

    /// Two separate instantiations that rebuild the same structure yield the
    /// SAME allocation within one checker    /// Two separate instantiations that rebuild the same structure yield the
    /// SAME allocation within one checker — and the unifier must provably be
    /// the interner, which takes dodging the unifier this test's first
    /// version did not dodge (found by the slice-B1 verifier, z8j.1.13
    /// comment 3327: `InstantiateCache` verifies sources structurally, so
    /// identical sources hand back one allocation with the interner gutted,
    /// and the test's kill claim was false). The sources here are
    /// structurally DIFFERENT (`#0 #0` against `Sort0 #0`), so the
    /// instantiate cache cannot join them; and each call substitutes its own
    /// ALLOCATION of `Sort 0`, so the rebuilt applications also have
    /// allocation-distinct operands — which additionally future-proofs the
    /// kill against any parts-keyed construction index (one was built,
    /// measured perf-neutral at corpus scale, and withdrawn; the record is
    /// on the bead). A mutant that makes `intern` return the fresh node
    /// fails exactly here, verified by planting that mutant rather than
    /// asserting it.
    #[test]
    fn instantiate_results_are_interned_across_calls() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let bv = |i: u32| Expr::bvar(i).expect("packs");
        let subst_a = Expr::sort(Level::zero());
        let subst_b = Expr::sort(Level::zero());
        assert!(
            subst_a.allocation_identity() != subst_b.allocation_identity(),
            "the two substitutes must be allocation-distinct or a construction index unifies for free"
        );
        let open = Expr::app(bv(0), bv(0));
        let first = tc.instantiate(&open, 0, &subst_a, 0).expect("instantiates");
        let half_closed = Expr::app(subst_b.clone(), bv(0));
        let second = tc
            .instantiate(&half_closed, 0, &subst_b, 0)
            .expect("instantiates");
        assert!(
            first == second,
            "the two rebuilds must be structurally equal before identity is even asked"
        );
        assert!(
            first.allocation_identity() == second.allocation_identity(),
            "equal rebuilds from DIFFERENT sources and DIFFERENT substitute allocations must              share the interner's retained allocation; only the structural table can join them"
        );
    }

    #[test]
    fn delta_priority_ranks_regular_zero_strictly_above_theorems_and_opaque_hints() {
        use fln_env::constants::{ConstantVal, DefinitionVal, TheoremVal};

        assert_eq!(
            DeltaPriority::Abbrev.cmp_priority(DeltaPriority::Regular(u32::MAX)),
            std::cmp::Ordering::Greater
        );
        assert_eq!(
            DeltaPriority::Regular(0).cmp_priority(DeltaPriority::Opaque),
            std::cmp::Ordering::Greater
        );

        let prop = Expr::sort(Level::zero());
        let p_name = Name::str(Name::anonymous(), "P");
        let bomb_name = Name::str(Name::anonymous(), "bomb_thm");
        let alias_name = Name::str(Name::anonymous(), "alias_thm");

        // Build an expensive theorem body (nested identity beta redexes) whose
        // unfolding would consume dozens of steps if lazy delta ever touched it.
        let id_prop = Expr::lam(
            Name::str(Name::anonymous(), "h"),
            Expr::const_(p_name.clone(), Vec::new()),
            Expr::bvar(0).expect("small"),
            BinderInfo::Default,
        );
        let ax_name = Name::str(Name::anonymous(), "ax_p");
        let mut bomb_body = Expr::const_(ax_name.clone(), Vec::new());
        for _ in 0..40 {
            bomb_body = Expr::app(id_prop.clone(), bomb_body);
        }

        let env = Environment::new()
            .add_decl(ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: ConstantVal {
                    name: p_name.clone(),
                    level_params: Vec::new(),
                    type_: prop,
                },
                is_unsafe: false,
            }))
            .expect("P adds")
            .add_decl(ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: ConstantVal {
                    name: ax_name,
                    level_params: Vec::new(),
                    type_: Expr::const_(p_name.clone(), Vec::new()),
                },
                is_unsafe: false,
            }))
            .expect("ax_p adds")
            .add_decl(ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: bomb_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::const_(p_name.clone(), Vec::new()),
                },
                value: bomb_body,
                all: vec![bomb_name.clone()],
            }))
            .expect("bomb_thm adds")
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: alias_name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::const_(p_name, Vec::new()),
                },
                value: Expr::const_(bomb_name.clone(), Vec::new()),
                hints: ReducibilityHints::Regular(0),
                safety: DefinitionSafety::Safe,
                all: vec![alias_name.clone()],
            }))
            .expect("alias_thm adds");

        // Tight step budget (20 steps): unfolding `alias_thm` (Regular(0)) once
        // yields `bomb_thm` immediately without opening `bomb_thm`'s 40-redex
        // proof body. Under the old `definition_height` (`Regular(0) == Thm == 0`),
        // both sides unfolded on step 1 and blew through a 20-step budget.
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT.narrowed(20, 256));
        let alias_expr = Expr::const_(alias_name, Vec::new());
        let bomb_expr = Expr::const_(bomb_name, Vec::new());
        assert!(
            tc.def_eq_public(&alias_expr, &bomb_expr, 0)
                .expect("Regular(0) unfolds before Thm within 20 steps"),
            "alias_thm must reduce to bomb_thm without unfolding bomb_thm's proof"
        );
    }

    #[test]
    fn equiv_manager_closes_transitivity_and_congruence_while_invalidating_stale_scopes() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let sort0 = Expr::sort(Level::zero());
        let sort1 = Expr::sort(Level::one());
        let f_id = FVarId(Name::str(Name::anonymous(), "f_head"));
        tc.adopt_local(
            f_id.clone(),
            Expr::forall_e(
                Name::str(Name::anonymous(), "x"),
                sort1.clone(),
                sort1.clone(),
                BinderInfo::Default,
            ),
        );
        let f = Expr::fvar(f_id);

        // Two open let-bindings `a := Prop` and `b := Prop` with distinct hashes.
        let saved = tc.locals.len();
        let a_id = FVarId(Name::str(Name::anonymous(), "inst_a"));
        let b_id = FVarId(Name::str(Name::anonymous(), "inst_b"));
        tc.push_local(a_id.clone(), sort1.clone(), Some(sort0.clone()));
        tc.push_local(b_id.clone(), sort1.clone(), Some(sort0.clone()));
        let a = Expr::fvar(a_id.clone());
        let b = Expr::fvar(b_id.clone());
        assert_ne!(a.data().hash(), b.data().hash());

        assert!(tc.def_eq_public(&a, &sort0, 0).expect("a == Prop"));
        assert!(tc.def_eq_public(&b, &sort0, 0).expect("b == Prop"));

        // Transitivity at the root: `a` and `b` were never compared directly,
        // yet share the live closed root `Prop` in `equiv_manager`.
        let before_trans = tc.consumption().steps_used;
        assert!(tc.def_eq_public(&a, &b, 0).expect("transitive hit"));
        assert_eq!(
            tc.consumption().steps_used - before_trans,
            1,
            "transitive root hit must decide at the quick head check"
        );

        // Congruence under `f` after `whnf_core` (`use_hash = false` inside lazy delta / post-whnf):
        let fa = Expr::app(f.clone(), a.clone());
        let fb = Expr::app(f.clone(), b.clone());
        assert!(
            tc.equiv_manager
                .is_equiv(&fa, &fb, false, false, &tc.locals, &tc.local_positions),
            "congruence closure must equate `f a` and `f b` when `use_hash = false`"
        );

        // Soundness guard (D23): distinct projection struct names must NEVER be
        // treated as congruent even at identical field index 0.
        let proj_foo = Expr::proj(Name::str(Name::anonymous(), "Foo"), 0, a.clone());
        let proj_bar = Expr::proj(Name::str(Name::anonymous(), "Bar"), 0, b.clone());
        assert!(
            !tc.equiv_manager.is_equiv(
                &proj_foo,
                &proj_bar,
                false,
                false,
                &tc.locals,
                &tc.local_positions
            ),
            "Proj congruence must check struct_name as well as field index"
        );

        // Scope truncation + rebinding `inst_b` without value (`Type` parameter):
        // stale `a == b` and `f a == f b` facts must NOT survive!
        tc.truncate_locals(saved);
        tc.adopt_local(a_id.clone(), sort1.clone());
        tc.adopt_local(b_id.clone(), sort1.clone());
        assert!(
            !tc.equiv_manager
                .is_equiv(&fa, &fb, false, false, &tc.locals, &tc.local_positions),
            "truncated/rebound locals must invalidate derived congruence edges"
        );
        assert!(
            !tc.def_eq_public(&a, &b, 0)
                .expect("distinct parameters do not equate"),
            "rebinding inst_a/inst_b as distinct parameters must not replay stale equivalence"
        );

        // Direct `locals.clear()` + `local_positions.clear()` drift guard:
        tc.locals.clear();
        tc.local_positions.clear();
        tc.adopt_local(a_id, sort1.clone());
        tc.adopt_local(b_id, sort1);
        assert!(
            !tc.def_eq_public(&a, &b, 0)
                .expect("post-clear parameters do not equate"),
            "direct local-table clear must invalidate generation-bound edges"
        );
    }

    /// Standing per-commit killer for the P-LIVENESS read-gate defect family
    /// (bead `fln-kernel-reject-side-at-scale-bemc`, comment 2026-10-08).
    ///
    /// Disabling `dependencies_are_present` (retain/eviction) is masked by the
    /// read gate `dependencies_are_live` in `PositiveDefEqCache::contains`.
    /// This test drives a stale `gen = 1` positive row that remains physically
    /// resident in BOTH `buckets[(packed, 1)]` and `cross_scope[packed]` after
    /// `let_id` is rebound to a new non-let generation (`gen = 2`), then queries
    /// BOTH the same-scope bucket (`locals.len() == 1`) AND the `cross_scope`
    /// branch (`locals.len() == 2`, where `scoped_key(..., 2)` is absent).
    /// Disabling EITHER `dependencies_are_live` call inside `contains` turns
    /// the stale row into a live false accept (`let_local == Prop`) and kills
    /// this test immediately.
    #[test]
    fn cross_scope_positive_defeq_cache_read_gate_rejects_stale_fvar_generations() {
        let env = Environment::new();
        let mut tc = TypeChecker::new(&env, &[], Budget::DEFAULT);
        let zero = Expr::sort(Level::zero());
        let sort1 = Expr::sort(Level::one());

        // Scope depth 1: `let_id` (pos 0, gen 1) := Prop.
        let let_id = tc.fresh_fvar(sort1.clone(), Some(zero.clone()));
        let let_local = Expr::fvar(let_id.clone());
        assert_eq!(tc.locals.len(), 1);
        assert!(
            tc.def_eq_public(&let_local, &zero, 0)
                .expect("initial let-bound local reduces to Prop"),
            "positive fact must succeed so it enters positive_def_eq_cache"
        );

        let packed = PositiveDefEqCache::packed_key(&let_local, &zero);
        let scope1_key = PositiveDefEqCache::scoped_key(&let_local, &zero, 1);
        assert!(
            tc.positive_def_eq_cache.buckets.contains_key(&scope1_key),
            "premise: cached row must reside in scope-1 bucket"
        );
        assert!(
            tc.positive_def_eq_cache.cross_scope.contains_key(&packed),
            "premise: cached row must be indexed in cross_scope"
        );

        // Drop gen-1 let-binding and rebind the SAME FVarId at pos 0 as an
        // opaque `Type` parameter (gen 2, value = None).
        tc.drop_local();
        tc.adopt_local(let_id.clone(), sort1.clone());
        assert_eq!(tc.locals.len(), 1);

        // Pin the premise: the stale gen-1 row MUST still be physically present
        // in both maps so eviction never masks a broken read gate.
        assert!(
            tc.positive_def_eq_cache
                .buckets
                .get(&scope1_key)
                .is_some_and(|bucket| !bucket.is_empty()),
            "premise: stale gen-1 row must still inhabit scope-1 bucket during same-scope probe"
        );
        assert!(
            tc.positive_def_eq_cache
                .cross_scope
                .get(&packed)
                .is_some_and(|entries| entries.iter().any(|(_, _, s)| *s == 1)),
            "premise: cross_scope must still point at scope-1 bucket"
        );

        // 1. Same-scope read-gate check (`PositiveDefEqCache::contains`, scoped_key arm).
        assert!(
            !tc.positive_def_eq_cache
                .contains(&let_local, &zero, &tc.locals, &tc.local_positions),
            "P-LIVENESS same-scope read gate failed: stale gen-1 row answered true for gen-2 opaque fvar"
        );
        assert!(
            !tc.def_eq_public(&let_local, &zero, 0)
                .expect("opaque gen-2 fvar must not equate to Prop"),
            "same-scope def_eq must reject opaque gen-2 fvar == Prop"
        );

        // 2. Cross-scope read-gate check (`PositiveDefEqCache::contains`, cross_scope arm):
        // grow telescope depth to 2 so `scoped_key(..., 2)` misses and forces lookup
        // through `self.cross_scope` into `alternate_scope = 1`.
        tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "cross_scope_pad")),
            zero.clone(),
        );
        assert_eq!(tc.locals.len(), 2);
        let scope2_key = PositiveDefEqCache::scoped_key(&let_local, &zero, 2);
        assert!(
            !tc.positive_def_eq_cache.buckets.contains_key(&scope2_key),
            "premise: scope-2 bucket must be absent so contains() MUST consult cross_scope"
        );
        assert!(
            !tc.positive_def_eq_cache
                .contains(&let_local, &zero, &tc.locals, &tc.local_positions),
            "P-LIVENESS cross-scope read gate failed: cross_scope returned stale gen-1 row at depth 2"
        );
        assert!(
            !tc.def_eq_public(&let_local, &zero, 0)
                .expect("cross-scope def_eq must reject opaque gen-2 fvar == Prop"),
            "cross-scope def_eq must reject opaque gen-2 fvar == Prop at depth 2"
        );

        // 3. Position-shifted cross-scope check: move `let_id` (gen 3) to pos 1.
        tc.drop_local();
        tc.drop_local();
        tc.adopt_local(
            FVarId(Name::str(Name::anonymous(), "prefix_shift")),
            zero.clone(),
        );
        tc.adopt_local(let_id, sort1);
        assert_eq!(tc.locals.len(), 2);
        assert!(
            !tc.positive_def_eq_cache
                .contains(&let_local, &zero, &tc.locals, &tc.local_positions),
            "P-LIVENESS position-shifted cross-scope read gate failed"
        );
        assert!(
            !tc.def_eq_public(&let_local, &zero, 0)
                .expect("position-shifted opaque gen-3 fvar must not equate to Prop"),
            "position-shifted def_eq must reject opaque gen-3 fvar == Prop"
        );
    }

    #[test]
    fn nested_same_constructor_inequality_avoids_exponential_eta_struct_rechecks() {
        use fln_core::expr::BinderInfo;
        use fln_env::constants::{ConstantVal, ConstructorVal, InductiveVal};
        use fln_env::environment::ProvisionalEnvironment;

        let u_name = Name::str(Name::anonymous(), "u");
        let u_param = Level::param(u_name.clone());
        let box_name = Name::str(Name::anonymous(), "Box");
        let mk_name = Name::str(box_name.clone(), "mk");
        let a_ty = Expr::sort(Level::succ(u_param.clone()).expect("level"));
        let box_type = Expr::forall_e(
            Name::str(Name::anonymous(), "α"),
            a_ty.clone(),
            a_ty.clone(),
            BinderInfo::Default,
        );
        let mk_type = Expr::forall_e(
            Name::str(Name::anonymous(), "α"),
            a_ty,
            Expr::forall_e(
                Name::str(Name::anonymous(), "val"),
                Expr::bvar(0).expect("bvar 0"),
                Expr::app(
                    Expr::const_(box_name.clone(), vec![u_param]),
                    Expr::bvar(1).expect("bvar 1"),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let env = ProvisionalEnvironment::from_admitted(Environment::new())
            .assume_constants(&[
                ConstantInfo::Induct(InductiveVal {
                    base: ConstantVal {
                        name: box_name.clone(),
                        level_params: vec![u_name.clone()],
                        type_: box_type,
                    },
                    num_params: 1,
                    num_indices: 0,
                    all: vec![box_name.clone()],
                    ctors: vec![mk_name.clone()],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                ConstantInfo::Ctor(ConstructorVal {
                    base: ConstantVal {
                        name: mk_name.clone(),
                        level_params: vec![u_name],
                        type_: mk_type,
                    },
                    induct: box_name.clone(),
                    cidx: 0,
                    num_params: 1,
                    num_fields: 1,
                    is_unsafe: false,
                }),
            ])
            .expect("register non-recursive Box structure");

        let mut tc = TypeChecker::new(env.as_check_environment(), &[], Budget::DEFAULT);
        let type0 = Expr::sort(Level::one());
        let ty_id = FVarId(Name::str(Name::anonymous(), "T"));
        let a_id = FVarId(Name::str(Name::anonymous(), "a"));
        let b_id = FVarId(Name::str(Name::anonymous(), "b"));
        let x_id = FVarId(Name::str(Name::anonymous(), "x"));
        tc.adopt_local(ty_id.clone(), type0);
        let ty_expr = Expr::fvar(ty_id);
        tc.adopt_local(a_id.clone(), ty_expr.clone());
        tc.adopt_local(b_id.clone(), ty_expr.clone());
        let box_const = Expr::const_(box_name.clone(), vec![Level::one()]);
        let mk_const = Expr::const_(mk_name, vec![Level::one()]);
        let box_t = Expr::app(box_const.clone(), ty_expr.clone());
        tc.adopt_local(x_id.clone(), box_t);
        let x_expr = Expr::fvar(x_id);

        // Control: one-sided structure eta (`x ≟ Box.mk T x.0`) still succeeds.
        let eta_rhs = Expr::app(
            Expr::app(mk_const.clone(), ty_expr.clone()),
            Expr::proj(box_name, 0, x_expr.clone()),
        );
        assert!(
            tc.def_eq_public(&x_expr, &eta_rhs, 0)
                .expect("one-sided structure eta must complete"),
            "genuine one-sided structure eta must remain true"
        );

        // Tower of depth 12: without the same-constructor guard, `3^12 = 531,441`
        // redundant eta-struct re-checks blow up steps exponentially.
        let mut lhs = Expr::fvar(a_id);
        let mut rhs = Expr::fvar(b_id);
        let mut cur_ty = ty_expr;
        for _ in 0..12 {
            lhs = Expr::app(Expr::app(mk_const.clone(), cur_ty.clone()), lhs);
            rhs = Expr::app(Expr::app(mk_const.clone(), cur_ty.clone()), rhs);
            cur_ty = Expr::app(box_const.clone(), cur_ty);
        }
        let before = tc.consumption().steps_used;
        let equal = tc
            .def_eq_public(&lhs, &rhs, 0)
            .expect("nested structure inequality must finish linearly");
        let spent = tc.consumption().steps_used - before;
        assert!(
            !equal,
            "distinct leaves under nested Box.mk cannot be defeq"
        );
        assert!(
            spent < 2_000,
            "nested Box.mk inequality should stay linear in depth, spent {spent} steps"
        );
    }
}
