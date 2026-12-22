//! Unified DBSP Z-Set Differential Dataflow Incremental View Engine
//! (Ambition Round 4 S2; Graveyard §8.15; bead `fln-rc1218-bridge-program-gtxv.51`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Represents every declaration-plane
//! mutation committed to `fln-ledger` as a canonical signed Z-set delta
//! `ΔD ∈ Z[K]` (integer-weighted multiset where `+1` is insertion, `-1` is
//! deletion/retraction, and zero-weight keys are canonically pruned), and
//! maintains derived views (`CompiledDTree` postings, Bloodhound Loogle
//! indexes, Folio cross-references, Lantern reverse-refs) in `O(|ΔD|)` via
//! exact linear & bilinear DBSP chain-rule operators:
//!
//! `Δ(A ⋈ B) = (ΔA ⋈ B_prev) + (A_prev ⋈ ΔB) + (ΔA ⋈ ΔB)`
//!
//! Guaranteeing exact algebraic isomorphism:
//! `integrate(inc_op(Δinput)) == full_op(integrate(Δinput))` on every edit!

use std::collections::{BTreeMap, BTreeSet};

use fln_hash::domain::{Digest, Domain, DomainHasher};

/// Canonical finite ℤ-weighted multiset (`Z-set`) over deterministically
/// ordered keys `K`. Invariant: zero-weight entries are ALWAYS pruned so equal
/// Z-sets have byte-identical canonical maps (FL-INV-01).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZSet<K: Ord> {
    weights: BTreeMap<K, i64>,
}

impl<K: Ord> Default for ZSet<K> {
    fn default() -> Self {
        Self {
            weights: BTreeMap::new(),
        }
    }
}

impl<K: Ord> ZSet<K> {
    pub fn zero() -> Self {
        Self::default()
    }

    pub fn singleton(key: K, weight: i64) -> Self {
        let mut z = Self::zero();
        z.add_weight(key, weight);
        z
    }

    pub fn is_zero(&self) -> bool {
        self.weights.is_empty()
    }

    pub fn support_len(&self) -> usize {
        self.weights.len()
    }

    pub fn weight(&self, key: &K) -> i64 {
        self.weights.get(key).copied().unwrap_or(0)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, i64)> {
        self.weights.iter().map(|(k, &w)| (k, w))
    }

    /// Abelian group point update: `self[key] += delta`, pruning if weight becomes 0.
    pub fn add_weight(&mut self, key: K, delta: i64) {
        if delta == 0 {
            return;
        }
        let next = self.weight(&key).saturating_add(delta);
        if next == 0 {
            self.weights.remove(&key);
        } else {
            self.weights.insert(key, next);
        }
    }

    /// Abelian group addition `self + rhs`.
    pub fn add(&self, rhs: &Self) -> Self
    where
        K: Clone,
    {
        let mut out = self.clone();
        for (k, &w) in &rhs.weights {
            out.add_weight(k.clone(), w);
        }
        out
    }

    /// Abelian group negation `-self`.
    pub fn negate(&self) -> Self
    where
        K: Clone,
    {
        let mut out = Self::zero();
        for (k, &w) in &self.weights {
            out.add_weight(k.clone(), w.saturating_neg());
        }
        out
    }

    /// Abelian group subtraction `self - rhs` (differentiation operator `D`).
    pub fn sub(&self, rhs: &Self) -> Self
    where
        K: Clone,
    {
        let mut out = self.clone();
        for (k, &w) in &rhs.weights {
            out.add_weight(k.clone(), w.saturating_neg());
        }
        out
    }

    /// In-place integration `self += delta` (`I` operator).
    pub fn integrate_in_place(&mut self, delta: &Self)
    where
        K: Clone,
    {
        for (k, &w) in &delta.weights {
            self.add_weight(k.clone(), w);
        }
    }

    /// Linear map/flat_map operator (distributes identically over deltas:
    /// `f^Δ(ΔA) == f(ΔA)`).
    pub fn flat_map<K2: Ord>(&self, mut f: impl FnMut(&K) -> Vec<K2>) -> ZSet<K2> {
        let mut out = ZSet::zero();
        for (k, &w) in &self.weights {
            for k2 in f(k) {
                out.add_weight(k2, w);
            }
        }
        out
    }

    /// Linear filter operator (`filter^Δ(ΔA) == filter(ΔA)`).
    pub fn filter(&self, mut pred: impl FnMut(&K) -> bool) -> Self
    where
        K: Clone,
    {
        let mut out = Self::zero();
        for (k, &w) in &self.weights {
            if pred(k) {
                out.add_weight(k.clone(), w);
            }
        }
        out
    }
}

/// Equi-join over two indexed Z-sets `A: ZSet<(J, V1)>` and `B: ZSet<(J, V2)>`
/// producing `ZSet<(J, V1, V2)>` with multiplied weights `w_a * w_b`.
pub fn zset_equijoin<J: Ord + Clone, V1: Ord + Clone, V2: Ord + Clone>(
    a: &ZSet<(J, V1)>,
    b: &ZSet<(J, V2)>,
) -> ZSet<(J, V1, V2)> {
    if a.is_zero() || b.is_zero() {
        return ZSet::zero();
    }
    let mut b_by_key: BTreeMap<&J, Vec<(&V2, i64)>> = BTreeMap::new();
    for ((j, v2), w2) in b.iter() {
        b_by_key.entry(j).or_default().push((v2, w2));
    }
    let mut out = ZSet::zero();
    for ((j, v1), w1) in a.iter() {
        if let Some(matches) = b_by_key.get(j) {
            for &(v2, w2) in matches {
                out.add_weight((j.clone(), v1.clone(), v2.clone()), w1.saturating_mul(w2));
            }
        }
    }
    out
}

/// Stateful incremental bilinear join operator maintaining indexed `I(A)` and
/// `I(B)` maps so every commit evaluates the exact bilinear DBSP chain rule:
/// `Δ(A ⋈ B) = (ΔA ⋈ B_prev) + (A_prev ⋈ ΔB) + (ΔA ⋈ ΔB)`
/// in true `O(|ΔA| + |ΔB|)` time (NEVER scanning full `state_a` or `state_b`!).
#[derive(Debug, Clone)]
pub struct IncrementalEquiJoin<J: Ord + Clone, V1: Ord + Clone, V2: Ord + Clone> {
    state_a: ZSet<(J, V1)>,
    state_b: ZSet<(J, V2)>,
    a_by_key: BTreeMap<J, BTreeMap<V1, i64>>,
    b_by_key: BTreeMap<J, BTreeMap<V2, i64>>,
    view: ZSet<(J, V1, V2)>,
}

impl<J: Ord + Clone, V1: Ord + Clone, V2: Ord + Clone> Default for IncrementalEquiJoin<J, V1, V2> {
    fn default() -> Self {
        Self::new()
    }
}

fn update_secondary_index<J: Ord + Clone, V: Ord + Clone>(
    index: &mut BTreeMap<J, BTreeMap<V, i64>>,
    delta: &ZSet<(J, V)>,
) {
    for ((j, v), w) in delta.iter() {
        let bucket = index.entry(j.clone()).or_default();
        let next = bucket.get(v).copied().unwrap_or(0).saturating_add(w);
        if next == 0 {
            bucket.remove(v);
            if bucket.is_empty() {
                index.remove(j);
            }
        } else {
            bucket.insert(v.clone(), next);
        }
    }
}

impl<J: Ord + Clone, V1: Ord + Clone, V2: Ord + Clone> IncrementalEquiJoin<J, V1, V2> {
    pub fn new() -> Self {
        Self {
            state_a: ZSet::zero(),
            state_b: ZSet::zero(),
            a_by_key: BTreeMap::new(),
            b_by_key: BTreeMap::new(),
            view: ZSet::zero(),
        }
    }

    pub fn view(&self) -> &ZSet<(J, V1, V2)> {
        &self.view
    }

    pub fn clear(&mut self) {
        self.state_a = ZSet::zero();
        self.state_b = ZSet::zero();
        self.a_by_key.clear();
        self.b_by_key.clear();
        self.view = ZSet::zero();
    }

    /// Step the incremental join with deltas `(delta_a, delta_b)` using the exact
    /// bilinear DBSP chain rule:
    /// `Δ(A ⋈ B) = (ΔA ⋈ B_prev) + (A_prev ⋈ ΔB) + (ΔA ⋈ ΔB)`
    /// in `O(|ΔA| + |ΔB|)` indexed lookups, returning the exact output delta `Δview`.
    pub fn step(&mut self, delta_a: &ZSet<(J, V1)>, delta_b: &ZSet<(J, V2)>) -> ZSet<(J, V1, V2)> {
        let mut delta_out = ZSet::zero();

        // Term 1: ΔA ⋈ B_prev (O(|ΔA|))
        for ((j, v1), w1) in delta_a.iter() {
            if let Some(matches) = self.b_by_key.get(j) {
                for (v2, &w2) in matches {
                    delta_out
                        .add_weight((j.clone(), v1.clone(), v2.clone()), w1.saturating_mul(w2));
                }
            }
        }

        // Term 2: A_prev ⋈ ΔB (O(|ΔB|))
        for ((j, v2), w2) in delta_b.iter() {
            if let Some(matches) = self.a_by_key.get(j) {
                for (v1, &w1) in matches {
                    delta_out
                        .add_weight((j.clone(), v1.clone(), v2.clone()), w1.saturating_mul(w2));
                }
            }
        }

        // Term 3: ΔA ⋈ ΔB (O(|ΔA| + |ΔB|))
        if !delta_a.is_zero() && !delta_b.is_zero() {
            let p3 = zset_equijoin(delta_a, delta_b);
            delta_out.integrate_in_place(&p3);
        }

        self.state_a.integrate_in_place(delta_a);
        self.state_b.integrate_in_place(delta_b);
        update_secondary_index(&mut self.a_by_key, delta_a);
        update_secondary_index(&mut self.b_by_key, delta_b);
        self.view.integrate_in_place(&delta_out);
        delta_out
    }

    /// Deliberately defective mutant omitting the `(ΔA ⋈ ΔB)` cross-term, used
    /// strictly by property-fuzzing tests to prove the test harness catches
    /// bilinear-term omissions within `<= 20` steps!
    pub fn step_planted_mutant_omit_cross_term(
        &mut self,
        delta_a: &ZSet<(J, V1)>,
        delta_b: &ZSet<(J, V2)>,
    ) -> ZSet<(J, V1, V2)> {
        let mut delta_out = ZSet::zero();
        for ((j, v1), w1) in delta_a.iter() {
            if let Some(matches) = self.b_by_key.get(j) {
                for (v2, &w2) in matches {
                    delta_out
                        .add_weight((j.clone(), v1.clone(), v2.clone()), w1.saturating_mul(w2));
                }
            }
        }
        for ((j, v2), w2) in delta_b.iter() {
            if let Some(matches) = self.a_by_key.get(j) {
                for (v1, &w1) in matches {
                    delta_out
                        .add_weight((j.clone(), v1.clone(), v2.clone()), w1.saturating_mul(w2));
                }
            }
        }
        // INTENTIONALLY OMITS `zset_equijoin(delta_a, delta_b)`!
        self.state_a.integrate_in_place(delta_a);
        self.state_b.integrate_in_place(delta_b);
        update_secondary_index(&mut self.a_by_key, delta_a);
        update_secondary_index(&mut self.b_by_key, delta_b);
        self.view.integrate_in_place(&delta_out);
        delta_out
    }
}

// ---------------------------------------------------------------------------
// Unified 4-Plane DBSP Incremental View Engine (`CompiledDTree`, `Bloodhound`,
// `Folio`, `LanternRefs`) with WAL Generation Binding & Crash Recovery
// ---------------------------------------------------------------------------

/// WAL-synced Ledger commit generation bound into every derived view. Any
/// mismatch (crash, rewind, epoch jump, or corrupted tag) triggers automatic
/// fail-closed deterministic full rebuild from Ledger truth!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerGeneration {
    pub epoch: u64,
    pub ledger_seq: u64,
    pub logical_root: Digest,
}

/// Canonical declaration projection committed to `fln-ledger`, consumed by all
/// four derived view planes (`CompiledDTree`, `Bloodhound`, `Folio`, `LanternRefs`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DeclViewRecord {
    pub decl_id: String,
    pub head_const: String,
    pub type_tokens: Vec<String>,
    pub refs: Vec<String>,
    pub doc_summary: String,
    pub content_digest: Digest,
}

/// Explicit FL-INV-07 budgets & runtime switch (`--dbsp-views=off`) controlling
/// when incremental DBSP updates switch cleanly to full batch rebuild.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DbspBudget {
    /// Instant rollback switch (`--dbsp-views=off` sets `false`).
    pub enabled: bool,
    /// Bulk refactor threshold: if `|ΔD| > max_delta_ratio * |D|`, trigger full rebuild.
    pub max_delta_ratio: f64,
    /// Upper bound on incremental delta support before switching to batch rebuild.
    pub max_delta_records: usize,
}

impl Default for DbspBudget {
    fn default() -> Self {
        Self {
            enabled: true,
            max_delta_ratio: 0.25,
            max_delta_records: 50_000,
        }
    }
}

/// Execution mode taken for a single committed Ledger batch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DbspApplyPath {
    Incremental,
    BulkThresholdRebuild,
    DisabledFullRebuild,
    GenerationMismatchRecovery,
}

/// Deterministic canonical hashes across all 4 derived view planes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DbspViewDigests {
    pub compiled_dtree: Digest,
    pub bloodhound: Digest,
    pub folio: Digest,
    pub lantern_refs: Digest,
}

/// Telemetry emitted after applying one Ledger delta batch across all 4 planes
/// in `O(|ΔD|)` without forcing a full-table digest scan on the hot path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DbspCommitReport {
    pub path: DbspApplyPath,
    pub delta_records: usize,
    pub total_declarations: usize,
    pub generation: LedgerGeneration,
}

fn hash_zset_str_pair(tag: &[u8], z: &ZSet<(String, String)>) -> Digest {
    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(tag);
    h.update(&(z.support_len() as u64).to_le_bytes());
    for ((a, b), w) in z.iter() {
        h.update(a.as_bytes());
        h.update(&[0]);
        h.update(b.as_bytes());
        h.update(&[0]);
        h.update(&w.to_le_bytes());
    }
    h.finalize()
}

fn hash_zset_str_triple(tag: &[u8], z: &ZSet<(String, String, String)>) -> Digest {
    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(tag);
    h.update(&(z.support_len() as u64).to_le_bytes());
    for ((a, b, c), w) in z.iter() {
        h.update(a.as_bytes());
        h.update(&[0]);
        h.update(b.as_bytes());
        h.update(&[0]);
        h.update(c.as_bytes());
        h.update(&[0]);
        h.update(&w.to_le_bytes());
    }
    h.finalize()
}

fn hash_dtree_zset(z: &ZSet<(String, String, Digest)>) -> Digest {
    let mut h = DomainHasher::new(Domain::CacheKey);
    h.update(b"fln.dbsp.compiled_dtree/1\0");
    h.update(&(z.support_len() as u64).to_le_bytes());
    for ((head, decl, d), w) in z.iter() {
        h.update(head.as_bytes());
        h.update(&[0]);
        h.update(decl.as_bytes());
        h.update(&[0]);
        h.update(&d.0);
        h.update(&w.to_le_bytes());
    }
    h.finalize()
}

/// Unified DBSP incremental view engine driving all four derived workspace
/// index planes from signed Ledger Z-set commits in `O(|ΔD|)` time:
///
/// 1. `compiled_dtree`: `(head_const, decl_id, content_digest)` postings.
/// 2. `bloodhound_join`: bilinear equi-join `(type_token, decl_id, head_const)`.
/// 3. `folio_docs` + `folio_xrefs`: receipt-bound doc summaries & cross-refs.
/// 4. `lantern_reverse_refs`: `(target_decl, caller_decl)` reverse-ref map.
#[derive(Debug, Clone)]
pub struct UnifiedDbspViews {
    generation: LedgerGeneration,
    budget: DbspBudget,
    /// Ground-truth active declaration table count (for 25% threshold check).
    active_decl_count: usize,
    /// Plane 1: `fln-anvil::CompiledDTree` postings `(head_const, decl_id, content_digest)`.
    pub compiled_dtree: ZSet<(String, String, Digest)>,
    /// Plane 2: `fln-hound` Bloodhound bilinear join `(token, decl_id, head_const)`
    /// joining `(decl_id, token)` against `(decl_id, head_const)` on `decl_id`.
    pub bloodhound_join: IncrementalEquiJoin<String, String, String>,
    /// Plane 3a: `fln-doc` Folio doc pages `(decl_id, doc_summary)`.
    pub folio_docs: ZSet<(String, String)>,
    /// Plane 3b: `fln-doc` Folio cross-reference graph `(decl_id, ref_target)`.
    pub folio_xrefs: ZSet<(String, String)>,
    /// Plane 4: `fln-server` Lantern reverse-reference index `(target_decl, caller_decl)`.
    pub lantern_reverse_refs: ZSet<(String, String)>,
    /// Recovery & fallback counters.
    pub incremental_commits: u64,
    pub bulk_rebuilds: u64,
    pub generation_mismatch_recoveries: u64,
}

impl UnifiedDbspViews {
    pub fn new(initial_generation: LedgerGeneration, budget: DbspBudget) -> Self {
        Self {
            generation: initial_generation,
            budget,
            active_decl_count: 0,
            compiled_dtree: ZSet::zero(),
            bloodhound_join: IncrementalEquiJoin::new(),
            folio_docs: ZSet::zero(),
            folio_xrefs: ZSet::zero(),
            lantern_reverse_refs: ZSet::zero(),
            incremental_commits: 0,
            bulk_rebuilds: 0,
            generation_mismatch_recoveries: 0,
        }
    }

    pub fn generation(&self) -> LedgerGeneration {
        self.generation
    }

    /// Deliberately corrupt/rewind the stored generation tag (used by crash
    /// recovery drills to simulate an interrupted WAL/view flush!).
    pub fn simulate_corrupted_generation(&mut self, bogus: LedgerGeneration) {
        self.generation = bogus;
    }

    /// Compute canonical deterministic digests over all four derived planes.
    pub fn view_digests(&self) -> DbspViewDigests {
        let mut fh = DomainHasher::new(Domain::CacheKey);
        fh.update(b"fln.dbsp.folio_combined/1\0");
        fh.update(&hash_zset_str_pair(b"fln.dbsp.folio_docs/1\0", &self.folio_docs).0);
        fh.update(&hash_zset_str_pair(b"fln.dbsp.folio_xrefs/1\0", &self.folio_xrefs).0);
        DbspViewDigests {
            compiled_dtree: hash_dtree_zset(&self.compiled_dtree),
            bloodhound: hash_zset_str_triple(
                b"fln.dbsp.bloodhound/1\0",
                self.bloodhound_join.view(),
            ),
            folio: fh.finalize(),
            lantern_refs: hash_zset_str_pair(
                b"fln.dbsp.lantern_refs/1\0",
                &self.lantern_reverse_refs,
            ),
        }
    }

    /// Project a signed declaration delta `ZSet<DeclViewRecord>` into all four
    /// derived planes in pure `O(|ΔD|)` work.
    fn apply_delta_incremental(&mut self, delta: &ZSet<DeclViewRecord>) {
        let mut dt_delta: ZSet<(String, String, Digest)> = ZSet::zero();
        let mut bh_tokens_delta: ZSet<(String, String)> = ZSet::zero();
        let mut bh_heads_delta: ZSet<(String, String)> = ZSet::zero();
        let mut folio_docs_delta: ZSet<(String, String)> = ZSet::zero();
        let mut folio_xrefs_delta: ZSet<(String, String)> = ZSet::zero();
        let mut lantern_rev_delta: ZSet<(String, String)> = ZSet::zero();

        for (rec, w) in delta.iter() {
            dt_delta.add_weight(
                (
                    rec.head_const.clone(),
                    rec.decl_id.clone(),
                    rec.content_digest,
                ),
                w,
            );
            bh_heads_delta.add_weight((rec.decl_id.clone(), rec.head_const.clone()), w);
            // Deduplicate tokens & refs deterministically per record so weights stay canonical.
            let uniq_tokens: BTreeSet<&String> = rec.type_tokens.iter().collect();
            for tok in uniq_tokens {
                bh_tokens_delta.add_weight((rec.decl_id.clone(), tok.clone()), w);
            }
            folio_docs_delta.add_weight((rec.decl_id.clone(), rec.doc_summary.clone()), w);
            let uniq_refs: BTreeSet<&String> = rec.refs.iter().collect();
            for target in uniq_refs {
                folio_xrefs_delta.add_weight((rec.decl_id.clone(), target.clone()), w);
                lantern_rev_delta.add_weight((target.clone(), rec.decl_id.clone()), w);
            }
        }

        self.compiled_dtree.integrate_in_place(&dt_delta);
        self.bloodhound_join.step(&bh_tokens_delta, &bh_heads_delta);
        self.folio_docs.integrate_in_place(&folio_docs_delta);
        self.folio_xrefs.integrate_in_place(&folio_xrefs_delta);
        self.lantern_reverse_refs
            .integrate_in_place(&lantern_rev_delta);
    }

    /// Cold, full deterministic rebuild from the canonical Ledger truth map.
    pub fn full_rebuild_from_truth(
        &mut self,
        target_generation: LedgerGeneration,
        truth: &BTreeMap<String, DeclViewRecord>,
    ) {
        self.compiled_dtree = ZSet::zero();
        self.bloodhound_join.clear();
        self.folio_docs = ZSet::zero();
        self.folio_xrefs = ZSet::zero();
        self.lantern_reverse_refs = ZSet::zero();

        let mut full_delta = ZSet::zero();
        for rec in truth.values() {
            full_delta.add_weight(rec.clone(), 1);
        }
        self.apply_delta_incremental(&full_delta);
        self.active_decl_count = truth.len();
        self.generation = target_generation;
    }

    /// Apply one committed Ledger Z-set delta `delta` transitioning from
    /// `expected_prev_gen` -> `next_gen`. Automatically fails closed to a full
    /// deterministic rebuild from `ledger_truth` on:
    ///   - WAL generation / epoch / logical-root mismatch (crash recovery),
    ///   - `--dbsp-views=off` (`!budget.enabled`), or
    ///   - Bulk refactor exceeding `max_delta_ratio` (`|ΔD| > 0.25 |D|`) or `max_delta_records`.
    pub fn apply_commit_or_recover(
        &mut self,
        expected_prev_gen: LedgerGeneration,
        next_gen: LedgerGeneration,
        delta: &ZSet<DeclViewRecord>,
        ledger_truth: &BTreeMap<String, DeclViewRecord>,
    ) -> DbspCommitReport {
        let delta_records = delta.support_len();

        // 1. WAL-synced generation check: crash/rewind/epoch drift -> fail-closed full rebuild!
        if self.generation != expected_prev_gen
            || next_gen.epoch != expected_prev_gen.epoch
            || next_gen.ledger_seq != expected_prev_gen.ledger_seq.saturating_add(1)
        {
            self.full_rebuild_from_truth(next_gen, ledger_truth);
            self.generation_mismatch_recoveries += 1;
            return DbspCommitReport {
                path: DbspApplyPath::GenerationMismatchRecovery,
                delta_records,
                total_declarations: self.active_decl_count,
                generation: self.generation,
            };
        }

        // 2. Instant rollback switch (`--dbsp-views=off`)
        if !self.budget.enabled {
            self.full_rebuild_from_truth(next_gen, ledger_truth);
            self.bulk_rebuilds += 1;
            return DbspCommitReport {
                path: DbspApplyPath::DisabledFullRebuild,
                delta_records,
                total_declarations: self.active_decl_count,
                generation: self.generation,
            };
        }

        // 3. Bulk threshold switch: `|ΔD| > 0.25 * |D|` (only after initial seed) or budget cap
        let threshold_exceeded = delta_records > self.budget.max_delta_records
            || (self.active_decl_count >= 16
                && (delta_records as f64)
                    > (self.active_decl_count as f64) * self.budget.max_delta_ratio);
        if threshold_exceeded {
            self.full_rebuild_from_truth(next_gen, ledger_truth);
            self.bulk_rebuilds += 1;
            return DbspCommitReport {
                path: DbspApplyPath::BulkThresholdRebuild,
                delta_records,
                total_declarations: self.active_decl_count,
                generation: self.generation,
            };
        }

        // 4. Fast O(|ΔD|) incremental DBSP path across all 4 derived planes!
        self.apply_delta_incremental(delta);
        self.active_decl_count = ledger_truth.len();
        self.generation = next_gen;
        self.incremental_commits += 1;
        DbspCommitReport {
            path: DbspApplyPath::Incremental,
            delta_records,
            total_declarations: self.active_decl_count,
            generation: self.generation,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dbsp_zset_1000_step_bilinear_join_isomorphism_vs_full_recompute() {
        let mut rng: u64 = 0x51a7_db50_0000_0001;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let mut inc = IncrementalEquiJoin::<u32, u32, u32>::new();
        let mut full_a: ZSet<(u32, u32)> = ZSet::zero();
        let mut full_b: ZSet<(u32, u32)> = ZSet::zero();

        for step in 0..1_000usize {
            let mut da = ZSet::zero();
            let mut db = ZSet::zero();
            for _ in 0..3 {
                let k = (next() as u32) % 12;
                let v = (next() as u32) % 8;
                let w = if (next() & 1) == 0 { 1 } else { -1 };
                da.add_weight((k, v), w);
            }
            for _ in 0..3 {
                let k = (next() as u32) % 12;
                let v = (next() as u32) % 8;
                let w = if (next() & 1) == 0 { 1 } else { -1 };
                db.add_weight((k, v), w);
            }

            let prev_view = inc.view().clone();
            let delta_view = inc.step(&da, &db);
            assert_eq!(prev_view.add(&delta_view), *inc.view());

            full_a.integrate_in_place(&da);
            full_b.integrate_in_place(&db);
            let expected = zset_equijoin(&full_a, &full_b);
            assert_eq!(
                inc.view(),
                &expected,
                "DBSP bilinear join diverged from full recompute at step {step}"
            );
        }
    }

    #[test]
    fn dbsp_linear_reverse_ref_projection_prunes_retracted_edges_to_zero() {
        // Simulate adding and then deleting a declaration's reverse-ref edge.
        let mut refs: ZSet<(String, String)> = ZSet::zero();
        let add = ZSet::singleton(("Nat.add".to_owned(), "MyThm".to_owned()), 1);
        refs.integrate_in_place(&add);
        assert_eq!(refs.support_len(), 1);

        let del = add.negate();
        refs.integrate_in_place(&del);
        assert!(
            refs.is_zero(),
            "retracted edge must prune cleanly to empty ZSet"
        );
    }
}
