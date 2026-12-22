//! 1-WL $\alpha$/permutation-invariant proof-state cycle detection &
//! Value-of-Information (`VOI`) probe ranking for Envoy MCP (`AG-07`, Family 37
//! + `GALAXY-BRAIN` #7, bead `U6`).
//!
//! # Lean 4 Proof-State Soundness
//! * Operates over ALL goals in [`ProofStateSnapshot::goals`] (multi-goal aware).
//! * Labels every local [`Hypothesis`] by BOTH `ty: Expr` AND `value: Option<Expr>`
//!   so `let`-bindings with distinct values (`let n := 1` vs `let n := 2`) never collide.
//! * Preserves directed local-context dependency edges (`FVarId(hyp.name)` references)
//!   so independent hypotheses permute freely while dependent contexts retain exact
//!   dependency topology.
//! * On 1-WL bucket collision, runs a bounded exact $\alpha$-equivalence +
//!   dependency-preserving hypothesis-bijection check (`FL-INV-07` step-capped,
//!   conservatively returning `false` on budget exhaustion) so false cycle alarms
//!   are mathematically impossible (`false_cycles == 0`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};

use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::lean_hash::{mix_hash, string_hash};
use fln_core::name::Name;

use crate::{Goal, Hypothesis, ProofStateSnapshot};

const DEFAULT_WL_ROUNDS: usize = 3;
const DEFAULT_MAX_ISO_STEPS: usize = 4_096;

/// Canonical 64-bit 1-WL structural fingerprint for a proof-state snapshot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofStateFingerprint(pub u64);

/// Advisory cycle detection hit emitted when a tactic returns to a prior
/// $\alpha$-equivalent, hypothesis-permutation-equivalent proof state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleDetected {
    /// Snapshot ID of the earlier equivalent proof state.
    pub prior_snapshot_id: u64,
    /// Snapshot ID of the newly observed equivalent proof state.
    pub current_snapshot_id: u64,
    /// Shared 1-WL fingerprint bucket.
    pub fingerprint: ProofStateFingerprint,
    /// Whether the exact structural isomorphism check confirmed equivalence.
    pub exact_verified: bool,
}

/// Configuration for [`CycleDetector`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CycleDetectorConfig {
    /// Set `false` for `--no-cycle-hints` instant rollback.
    pub enabled: bool,
    /// Number of 1-WL color-refinement iterations (`DEFAULT_WL_ROUNDS = 3`).
    pub wl_rounds: usize,
    /// Hard backtracking step ceiling for exact isomorphism verification (`FL-INV-07`).
    pub max_iso_steps: usize,
    /// Production MUST keep `true`. Exposed only so adversarial mutant tests can
    /// prove that disabling exact collision verification causes false positives.
    pub verify_exact_on_collision: bool,
    /// Optional forced bucket mask (e.g. `Some(0x3)` in stress tests to force heavy
    /// hash-bucket collisions). Production uses `None` (full 64-bit fingerprint).
    pub bucket_mask: Option<u64>,
}

impl Default for CycleDetectorConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            wl_rounds: DEFAULT_WL_ROUNDS,
            max_iso_steps: DEFAULT_MAX_ISO_STEPS,
            verify_exact_on_collision: true,
            bucket_mask: None,
        }
    }
}

#[derive(Debug, Clone)]
struct GoalColors {
    hyp_colors: Vec<u64>,
    target_color: u64,
    goal_fingerprint: u64,
}

#[derive(Debug, Clone)]
struct RecordedSnapshot {
    snapshot: ProofStateSnapshot,
    goal_colors: Vec<GoalColors>,
}

/// Advisory proof-tree cycle detector using 1-WL fingerprinting + exact structural verification.
#[derive(Debug, Clone)]
pub struct CycleDetector {
    config: CycleDetectorConfig,
    buckets: HashMap<u64, Vec<RecordedSnapshot>>,
}

impl CycleDetector {
    /// Create a detector with default production settings (`enabled = true`, `verify_exact = true`).
    pub fn new() -> Self {
        Self::with_config(CycleDetectorConfig::default())
    }

    /// Create a detector with explicit configuration (including `--no-cycle-hints` rollback).
    pub fn with_config(config: CycleDetectorConfig) -> Self {
        Self {
            config,
            buckets: HashMap::new(),
        }
    }

    /// Active configuration.
    pub const fn config(&self) -> CycleDetectorConfig {
        self.config
    }

    /// Compute the deterministic 1-WL fingerprint of `snapshot` without mutating history.
    pub fn fingerprint_snapshot(&self, snapshot: &ProofStateSnapshot) -> ProofStateFingerprint {
        let (_, fp) = compute_snapshot_wl(snapshot, self.config.wl_rounds);
        let masked = match self.config.bucket_mask {
            Some(mask) => fp & mask,
            None => fp,
        };
        ProofStateFingerprint(masked)
    }

    /// Record `snapshot` and return `Some(CycleDetected)` if it is equivalent (up to
    /// binder $\alpha$-renaming and dependency-preserving hypothesis permutation across
    /// all goals, including `Hypothesis.value` `let`-bindings) to a previously recorded state.
    pub fn check_and_record(&mut self, snapshot: &ProofStateSnapshot) -> Option<CycleDetected> {
        if !self.config.enabled {
            return None;
        }
        let (goal_colors, raw_fp) = compute_snapshot_wl(snapshot, self.config.wl_rounds);
        let bucket_key = match self.config.bucket_mask {
            Some(mask) => raw_fp & mask,
            None => raw_fp,
        };
        let fp = ProofStateFingerprint(bucket_key);

        if let Some(entries) = self.buckets.get(&bucket_key) {
            for prior in entries {
                if prior.snapshot.goals.len() != snapshot.goals.len() {
                    continue;
                }
                let matched = if self.config.verify_exact_on_collision {
                    snapshots_exact_isomorphic(
                        &prior.snapshot,
                        &prior.goal_colors,
                        snapshot,
                        &goal_colors,
                        self.config.max_iso_steps,
                    )
                } else {
                    true
                };
                if matched {
                    return Some(CycleDetected {
                        prior_snapshot_id: prior.snapshot.snapshot_id,
                        current_snapshot_id: snapshot.snapshot_id,
                        fingerprint: fp,
                        exact_verified: self.config.verify_exact_on_collision,
                    });
                }
            }
        }

        self.buckets
            .entry(bucket_key)
            .or_default()
            .push(RecordedSnapshot {
                snapshot: snapshot.clone(),
                goal_colors,
            });
        None
    }

    /// Check whether `snapshot` matches any previously recorded state without recording it.
    pub fn check_snapshot(&self, snapshot: &ProofStateSnapshot) -> Option<CycleDetected> {
        if !self.config.enabled {
            return None;
        }
        let (goal_colors, raw_fp) = compute_snapshot_wl(snapshot, self.config.wl_rounds);
        let bucket_key = match self.config.bucket_mask {
            Some(mask) => raw_fp & mask,
            None => raw_fp,
        };
        let fp = ProofStateFingerprint(bucket_key);

        let entries = self.buckets.get(&bucket_key)?;
        for prior in entries {
            if prior.snapshot.goals.len() != snapshot.goals.len() {
                continue;
            }
            let matched = if self.config.verify_exact_on_collision {
                snapshots_exact_isomorphic(
                    &prior.snapshot,
                    &prior.goal_colors,
                    snapshot,
                    &goal_colors,
                    self.config.max_iso_steps,
                )
            } else {
                true
            };
            if matched {
                return Some(CycleDetected {
                    prior_snapshot_id: prior.snapshot.snapshot_id,
                    current_snapshot_id: snapshot.snapshot_id,
                    fingerprint: fp,
                    exact_verified: self.config.verify_exact_on_collision,
                });
            }
        }
        None
    }
}

impl Default for CycleDetector {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 1-WL color refinement over local-context dependency graphs
// ---------------------------------------------------------------------------

fn hash_alpha_expr(
    expr: &Expr,
    local_map: &HashMap<&Name, usize>,
    deps_out: &mut Vec<usize>,
) -> u64 {
    match expr.node() {
        ExprNode::BVar { idx } => mix_hash(0xB001, u64::from(*idx)),
        ExprNode::FVar { id } => {
            if let Some(&local_idx) = local_map.get(&id.0) {
                deps_out.push(local_idx);
                // Role-neutral local reference marker for round-0 alpha/perm invariance;
                // exact identity is refined through directed edges in 1-WL rounds + exact check.
                0xF001_0000_0000_0001
            } else {
                mix_hash(0xF002, id.0.hash())
            }
        }
        ExprNode::MVar { id } => mix_hash(0xA003, id.0.hash()),
        ExprNode::Sort { level } => mix_hash(0x5004, level.data().0),
        ExprNode::Const { name, levels } => {
            let mut h = mix_hash(0xC005, name.hash());
            h = mix_hash(h, levels.len() as u64);
            for lv in levels {
                h = mix_hash(h, lv.data().0);
            }
            h
        }
        ExprNode::App { f, a } => {
            let hf = hash_alpha_expr(f, local_map, deps_out);
            let ha = hash_alpha_expr(a, local_map, deps_out);
            mix_hash(mix_hash(0xA006, hf), ha)
        }
        ExprNode::Lam {
            binder_name: _,
            binder_type,
            body,
            binder_info,
        } => {
            // Binder name deliberately ignored for alpha-invariance!
            let ht = hash_alpha_expr(binder_type, local_map, deps_out);
            let hb = hash_alpha_expr(body, local_map, deps_out);
            mix_hash(mix_hash(mix_hash(0x1A07, binder_info.to_u64()), ht), hb)
        }
        ExprNode::ForallE {
            binder_name: _,
            binder_type,
            body,
            binder_info,
        } => {
            let ht = hash_alpha_expr(binder_type, local_map, deps_out);
            let hb = hash_alpha_expr(body, local_map, deps_out);
            mix_hash(mix_hash(mix_hash(0xF008, binder_info.to_u64()), ht), hb)
        }
        ExprNode::LetE {
            decl_name: _,
            type_,
            value,
            body,
            non_dep,
        } => {
            let ht = hash_alpha_expr(type_, local_map, deps_out);
            let hv = hash_alpha_expr(value, local_map, deps_out);
            let hb = hash_alpha_expr(body, local_map, deps_out);
            mix_hash(
                mix_hash(mix_hash(mix_hash(0x1E09, u64::from(*non_dep)), ht), hv),
                hb,
            )
        }
        ExprNode::Lit { literal } => match literal {
            Literal::Nat(nat) => {
                let mut h = mix_hash(0x110A, nat.limbs_le().len() as u64);
                for &limb in nat.limbs_le() {
                    h = mix_hash(h, limb);
                }
                h
            }
            Literal::Str(s) => mix_hash(0x110B, string_hash(s)),
        },
        ExprNode::MData { data, expr } => {
            let mut h = mix_hash(0xD00C, data.len() as u64);
            let inner = hash_alpha_expr(expr, local_map, deps_out);
            h = mix_hash(h, inner);
            h
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => {
            let he = hash_alpha_expr(expr, local_map, deps_out);
            mix_hash(mix_hash(mix_hash(0x900D, struct_name.hash()), *idx), he)
        }
    }
}

fn compute_goal_wl(goal: &Goal, rounds: usize) -> GoalColors {
    let h_len = goal.hypotheses.len();
    let total_nodes = h_len + 1; // 0..h_len = hypotheses, h_len = target
    let mut local_map: HashMap<&Name, usize> = HashMap::with_capacity(h_len);
    for (idx, hyp) in goal.hypotheses.iter().enumerate() {
        local_map.insert(&hyp.name, idx);
    }

    let mut colors = vec![0u64; total_nodes];
    let mut out_edges: Vec<Vec<usize>> = vec![Vec::new(); total_nodes];
    let mut in_edges: Vec<Vec<usize>> = vec![Vec::new(); total_nodes];

    for (idx, hyp) in goal.hypotheses.iter().enumerate() {
        let mut deps = Vec::new();
        let h_ty = hash_alpha_expr(&hyp.ty, &local_map, &mut deps);
        let h_val = match &hyp.value {
            None => 0x5E00_0000_0000_0000,
            Some(val) => mix_hash(0x5E01, hash_alpha_expr(val, &local_map, &mut deps)),
        };
        colors[idx] = mix_hash(mix_hash(0x4859_5000, h_ty), h_val);
        for target_dep in deps {
            out_edges[idx].push(target_dep);
            in_edges[target_dep].push(idx);
        }
    }

    let mut target_deps = Vec::new();
    let h_target = hash_alpha_expr(&goal.target, &local_map, &mut target_deps);
    colors[h_len] = mix_hash(0x5441_5247, h_target);
    for dep in target_deps {
        out_edges[h_len].push(dep);
        in_edges[dep].push(h_len);
    }

    for r in 0..rounds {
        let mut next = vec![0u64; total_nodes];
        for v in 0..total_nodes {
            let mut out_c: Vec<u64> = out_edges[v].iter().map(|&u| colors[u]).collect();
            out_c.sort_unstable();
            let mut in_c: Vec<u64> = in_edges[v].iter().map(|&u| colors[u]).collect();
            in_c.sort_unstable();

            let mut acc = mix_hash(
                mix_hash(0x7711_0000 | (r as u64), colors[v]),
                out_c.len() as u64,
            );
            for c in out_c {
                acc = mix_hash(acc, c);
            }
            acc = mix_hash(acc, in_c.len() as u64);
            for c in in_c {
                acc = mix_hash(acc, c);
            }
            next[v] = acc;
        }
        colors = next;
    }

    let target_color = colors[h_len];
    let hyp_colors = colors[..h_len].to_vec();
    let mut sorted_hyps = hyp_colors.clone();
    sorted_hyps.sort_unstable();

    let mut gfp = mix_hash(mix_hash(0x60A1_0001, target_color), h_len as u64);
    for c in sorted_hyps {
        gfp = mix_hash(gfp, c);
    }

    GoalColors {
        hyp_colors,
        target_color,
        goal_fingerprint: gfp,
    }
}

fn compute_snapshot_wl(snapshot: &ProofStateSnapshot, rounds: usize) -> (Vec<GoalColors>, u64) {
    let mut all = Vec::with_capacity(snapshot.goals.len());
    let mut acc = mix_hash(0x534E_4150, snapshot.goals.len() as u64);
    for goal in &snapshot.goals {
        let gc = compute_goal_wl(goal, rounds);
        acc = mix_hash(acc, gc.goal_fingerprint);
        all.push(gc);
    }
    (all, acc)
}

// ---------------------------------------------------------------------------
// Exact alpha + dependency-preserving hypothesis-bijection verifier
// ---------------------------------------------------------------------------

fn expr_alpha_eq_under_map(
    a: &Expr,
    b: &Expr,
    local_a: &HashMap<&Name, usize>,
    local_b: &HashMap<&Name, usize>,
    bij_a_to_b: &[Option<usize>],
) -> bool {
    match (a.node(), b.node()) {
        (ExprNode::BVar { idx: i }, ExprNode::BVar { idx: j }) => i == j,
        (ExprNode::FVar { id: ia }, ExprNode::FVar { id: ib }) => {
            match (local_a.get(&ia.0), local_b.get(&ib.0)) {
                (Some(&pos_a), Some(&pos_b)) => bij_a_to_b[pos_a] == Some(pos_b),
                (None, None) => ia == ib,
                _ => false,
            }
        }
        (ExprNode::MVar { id: ma }, ExprNode::MVar { id: mb }) => ma == mb,
        (ExprNode::Sort { level: la }, ExprNode::Sort { level: lb }) => la == lb,
        (
            ExprNode::Const {
                name: na,
                levels: la,
            },
            ExprNode::Const {
                name: nb,
                levels: lb,
            },
        ) => na == nb && la == lb,
        (ExprNode::App { f: fa, a: aa }, ExprNode::App { f: fb, a: ab }) => {
            expr_alpha_eq_under_map(fa, fb, local_a, local_b, bij_a_to_b)
                && expr_alpha_eq_under_map(aa, ab, local_a, local_b, bij_a_to_b)
        }
        (
            ExprNode::Lam {
                binder_type: ta,
                body: ba,
                binder_info: bia,
                ..
            },
            ExprNode::Lam {
                binder_type: tb,
                body: bb,
                binder_info: bib,
                ..
            },
        ) => {
            bia == bib
                && expr_alpha_eq_under_map(ta, tb, local_a, local_b, bij_a_to_b)
                && expr_alpha_eq_under_map(ba, bb, local_a, local_b, bij_a_to_b)
        }
        (
            ExprNode::ForallE {
                binder_type: ta,
                body: ba,
                binder_info: bia,
                ..
            },
            ExprNode::ForallE {
                binder_type: tb,
                body: bb,
                binder_info: bib,
                ..
            },
        ) => {
            bia == bib
                && expr_alpha_eq_under_map(ta, tb, local_a, local_b, bij_a_to_b)
                && expr_alpha_eq_under_map(ba, bb, local_a, local_b, bij_a_to_b)
        }
        (
            ExprNode::LetE {
                type_: ta,
                value: va,
                body: ba,
                non_dep: nda,
                ..
            },
            ExprNode::LetE {
                type_: tb,
                value: vb,
                body: bb,
                non_dep: ndb,
                ..
            },
        ) => {
            nda == ndb
                && expr_alpha_eq_under_map(ta, tb, local_a, local_b, bij_a_to_b)
                && expr_alpha_eq_under_map(va, vb, local_a, local_b, bij_a_to_b)
                && expr_alpha_eq_under_map(ba, bb, local_a, local_b, bij_a_to_b)
        }
        (ExprNode::Lit { literal: la }, ExprNode::Lit { literal: lb }) => la == lb,
        (ExprNode::MData { data: da, expr: ea }, ExprNode::MData { data: db, expr: eb }) => {
            da == db && expr_alpha_eq_under_map(ea, eb, local_a, local_b, bij_a_to_b)
        }
        (
            ExprNode::Proj {
                struct_name: sa,
                idx: ia,
                expr: ea,
            },
            ExprNode::Proj {
                struct_name: sb,
                idx: ib,
                expr: eb,
            },
        ) => sa == sb && ia == ib && expr_alpha_eq_under_map(ea, eb, local_a, local_b, bij_a_to_b),
        _ => false,
    }
}

fn hyp_eq_under_map(
    a: &Hypothesis,
    b: &Hypothesis,
    local_a: &HashMap<&Name, usize>,
    local_b: &HashMap<&Name, usize>,
    bij_a_to_b: &[Option<usize>],
) -> bool {
    if !expr_alpha_eq_under_map(&a.ty, &b.ty, local_a, local_b, bij_a_to_b) {
        return false;
    }
    match (&a.value, &b.value) {
        (None, None) => true,
        (Some(va), Some(vb)) => expr_alpha_eq_under_map(va, vb, local_a, local_b, bij_a_to_b),
        _ => false,
    }
}

fn goals_exact_isomorphic(
    a: &Goal,
    colors_a: &GoalColors,
    b: &Goal,
    colors_b: &GoalColors,
    steps_remaining: &mut usize,
) -> bool {
    if a.hypotheses.len() != b.hypotheses.len() || colors_a.target_color != colors_b.target_color {
        return false;
    }
    let n = a.hypotheses.len();
    let local_a: HashMap<&Name, usize> = a
        .hypotheses
        .iter()
        .enumerate()
        .map(|(i, h)| (&h.name, i))
        .collect();
    let local_b: HashMap<&Name, usize> = b
        .hypotheses
        .iter()
        .enumerate()
        .map(|(i, h)| (&h.name, i))
        .collect();

    if n == 0 {
        return expr_alpha_eq_under_map(&a.target, &b.target, &local_a, &local_b, &[]);
    }

    // Group candidate matches strictly by 1-WL color class (and exact Option-value presence).
    let mut classes_b: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (j, &c) in colors_b.hyp_colors.iter().enumerate() {
        classes_b.entry(c).or_default().push(j);
    }

    // Check color multiset cardinalities match before searching.
    let mut classes_a: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (i, &c) in colors_a.hyp_colors.iter().enumerate() {
        classes_a.entry(c).or_default().push(i);
    }
    if classes_a.len() != classes_b.len() {
        return false;
    }
    for (c, va) in &classes_a {
        if classes_b.get(c).map(Vec::len) != Some(va.len()) {
            return false;
        }
    }

    // Order variables by smallest color-class cardinality first to prune search immediately.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (classes_a[&colors_a.hyp_colors[i]].len(), i));

    let mut bij = vec![None; n];
    let mut used_b = vec![false; n];

    #[allow(clippy::too_many_arguments)]
    fn backtrack(
        depth: usize,
        order: &[usize],
        a: &Goal,
        b: &Goal,
        colors_a: &GoalColors,
        classes_b: &BTreeMap<u64, Vec<usize>>,
        local_a: &HashMap<&Name, usize>,
        local_b: &HashMap<&Name, usize>,
        bij: &mut [Option<usize>],
        used_b: &mut [bool],
        steps_remaining: &mut usize,
    ) -> bool {
        if *steps_remaining == 0 {
            // FL-INV-07 bounded conservative exit: never claim a cycle without proof!
            return false;
        }
        *steps_remaining -= 1;

        if depth == order.len() {
            // Verify every hypothesis type/value AND the goal target under the full bijection.
            for i in 0..a.hypotheses.len() {
                let Some(j) = bij[i] else { return false };
                if !hyp_eq_under_map(&a.hypotheses[i], &b.hypotheses[j], local_a, local_b, bij) {
                    return false;
                }
            }
            return expr_alpha_eq_under_map(&a.target, &b.target, local_a, local_b, bij);
        }

        let i = order[depth];
        let color = colors_a.hyp_colors[i];
        let Some(cands) = classes_b.get(&color) else {
            return false;
        };
        for &j in cands {
            if used_b[j] {
                continue;
            }
            // Fast pre-check: `let`-value presence must match.
            if a.hypotheses[i].value.is_some() != b.hypotheses[j].value.is_some() {
                continue;
            }
            bij[i] = Some(j);
            used_b[j] = true;
            if backtrack(
                depth + 1,
                order,
                a,
                b,
                colors_a,
                classes_b,
                local_a,
                local_b,
                bij,
                used_b,
                steps_remaining,
            ) {
                return true;
            }
            bij[i] = None;
            used_b[j] = false;
        }
        false
    }

    backtrack(
        0,
        &order,
        a,
        b,
        colors_a,
        &classes_b,
        &local_a,
        &local_b,
        &mut bij,
        &mut used_b,
        steps_remaining,
    )
}

fn snapshots_exact_isomorphic(
    a: &ProofStateSnapshot,
    colors_a: &[GoalColors],
    b: &ProofStateSnapshot,
    colors_b: &[GoalColors],
    max_steps: usize,
) -> bool {
    if a.goals.len() != b.goals.len() {
        return false;
    }
    let mut steps_remaining = max_steps;
    for ((ga, ca), (gb, cb)) in a
        .goals
        .iter()
        .zip(colors_a.iter())
        .zip(b.goals.iter().zip(colors_b.iter()))
    {
        if !goals_exact_isomorphic(ga, ca, gb, cb, &mut steps_remaining) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Value-of-Information (VOI) Probe Ranking (GALAXY-BRAIN #7)
// ---------------------------------------------------------------------------

/// Candidate action utility vector over the hidden proof-state regime space.
#[derive(Debug, Clone, PartialEq)]
pub struct VoiActionUtility {
    pub action: String,
    pub utilities_by_state: Vec<f64>,
}

/// Candidate diagnostic / tactic probe specification.
///
/// `outcome_likelihoods[o][s] = P(outcome = o | state = s)` where each column `s`
/// sums to `1.0` across all outcomes `o`.
#[derive(Debug, Clone, PartialEq)]
pub struct VoiProbeSpec {
    pub probe_id: String,
    pub cost: f64,
    pub outcome_likelihoods: Vec<Vec<f64>>,
}

/// Computed Value-of-Information score for one candidate probe.
#[derive(Debug, Clone, PartialEq)]
pub struct VoiResult {
    pub probe_id: String,
    pub baseline_expected_utility: f64,
    pub posterior_expected_utility: f64,
    pub gross_voi: f64,
    pub cost: f64,
    pub net_voi: f64,
    pub baseline_best_action: String,
}

impl VoiResult {
    /// Emit a structured Galaxy-Brain JSON card payload carrying all 5 mandatory fields
    /// (`equation`, `substituted`, `intuition`, `assumptions`, `counterfactual`).
    pub fn galaxy_brain_json(&self) -> String {
        let esc = |s: &str| {
            let mut out = String::with_capacity(s.len() + 2);
            out.push('"');
            for ch in s.chars() {
                match ch {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    c => out.push(c),
                }
            }
            out.push('"');
            out
        };
        let eq = "VOI(probe) = E_o[max_a E[U(a)|x,o]] - max_a E[U(a)|x] - cost(probe)";
        let substituted = format!(
            "VOI({}) = {:.6} - {:.6} - {:.6} = {:.6}",
            self.probe_id,
            self.posterior_expected_utility,
            self.baseline_expected_utility,
            self.cost,
            self.net_voi
        );
        let intuition = if self.net_voi > 0.0 {
            format!(
                "Probe `{}` changes the optimal tactic choice often enough to gain {:.4} net expected utility over baseline `{}`.",
                self.probe_id, self.net_voi, self.baseline_best_action
            )
        } else {
            format!(
                "Probe `{}` adds insufficient decision-changing signal ({:.4} gross vs {:.4} cost); skip and execute `{}` directly.",
                self.probe_id, self.gross_voi, self.cost, self.baseline_best_action
            )
        };
        let assumptions =
            "Well-calibrated prior probabilities and normalized outcome likelihood columns P(o|s).";
        let counterfactual = format!(
            "If probe cost exceeded {:.6}, net VOI would drop <= 0 and baseline `{}` would dominate.",
            self.gross_voi, self.baseline_best_action
        );
        format!(
            "{{\"kind\":\"voi_probe\",\"probe_id\":{},\"gross_voi\":{:.6},\"net_voi\":{:.6},\"equation\":{},\"substituted\":{},\"intuition\":{},\"assumptions\":{},\"counterfactual\":{}}}",
            esc(&self.probe_id),
            self.gross_voi,
            self.net_voi,
            esc(eq),
            esc(&substituted),
            esc(&intuition),
            esc(assumptions),
            esc(&counterfactual),
        )
    }
}

/// Typed validation error for [`rank_probes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VoiError {
    EmptyPrior,
    EmptyActions,
    InvalidProbability(&'static str),
    DimensionMismatch(&'static str),
    InvalidUtility(&'static str),
    InvalidCost,
}

/// Compute and rank candidate probes by descending `net_voi = gross_voi - cost`
/// (tie-broken deterministically by `probe_id` per `FL-INV-01`).
pub fn rank_probes(
    prior: &[f64],
    actions: &[VoiActionUtility],
    probes: &[VoiProbeSpec],
) -> Result<Vec<VoiResult>, VoiError> {
    if prior.is_empty() {
        return Err(VoiError::EmptyPrior);
    }
    if actions.is_empty() {
        return Err(VoiError::EmptyActions);
    }
    let n_states = prior.len();
    let mut prior_sum = 0.0;
    for &p in prior {
        if !p.is_finite() || p < 0.0 {
            return Err(VoiError::InvalidProbability(
                "prior contains negative or non-finite entry",
            ));
        }
        prior_sum += p;
    }
    if (prior_sum - 1.0).abs() > 1e-6 {
        return Err(VoiError::InvalidProbability("prior must sum to 1.0"));
    }

    for act in actions {
        if act.utilities_by_state.len() != n_states {
            return Err(VoiError::DimensionMismatch(
                "action utility length != state count",
            ));
        }
        if act.utilities_by_state.iter().any(|u| !u.is_finite()) {
            return Err(VoiError::InvalidUtility("non-finite utility"));
        }
    }

    let (baseline_best_idx, baseline_eu) = best_action_eu(prior, actions);
    let baseline_best_action = actions[baseline_best_idx].action.clone();

    let mut results = Vec::with_capacity(probes.len());
    for probe in probes {
        if !probe.cost.is_finite() || probe.cost < 0.0 {
            return Err(VoiError::InvalidCost);
        }
        if probe.outcome_likelihoods.is_empty() {
            return Err(VoiError::DimensionMismatch("probe must have >= 1 outcome"));
        }
        for row in &probe.outcome_likelihoods {
            if row.len() != n_states {
                return Err(VoiError::DimensionMismatch(
                    "likelihood row length != state count",
                ));
            }
            if row.iter().any(|&v| !v.is_finite() || v < 0.0) {
                return Err(VoiError::InvalidProbability(
                    "likelihood must be finite and >= 0",
                ));
            }
        }
        // Verify each state column sums to ~1.0.
        for s in 0..n_states {
            let col_sum: f64 = probe.outcome_likelihoods.iter().map(|row| row[s]).sum();
            if (col_sum - 1.0).abs() > 1e-6 {
                return Err(VoiError::InvalidProbability(
                    "probe likelihood column P(o|s) must sum to 1.0",
                ));
            }
        }

        let mut posterior_eu = 0.0;
        let mut post = vec![0.0; n_states];
        for row in &probe.outcome_likelihoods {
            let mut p_o = 0.0;
            for s in 0..n_states {
                let joint = prior[s] * row[s];
                post[s] = joint;
                p_o += joint;
            }
            if p_o > 0.0 {
                for p in &mut post {
                    *p /= p_o;
                }
                let (_, max_eu_given_o) = best_action_eu(&post, actions);
                posterior_eu += p_o * max_eu_given_o;
            }
        }
        // Jensen's inequality guarantees gross_voi >= 0; clamp tiny floating roundoff.
        let gross_voi = (posterior_eu - baseline_eu).max(0.0);
        let net_voi = gross_voi - probe.cost;
        results.push(VoiResult {
            probe_id: probe.probe_id.clone(),
            baseline_expected_utility: baseline_eu,
            posterior_expected_utility: posterior_eu,
            gross_voi,
            cost: probe.cost,
            net_voi,
            baseline_best_action: baseline_best_action.clone(),
        });
    }

    results.sort_by(|a, b| {
        b.net_voi
            .partial_cmp(&a.net_voi)
            .unwrap_or(Ordering::Equal)
            .then_with(|| a.probe_id.cmp(&b.probe_id))
    });
    Ok(results)
}

fn best_action_eu(probs: &[f64], actions: &[VoiActionUtility]) -> (usize, f64) {
    let mut best_idx = 0usize;
    let mut best_val = f64::NEG_INFINITY;
    for (idx, act) in actions.iter().enumerate() {
        let eu: f64 = probs
            .iter()
            .zip(act.utilities_by_state.iter())
            .map(|(&p, &u)| p * u)
            .sum();
        if eu > best_val {
            best_val = eu;
            best_idx = idx;
        }
    }
    (best_idx, best_val)
}
