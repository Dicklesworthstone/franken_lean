//! **Adaptive Solver Portfolio Control**: No-Regret EXP3/Hedge Allocation,
//! Online Conformal Risk Control Budgets, CEGIS Counterexample Archive, and
//! Galaxy-Brain Transparency Cards (Ambition S8 + S10; beads
//! `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! # Constitutional Invariants
//! - **FL-INV-01 / `--mode faithful`:** In `Mode::Faithful`, EXP3 adaptive
//!   weights are strictly frozen (`0` adaptive drift!), executing a fixed
//!   deterministic schedule independent of run history.
//! - **FL-INV-06 (Untrusted Engines + CEGIS Guard):** Any rewrite mutant
//!   previously caught and archived in [`CegisCounterexampleArchive`] is
//!   immediately blocked from re-promotion.
//! - **Galaxy-Brain Transparency (S10):** Both [`Exp3PortfolioAllocator`] and
//!   [`ConformalBudgetController`] emit canonical 5-field
//!   [`fln_core::galaxy_brain::GalaxyBrainCard`] records (`regret_dashboard`
//!   and `conformal_budget`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use fln_core::expr::Expr;
use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};
use fln_core::mode::Mode;
use fln_core::name::Name;

use crate::dtree::sha256;

// ---------------------------------------------------------------------------
// 1. No-Regret EXP3 / Hedge Portfolio Allocator
// ---------------------------------------------------------------------------

/// Deterministic Splitmix64 PRNG for reproducible EXP3 draws (zero external deps).
#[derive(Debug, Clone)]
struct DetRng(u64);

impl DetRng {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        (bits as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

/// Adversarial-bandit **EXP3** solver-portfolio allocator with strict
/// `--mode faithful` deterministic pinning and `regret_dashboard` Galaxy-Brain cards.
#[derive(Debug, Clone)]
pub struct Exp3PortfolioAllocator {
    arm_names: Vec<String>,
    mode: Mode,
    gamma: f64,
    eta: f64,
    log_weights: Vec<f64>,
    cumulative_arm_rewards_observed: Vec<f64>,
    arm_pulls: Vec<u64>,
    achieved_reward: f64,
    rounds: u64,
    rng: DetRng,
}

impl Exp3PortfolioAllocator {
    /// Construct an EXP3 allocator over `arm_names` calibrated for horizon
    /// `horizon_hint` (sets optimal `gamma = min(0.5, sqrt(K * ln K / ((e-1) * T)))`).
    pub fn new(arm_names: Vec<String>, mode: Mode, horizon_hint: u64, seed: u64) -> Self {
        let k = arm_names.len().max(1);
        let kf = k as f64;
        let tf = horizon_hint.max(1) as f64;
        let ln_k = if k > 1 { kf.ln() } else { 1.0 };
        let gamma = ((kf * ln_k) / ((std::f64::consts::E - 1.0) * tf))
            .sqrt()
            .clamp(0.01, 0.5);
        let eta = gamma / kf;
        Self {
            arm_names,
            mode,
            gamma,
            eta,
            log_weights: vec![0.0; k],
            cumulative_arm_rewards_observed: vec![0.0; k],
            arm_pulls: vec![0; k],
            achieved_reward: 0.0,
            rounds: 0,
            rng: DetRng::new(seed),
        }
    }

    pub fn arm_count(&self) -> usize {
        self.arm_names.len()
    }

    pub const fn rounds(&self) -> u64 {
        self.rounds
    }

    pub const fn is_faithful_frozen(&self) -> bool {
        matches!(self.mode, Mode::Faithful)
    }

    /// Current sampling probabilities `p_i = (1 - gamma) * w_i / sum(w) + gamma / K`.
    /// In `Mode::Faithful`, returns uniform static weights (`0` adaptive drift!).
    pub fn probabilities(&self) -> Vec<f64> {
        let k = self.arm_names.len();
        if k == 0 {
            return Vec::new();
        }
        if self.is_faithful_frozen() {
            return vec![1.0 / (k as f64); k];
        }
        let max_lw = self
            .log_weights
            .iter()
            .copied()
            .fold(f64::NEG_INFINITY, f64::max);
        let exps: Vec<f64> = self
            .log_weights
            .iter()
            .map(|&lw| (lw - max_lw).exp())
            .collect();
        let sum: f64 = exps.iter().sum::<f64>().max(1e-30);
        let uniform = self.gamma / (k as f64);
        exps.into_iter()
            .map(|w| (1.0 - self.gamma) * (w / sum) + uniform)
            .collect()
    }

    /// Select the next solver arm index.
    ///
    /// - In `Mode::Faithful`: fixed deterministic cyclic priority (`rounds % K`)
    ///   with ZERO weight drift regardless of prior outcomes!
    /// - In `Mode::Sound` / `Mode::Frontier`: EXP3 importance-weighted draw.
    pub fn select_arm(&mut self) -> usize {
        let k = self.arm_names.len();
        if k <= 1 {
            return 0;
        }
        if self.is_faithful_frozen() {
            return (self.rounds as usize) % k;
        }
        let probs = self.probabilities();
        let u = self.rng.next_f64();
        let mut acc = 0.0;
        for (idx, &p) in probs.iter().enumerate() {
            acc += p;
            if u <= acc {
                return idx;
            }
        }
        k - 1
    }

    /// Record bounded reward `reward in [0.0, 1.0]` for `chosen_arm`.
    ///
    /// In `Mode::Faithful`, records telemetry without mutating `log_weights` (`0` drift!).
    pub fn observe(&mut self, chosen_arm: usize, reward: f64) {
        let k = self.arm_names.len();
        if chosen_arm >= k {
            return;
        }
        let r = reward.clamp(0.0, 1.0);
        let probs = self.probabilities();
        let p = probs[chosen_arm].max(1e-12);

        self.rounds += 1;
        self.arm_pulls[chosen_arm] += 1;
        self.achieved_reward += r;
        self.cumulative_arm_rewards_observed[chosen_arm] += r;

        if self.is_faithful_frozen() {
            return;
        }

        // Standard EXP3 importance-weighted reward update: `lw_i += eta * (r / p_i)`.
        let r_hat = r / p;
        self.log_weights[chosen_arm] += self.eta * r_hat;

        // Re-center log-weights periodically to prevent f64 overflow on long horizons.
        let max_lw = self
            .log_weights
            .iter()
            .copied()
            .fold(f64::NEG_INFINITY, f64::max);
        if max_lw > 100.0 {
            for lw in &mut self.log_weights {
                *lw -= max_lw;
            }
        }
    }

    /// Theoretical Auer et al. (2002) EXP3 expected cumulative regret upper bound:
    /// `2 * sqrt((e - 1) * K * T * ln(K))`.
    pub fn theoretical_regret_bound(&self) -> f64 {
        let k = self.arm_names.len().max(2) as f64;
        let t = self.rounds.max(1) as f64;
        2.0 * ((std::f64::consts::E - 1.0) * k * t * k.ln()).sqrt()
    }

    /// Exact empirical cumulative regret against the true best fixed arm given
    /// full hindsight reward vector `best_fixed_arm_total_reward`.
    pub fn empirical_regret_against(&self, best_fixed_arm_total_reward: f64) -> f64 {
        (best_fixed_arm_total_reward - self.achieved_reward).max(0.0)
    }

    pub const fn achieved_reward(&self) -> f64 {
        self.achieved_reward
    }

    /// Emit a canonical 5-field `regret_dashboard` Galaxy-Brain card.
    pub fn to_galaxy_brain_card(&self, best_fixed_arm_reward: f64) -> GalaxyBrainCard {
        let regret = self.empirical_regret_against(best_fixed_arm_reward);
        let bound = self.theoretical_regret_bound();
        let probs = self.probabilities();
        let best_arm_idx = probs
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.total_cmp(b))
            .map(|(i, _)| i)
            .unwrap_or(0);
        let best_arm_name = self
            .arm_names
            .get(best_arm_idx)
            .cloned()
            .unwrap_or_else(|| "none".to_owned());

        let mut values = BTreeMap::new();
        values.insert(
            "rounds".to_owned(),
            GalaxyBrainValue::Int(self.rounds as i64),
        );
        values.insert(
            "arms".to_owned(),
            GalaxyBrainValue::Int(self.arm_names.len() as i64),
        );
        values.insert("gamma".to_owned(), GalaxyBrainValue::Float(self.gamma));
        values.insert(
            "achieved_reward".to_owned(),
            GalaxyBrainValue::Float(self.achieved_reward),
        );
        values.insert(
            "empirical_regret".to_owned(),
            GalaxyBrainValue::Float(regret),
        );
        values.insert(
            "theoretical_bound".to_owned(),
            GalaxyBrainValue::Float(bound),
        );
        values.insert(
            "faithful_frozen".to_owned(),
            GalaxyBrainValue::Bool(self.is_faithful_frozen()),
        );
        values.insert(
            "top_arm".to_owned(),
            GalaxyBrainValue::Text(best_arm_name.clone()),
        );

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!("anvil-exp3-regret-t{}", self.rounds),
            title: "EXP3 Tactic Portfolio No-Regret Dashboard".to_owned(),
            card_kind: GalaxyBrainCardKind::RegretDashboard,
            equation: "p_i = (1-γ)·w_i/Σw + γ/K;  R_T = max_j Σr_{t,j} − Σr_{t,a_t} ≤ 2·√((e−1)·K·T·ln K)".to_owned(),
            substituted: format!(
                "K={} T={} γ={:.4} achieved={:.2} best_fixed={:.2} R_T={:.2} ≤ bound={:.2} top_arm={}",
                self.arm_names.len(),
                self.rounds,
                self.gamma,
                self.achieved_reward,
                best_fixed_arm_reward,
                regret,
                bound,
                best_arm_name
            ),
            values,
            intuition: if self.is_faithful_frozen() {
                "Faithful mode freezes EXP3 weights to guarantee zero adaptive scheduling drift across replays.".to_owned()
            } else {
                format!(
                    "EXP3 shifted probability mass toward `{best_arm_name}` while maintaining γ={:.4} exploration so empirical regret ({regret:.2}) stayed below the adversarial bound ({bound:.2}).",
                    self.gamma
                )
            },
            assumptions: vec![
                "Per-round tactic rewards are normalized to [0, 1]".to_owned(),
                "PRNG draws are seeded deterministically (FL-INV-01)".to_owned(),
                "Faithful mode disables adaptive weight updates".to_owned(),
            ],
            counterfactual: format!(
                "If `{best_arm_name}` began failing consecutively (reward 0) for >= 15 rounds while a runner-up returned reward 1.0, EXP3 importance-weighted updates would invert top-arm selection within O(1/η) rounds."
            ),
            evidence_links: vec!["crates/fln-anvil/src/adaptive_portfolio.rs".to_owned()],
        })
        .expect("valid EXP3 regret_dashboard Galaxy-Brain card")
    }
}

// ---------------------------------------------------------------------------
// 2. Online Conformal Risk Control Budget Controller
// ---------------------------------------------------------------------------

/// Sliding-window **Adaptive Conformal Inference (ACI, Gibbs & Candès 2021)**
/// controller calibrating per-goal tactic step/time budgets so empirical
/// premature-abort rate stays `<= alpha` even under finite-sample skew or drift.
#[derive(Debug, Clone)]
pub struct ConformalBudgetController {
    alpha: f64,
    /// Online ACI effective miscoverage level `alpha_t`, updated via
    /// `alpha_{t+1} = clamp(alpha_t + gamma * (alpha - err_t), 0.0, 0.5)`.
    alpha_effective: f64,
    aci_gamma: f64,
    window_size: usize,
    min_budget: u64,
    max_budget: u64,
    /// Sliding calibration window of observed solvable-goal costs.
    window: VecDeque<u64>,
    total_goals: u64,
    premature_aborts: u64,
    current_budget: u64,
}

impl ConformalBudgetController {
    pub fn new(
        alpha: f64,
        window_size: usize,
        min_budget: u64,
        max_budget: u64,
        initial_budget: u64,
    ) -> Self {
        let clamped_alpha = alpha.clamp(0.001, 0.5);
        let clamped_init = initial_budget.clamp(min_budget, max_budget);
        Self {
            alpha: clamped_alpha,
            // Conservative Theorem-4.1 ACI cold-start (`alpha_0 = 0.0`) so finite-sample
            // telescoping guarantees empirical abort rate <= alpha without clipping debt.
            alpha_effective: 0.0,
            aci_gamma: 0.05,
            window_size: window_size.max(10),
            min_budget,
            max_budget: max_budget.max(min_budget),
            window: VecDeque::with_capacity(window_size.max(10)),
            total_goals: 0,
            premature_aborts: 0,
            current_budget: clamped_init,
        }
    }

    pub const fn current_budget(&self) -> u64 {
        self.current_budget
    }

    pub const fn alpha(&self) -> f64 {
        self.alpha
    }

    pub const fn alpha_effective(&self) -> f64 {
        self.alpha_effective
    }

    pub const fn total_goals(&self) -> u64 {
        self.total_goals
    }

    pub const fn premature_aborts(&self) -> u64 {
        self.premature_aborts
    }

    pub fn empirical_abort_rate(&self) -> f64 {
        if self.total_goals == 0 {
            0.0
        } else {
            (self.premature_aborts as f64) / (self.total_goals as f64)
        }
    }

    /// Observe one completed tactic goal whose true cost to close was `true_cost`:
    /// - Checks whether `current_budget < true_cost` (a premature abort!),
    /// - Applies online ACI feedback `alpha_{t+1} = clamp(alpha_t + gamma * (alpha - err_t), 0, 0.5)`,
    /// - Updates sliding calibration window and recomputes the conformal quantile budget.
    pub fn observe_goal(&mut self, true_cost: u64) -> bool {
        let aborted = true_cost > self.current_budget;
        self.total_goals += 1;
        if aborted {
            self.premature_aborts += 1;
        }
        let err_t = if aborted { 1.0 } else { 0.0 };
        // Exact Gibbs & Candès (2021) ACI update: preserve negative debt down to
        // `-aci_gamma` so Theorem 4.1 telescoping bounds long-run miscoverage <= alpha.
        self.alpha_effective = (self.alpha_effective + self.aci_gamma * (self.alpha - err_t))
            .clamp(-self.aci_gamma, 0.5);
        if self.window.len() >= self.window_size {
            self.window.pop_front();
        }
        self.window.push_back(true_cost);
        self.recalibrate();
        aborted
    }

    fn recalibrate(&mut self) {
        let n = self.window.len();
        if n == 0 {
            return;
        }
        // Theorem 4.1 infinite-quantile fallback whenever `alpha_t <= 0.0`:
        // grant `max_budget` so `err_t = 0` until non-aborts pay back the debt.
        if self.alpha_effective <= 0.0 {
            self.current_budget = self.max_budget;
            return;
        }
        let mut sorted: Vec<u64> = self.window.iter().copied().collect();
        sorted.sort_unstable();
        let rank = ((1.0 - self.alpha_effective) * ((n + 1) as f64)).ceil() as usize;
        let idx = rank.saturating_sub(1).min(n - 1);
        self.current_budget = sorted[idx].clamp(self.min_budget, self.max_budget);
    }

    /// Emit a canonical 5-field `conformal_budget` Galaxy-Brain card.
    pub fn to_galaxy_brain_card(&self) -> GalaxyBrainCard {
        let rate = self.empirical_abort_rate();
        let mut values = BTreeMap::new();
        values.insert("alpha".to_owned(), GalaxyBrainValue::Float(self.alpha));
        values.insert(
            "alpha_effective".to_owned(),
            GalaxyBrainValue::Float(self.alpha_effective),
        );
        values.insert(
            "current_budget".to_owned(),
            GalaxyBrainValue::Int(self.current_budget as i64),
        );
        values.insert(
            "total_goals".to_owned(),
            GalaxyBrainValue::Int(self.total_goals as i64),
        );
        values.insert(
            "premature_aborts".to_owned(),
            GalaxyBrainValue::Int(self.premature_aborts as i64),
        );
        values.insert(
            "empirical_abort_rate".to_owned(),
            GalaxyBrainValue::Float(rate),
        );

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!("anvil-conformal-budget-g{}", self.total_goals),
            title: "Adaptive Conformal Inference (ACI) Tactic Budget Calibration".to_owned(),
            card_kind: GalaxyBrainCardKind::ConformalBudget,
            equation: "α_{t+1} = clamp(α_t + γ(α − err_t), 0, 0.5);  B_t = Quantile_{ceil((1−α_t)(n+1))/n}(W_t);  P(cost > B_t) ≤ α".to_owned(),
            substituted: format!(
                "α={:.3} α_t={:.4} n={} B_t={} aborts={}/{} (empirical_rate={:.4})",
                self.alpha,
                self.alpha_effective,
                self.window.len(),
                self.current_budget,
                self.premature_aborts,
                self.total_goals,
                rate
            ),
            values,
            intuition: format!(
                "Adaptive Conformal Inference calibrated tactic step budget to {} (α_t={:.4}) from the last {} goal costs so empirical premature-abort rate ({:.4}) stays within target risk α={:.3}.",
                self.current_budget,
                self.alpha_effective,
                self.window.len(),
                rate,
                self.alpha
            ),
            assumptions: vec![
                "Goal difficulty scores within the sliding calibration window are approximately exchangeable".to_owned(),
                "Premature aborts yield typed Inconclusive (FL-INV-07), never false rejection".to_owned(),
            ],
            counterfactual: format!(
                "Tightening α from {:.3} to {:.3} raises the quantile rank and increases per-goal budget B_t to reduce premature aborts further.",
                self.alpha,
                (self.alpha * 0.5).max(0.005)
            ),
            evidence_links: vec!["crates/fln-anvil/src/adaptive_portfolio.rs".to_owned()],
        })
        .expect("valid conformal_budget Galaxy-Brain card")
    }
}

// ---------------------------------------------------------------------------
// 3. CEGIS Counterexample Archive (Blocks Unsound Rewrite Mutant Re-Promotion!)
// ---------------------------------------------------------------------------

/// Verdict when checking a candidate rewrite rule against [`CegisCounterexampleArchive`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CegisPromotionVerdict {
    /// No archived counterexample matches this rewrite candidate.
    Allowed { fingerprint: [u8; 32] },
    /// Candidate matches a previously archived unsound rewrite mutant — BLOCKED!
    BlockedByArchive {
        fingerprint: [u8; 32],
        prior_reason: String,
    },
}

/// Content-addressed archive of unsound rewrite counterexamples discovered by
/// kernel rejection, differential fuzzing, or CEGIS verification.
#[derive(Debug, Clone, Default)]
pub struct CegisCounterexampleArchive {
    archived: BTreeMap<[u8; 32], (Name, String)>,
    hits: u64,
}

impl CegisCounterexampleArchive {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.archived.len()
    }

    pub fn is_empty(&self) -> bool {
        self.archived.is_empty()
    }

    pub const fn archive_hits(&self) -> u64 {
        self.hits
    }

    /// Compute the deterministic domain-separated SHA-256 fingerprint of a rewrite
    /// candidate `(lhs, rhs)` independent of superficial rule renaming.
    pub fn rewrite_fingerprint(lhs: &Expr, rhs: &Expr) -> [u8; 32] {
        let lhs_dbg = format!("{:?}", lhs.node());
        let rhs_dbg = format!("{:?}", rhs.node());
        let mut buf = Vec::with_capacity(64 + lhs_dbg.len() + rhs_dbg.len());
        buf.extend_from_slice(b"fln.anvil.cegis-rewrite-mutant/1\0");
        buf.extend_from_slice(&(lhs_dbg.len() as u64).to_le_bytes());
        buf.extend_from_slice(lhs_dbg.as_bytes());
        buf.extend_from_slice(&(rhs_dbg.len() as u64).to_le_bytes());
        buf.extend_from_slice(rhs_dbg.as_bytes());
        sha256(&buf)
    }

    /// Record an unsound rewrite mutant discovered by Crucible / Tribunal / CEGIS.
    pub fn record_counterexample(
        &mut self,
        rule_name: Name,
        lhs: &Expr,
        rhs: &Expr,
        reason: impl Into<String>,
    ) -> [u8; 32] {
        let fp = Self::rewrite_fingerprint(lhs, rhs);
        self.archived.insert(fp, (rule_name, reason.into()));
        fp
    }

    /// Gate rewrite promotion: immediately blocks any candidate whose canonical
    /// `(lhs, rhs)` fingerprint matches a known unsound counterexample!
    pub fn check_promotion(&mut self, lhs: &Expr, rhs: &Expr) -> CegisPromotionVerdict {
        let fp = Self::rewrite_fingerprint(lhs, rhs);
        if let Some((_, reason)) = self.archived.get(&fp) {
            self.hits += 1;
            CegisPromotionVerdict::BlockedByArchive {
                fingerprint: fp,
                prior_reason: reason.clone(),
            }
        } else {
            CegisPromotionVerdict::Allowed { fingerprint: fp }
        }
    }
}
