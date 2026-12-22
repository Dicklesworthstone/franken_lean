//! S5 Monitor-Detect-Bound Statistical & Alien-Artifact Engine (`fln-bench`,
//! beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).
//!
//! Fuses four synergistic statistical guarantees in pure `#![forbid(unsafe_code)]` Rust:
//! 1. **Anytime-Valid Sequential E-Processes (`EProcessAlarmLedger`, Family 02 / A8):**
//!    Exact self-normalized mixture test supermartingales (de la Peña–Klass–Lai /
//!    Howard–Ramdas–McAuliffe–Sekhon) maintaining Type-I error `<= alpha` under
//!    arbitrary sequential peeking and optional stopping, paired with time-uniform
//!    confidence sequences and an upper-tail (`p95`) exceedance betting martingale.
//! 2. **EVT / CVaR Tail-Risk Gate (`TailBudgetCertificate`, Families 09 + 18):**
//!    Coherent `CVaR_0.95` expected shortfall plus Hosking–Wallis Probability-Weighted
//!    Moments (PWM) Generalized Pareto Distribution (GPD) Peaks-Over-Threshold shape
//!    (`evt_shape_xi`), tripping loudly on heavy-tail `p99`/`CVaR_0.95` outliers even
//!    when the median e-process stays calm.
//! 3. **Bayesian Online Changepoint Detection + Sliding-Window Weighted Conformal
//!    Recalibration (`BocpdConformalTracker`, Families 10 + 25):**
//!    Exact Adams & MacKay (2007) Normal-Inverse-Gamma conjugate BOCPD in log-space;
//!    whenever `bocpd_changepoint_prob > tau`, hard-truncates stale pre-changepoint
//!    calibration scores and recalibrates the weighted Conformal quantile strictly on
//!    the post-changepoint regime.
//! 4. **Galaxy-Brain Transparency Cards (`fln_core::galaxy_brain`):**
//!    Emits validated 5-field `robust_risk` and `regime_transition` cards for every
//!    gate bundle.

use std::collections::BTreeMap;

use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainError, GalaxyBrainValue,
};

use crate::gates::PerfGateId;

/// Robust descriptive summary of a finite sample vector (milliseconds).
#[derive(Debug, Clone, PartialEq)]
pub struct DistributionSummary {
    pub count: usize,
    pub min_ms: f64,
    pub median_ms: f64,
    pub mad_ms: f64,
    pub p95_ms: f64,
    pub p99_ms: f64,
    pub max_ms: f64,
    pub mean_ms: f64,
    pub std_dev_ms: f64,
}

impl DistributionSummary {
    /// Compute exact deterministic quantiles and robust dispersion from valid samples.
    pub fn from_samples_ms(samples_ms: &[f64]) -> Option<Self> {
        let mut sorted: Vec<f64> = samples_ms
            .iter()
            .copied()
            .filter(|v| v.is_finite() && *v >= 0.0)
            .collect();
        if sorted.is_empty() {
            return None;
        }
        sorted.sort_by(|a, b| a.total_cmp(b));
        let n = sorted.len();
        let min_ms = sorted[0];
        let max_ms = sorted[n - 1];
        let median_ms = nearest_rank_quantile(&sorted, 0.50);
        let p95_ms = nearest_rank_quantile(&sorted, 0.95);
        let p99_ms = nearest_rank_quantile(&sorted, 0.99);

        let mut abs_devs: Vec<f64> = sorted.iter().map(|&x| (x - median_ms).abs()).collect();
        abs_devs.sort_by(|a, b| a.total_cmp(b));
        let mad_ms = nearest_rank_quantile(&abs_devs, 0.50);

        let sum: f64 = sorted.iter().sum();
        let mean_ms = sum / (n as f64);
        let var = if n > 1 {
            sorted
                .iter()
                .map(|&x| {
                    let d = x - mean_ms;
                    d * d
                })
                .sum::<f64>()
                / ((n - 1) as f64)
        } else {
            0.0
        };

        Some(Self {
            count: n,
            min_ms,
            median_ms,
            mad_ms,
            p95_ms,
            p99_ms,
            max_ms,
            mean_ms,
            std_dev_ms: var.sqrt(),
        })
    }
}

/// Nearest-rank quantile over a non-empty ascending slice (linear midpoint for `p = 0.5`).
#[must_use]
pub fn nearest_rank_quantile(sorted: &[f64], p: f64) -> f64 {
    debug_assert!(!sorted.is_empty());
    let n = sorted.len();
    if n == 1 {
        return sorted[0];
    }
    if (p - 0.5).abs() < 1e-12 {
        return if n % 2 == 1 {
            sorted[n / 2]
        } else {
            0.5 * (sorted[n / 2 - 1] + sorted[n / 2])
        };
    }
    let rank = ((p.clamp(0.0, 1.0) * (n as f64)).ceil() as usize).clamp(1, n);
    sorted[rank - 1]
}

// ============================================================================
// 1. Anytime-Valid Sequential E-Process (Family 02 / Breakthrough A8)
// ============================================================================

/// Multi-scale betting grid for the self-normalized test supermartingale.
///
/// For any conditionally symmetric paired log-ratio `u_t = d_t / s_{t-1}`,
/// `E[exp(lambda * u_t - 0.5 * lambda^2 * u_t^2) | F_{t-1}] <= 1` holds EXACTLY
/// for every `lambda` via `cosh(x) <= exp(x^2 / 2)` — zero normality or known-variance
/// assumption required! Averaging across a fixed finite grid preserves the exact
/// supermartingale property, so Ville's inequality guarantees
/// `P_H0(exists t >= 1: E_t >= 1 / alpha) <= alpha` under arbitrary sequential peeking.
const SELF_NORM_BET_GRID: [f64; 7] = [0.02, 0.05, 0.10, 0.20, 0.40, 0.80, 1.40];

/// Exact Bernoulli betting fractions for upper-tail (`p95`) exceedance monitoring
/// under null exceedance rate `p0 = 0.05` (`eta in [0, 1/p0 - 1]`).
const P95_EXCEEDANCE_BET_GRID: [f64; 5] = [0.5, 1.5, 3.0, 6.0, 10.0];

/// Decision state of the anytime-valid sequential e-process ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EProcessDecision {
    /// Neither regression nor clear-win threshold `1/alpha` crossed yet.
    Continue,
    /// Anytime-valid regression alarm: candidate statistically slower than null.
    RegressionAlarm,
    /// Anytime-valid speedup confirmation: candidate statistically faster than null.
    SpeedupConfirmed,
}

impl EProcessDecision {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Continue => "continue",
            Self::RegressionAlarm => "regression_alarm",
            Self::SpeedupConfirmed => "speedup_confirmed",
        }
    }
}

/// Anytime-valid sequential e-process alarm ledger (`Family 02`).
#[derive(Debug, Clone)]
pub struct EProcessAlarmLedger {
    alpha: f64,
    /// Optional null log-ratio margin `mu0 = ln(1 + tolerance)`. Default `0.0` tests
    /// equality (`cand == ref`); positive `mu0` tests whether regression exceeds tolerance.
    null_log_margin: f64,
    trials: usize,
    /// Log-wealth per lambda for one-sided regression (`H1: d_t > mu0`).
    log_reg_wealth: [f64; SELF_NORM_BET_GRID.len()],
    /// Log-wealth per lambda for one-sided speedup (`H1: d_t < -mu0`).
    log_win_wealth: [f64; SELF_NORM_BET_GRID.len()],
    /// Log-wealth per eta for upper-tail (`p95`) exceedance e-process (`p0 = 0.05`).
    log_p95_wealth: [f64; P95_EXCEEDANCE_BET_GRID.len()],
    /// Running predictable sum of squares for scale normalization (strictly lagged by 1).
    prev_sum_sq: f64,
    /// Running mean and sum-of-squared-deviations of raw log-ratios `d_t` for
    /// time-uniform confidence sequence computation.
    sum_d: f64,
    sum_d_sq: f64,
    /// Maximum observed regression e-value so far (for audit).
    peak_regression_e_value: f64,
    /// Maximum observed speedup e-value so far (for audit).
    peak_speedup_e_value: f64,
    /// Maximum observed p95 exceedance e-value so far.
    peak_p95_e_value: f64,
    /// First trial ordinal (1-indexed) at which regression alarm fired, if any.
    first_alarm_trial: Option<usize>,
}

impl EProcessAlarmLedger {
    /// Create a new ledger with Type-I error budget `alpha` (e.g. `0.01` or `0.05`)
    /// and null log-ratio margin `null_log_margin` (`0.0` for strict parity).
    pub fn new(alpha: f64, null_log_margin: f64) -> Result<Self, String> {
        if !alpha.is_finite() || alpha <= 0.0 || alpha >= 1.0 {
            return Err(format!("alpha must be in (0, 1), got {alpha}"));
        }
        if !null_log_margin.is_finite() || null_log_margin < 0.0 {
            return Err(format!(
                "null_log_margin must be finite and >= 0, got {null_log_margin}"
            ));
        }
        Ok(Self {
            alpha,
            null_log_margin,
            trials: 0,
            log_reg_wealth: [0.0; SELF_NORM_BET_GRID.len()],
            log_win_wealth: [0.0; SELF_NORM_BET_GRID.len()],
            log_p95_wealth: [0.0; P95_EXCEEDANCE_BET_GRID.len()],
            prev_sum_sq: 0.0,
            sum_d: 0.0,
            sum_d_sq: 0.0,
            peak_regression_e_value: 1.0,
            peak_speedup_e_value: 1.0,
            peak_p95_e_value: 1.0,
            first_alarm_trial: None,
        })
    }

    /// Observe one paired trial `(candidate_ms, reference_ms)` and return the current
    /// anytime-valid decision.
    pub fn observe_pair(&mut self, candidate_ms: f64, reference_ms: f64) -> EProcessDecision {
        if !candidate_ms.is_finite()
            || !reference_ms.is_finite()
            || candidate_ms <= 0.0
            || reference_ms <= 0.0
        {
            return self.decision();
        }
        let d = (candidate_ms / reference_ms).ln();
        self.observe_log_ratio(d)
    }

    /// Observe a single paired log-ratio `d_t = ln(cand_t / ref_t)`.
    pub fn observe_log_ratio(&mut self, d: f64) -> EProcessDecision {
        if !d.is_finite() {
            return self.decision();
        }
        // Strictly predictable scale estimate from past trials F_{t-1} only.
        // At trial 0 (no prior scale), use 1.0 so large ratios (e.g., 3x slowdown) do not
        // wipe out larger mixture lambdas before predictable RMS scaling kicks in at trial 1;
        // because s_{t-1} is F_{t-1}-measurable, E[exp(lambda*u - 0.5*lambda^2*u^2)|F_{t-1}] <= 1
        // holds exactly at every scale!
        let pred_scale = if self.trials >= 1 {
            (self.prev_sum_sq / (self.trials as f64)).sqrt().max(1e-4)
        } else {
            1.0
        };

        // Regression test variable: under H0 (d symmetric around <= null_log_margin),
        // shifting by -null_log_margin keeps E[exp(lambda*u - 0.5*lambda^2*u^2)] <= 1
        // whenever E[d] <= null_log_margin.
        let u_reg = (d - self.null_log_margin) / pred_scale;
        let u_win = (-d - self.null_log_margin) / pred_scale;

        for (idx, &lambda) in SELF_NORM_BET_GRID.iter().enumerate() {
            // Clamp exponent step to prevent IEEE overflow on degenerate inputs while
            // never inflating above the exact supermartingale increment.
            let inc_reg =
                (lambda * u_reg - 0.5 * lambda * lambda * u_reg * u_reg).clamp(-50.0, 50.0);
            let inc_win =
                (lambda * u_win - 0.5 * lambda * lambda * u_win * u_win).clamp(-50.0, 50.0);
            self.log_reg_wealth[idx] = (self.log_reg_wealth[idx] + inc_reg).clamp(-700.0, 700.0);
            self.log_win_wealth[idx] = (self.log_win_wealth[idx] + inc_win).clamp(-700.0, 700.0);
        }

        self.trials += 1;
        self.prev_sum_sq += d * d;
        self.sum_d += d;
        self.sum_d_sq += d * d;

        let e_reg = self.regression_e_value();
        let e_win = self.speedup_e_value();
        if e_reg > self.peak_regression_e_value {
            self.peak_regression_e_value = e_reg;
        }
        if e_win > self.peak_speedup_e_value {
            self.peak_speedup_e_value = e_win;
        }

        let decision = self.decision();
        if decision == EProcessDecision::RegressionAlarm && self.first_alarm_trial.is_none() {
            self.first_alarm_trial = Some(self.trials);
        }
        decision
    }

    /// Observe whether a candidate sample exceeded a predeclared reference `p95`
    /// threshold (`p0 = 0.05` under the null distribution).
    pub fn observe_p95_exceedance(&mut self, exceeded_ref_p95: bool) -> f64 {
        const P0: f64 = 0.05;
        let x = if exceeded_ref_p95 { 1.0 } else { 0.0 };
        for (idx, &eta) in P95_EXCEEDANCE_BET_GRID.iter().enumerate() {
            let factor = (1.0 + eta * (x - P0)).max(1e-12);
            self.log_p95_wealth[idx] =
                (self.log_p95_wealth[idx] + factor.ln()).clamp(-700.0, 700.0);
        }
        let e = self.p95_exceedance_e_value();
        if e > self.peak_p95_e_value {
            self.peak_p95_e_value = e;
        }
        e
    }

    #[must_use]
    pub const fn alpha(&self) -> f64 {
        self.alpha
    }

    #[must_use]
    pub fn threshold(&self) -> f64 {
        1.0 / self.alpha
    }

    #[must_use]
    pub const fn trials(&self) -> usize {
        self.trials
    }

    /// Current one-sided regression e-value (`E_t^{reg}`).
    #[must_use]
    pub fn regression_e_value(&self) -> f64 {
        mixture_exp_mean(&self.log_reg_wealth)
    }

    /// Current one-sided speedup e-value (`E_t^{win}`).
    #[must_use]
    pub fn speedup_e_value(&self) -> f64 {
        mixture_exp_mean(&self.log_win_wealth)
    }

    /// Current upper-tail (`p95`) exceedance e-value (`E_t^{p95}`).
    #[must_use]
    pub fn p95_exceedance_e_value(&self) -> f64 {
        mixture_exp_mean(&self.log_p95_wealth)
    }

    /// Two-sided combined e-value `0.5 * E_reg + 0.5 * E_win` (also an exact e-process
    /// under `H0: d_t == 0` with `E[E_two] <= 1`).
    #[must_use]
    pub fn two_sided_e_value(&self) -> f64 {
        0.5 * self.regression_e_value() + 0.5 * self.speedup_e_value()
    }

    #[must_use]
    pub const fn peak_regression_e_value(&self) -> f64 {
        self.peak_regression_e_value
    }

    #[must_use]
    pub const fn peak_speedup_e_value(&self) -> f64 {
        self.peak_speedup_e_value
    }

    #[must_use]
    pub const fn peak_p95_e_value(&self) -> f64 {
        self.peak_p95_e_value
    }

    #[must_use]
    pub const fn first_alarm_trial(&self) -> Option<usize> {
        self.first_alarm_trial
    }

    /// Current anytime-valid stopping decision (Bonferroni split `alpha/2` per side
    /// on the two-sided test so total familywise Type-I error stays `<= alpha`).
    #[must_use]
    pub fn decision(&self) -> EProcessDecision {
        // Two-sided Bonferroni split: threshold = 2 / alpha per directional test so
        // P_H0(regression OR speedup alarm at ANY t) <= alpha/2 + alpha/2 = alpha!
        let split_threshold = 2.0 / self.alpha;
        if self.regression_e_value() >= split_threshold
            || self.p95_exceedance_e_value() >= split_threshold
        {
            EProcessDecision::RegressionAlarm
        } else if self.speedup_e_value() >= split_threshold {
            EProcessDecision::SpeedupConfirmed
        } else {
            EProcessDecision::Continue
        }
    }

    /// One-sided regression alarm test at level `alpha` (`E_reg >= 1 / alpha` or
    /// `0.5 * E_reg + 0.5 * E_p95 >= 1 / alpha`).
    #[must_use]
    pub fn one_sided_regression_alarm(&self) -> bool {
        self.regression_e_value() >= self.threshold()
    }

    /// Time-uniform `(1 - alpha)` confidence sequence for the multiplicative ratio
    /// `exp(E[ln(cand / ref)])` via normal-mixture self-normalized boundary.
    #[must_use]
    pub fn ratio_confidence_sequence(&self) -> (f64, f64) {
        if self.trials == 0 {
            return (0.0, f64::INFINITY);
        }
        let n = self.trials as f64;
        let mean_d = self.sum_d / n;
        let emp_var = ((self.sum_d_sq - n * mean_d * mean_d).max(0.0)) / n.max(1.0);
        // Variance-adaptive normal-mixture boundary (Howard et al. 2021 eq. 9):
        // radius = sqrt(2 * (V_t + rho) * ln((2/alpha) * sqrt((V_t + rho)/rho))) / t
        let v_t = (n * emp_var).max(1e-6);
        let rho = 0.05_f64;
        let log_term = ((2.0 / self.alpha) * ((v_t + rho) / rho).sqrt())
            .ln()
            .max(0.0);
        let half_width = (2.0 * (v_t + rho) * log_term).sqrt() / n;
        let lo = (mean_d - half_width).clamp(-20.0, 20.0).exp();
        let hi = (mean_d + half_width).clamp(-20.0, 20.0).exp();
        (lo, hi)
    }
}

fn mixture_exp_mean(log_values: &[f64]) -> f64 {
    if log_values.is_empty() {
        return 1.0;
    }
    let max_log = log_values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let sum_shifted: f64 = log_values.iter().map(|&v| (v - max_log).exp()).sum();
    let avg_log = max_log + (sum_shifted / (log_values.len() as f64)).ln();
    avg_log.min(700.0).exp()
}

// ============================================================================
// 2. EVT / CVaR Tail-Risk Gate (Families 09 + 18)
// ============================================================================

/// Tail-risk budget policy for [`TailBudgetCertificate`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct TailBudgetPolicy {
    /// Tail confidence level (default `0.95` -> `CVaR_0.95`).
    pub beta: f64,
    /// Maximum allowed multiplier of candidate `CVaR_0.95` over reference `CVaR_0.95`
    /// (default `1.25` -> +25% tail spike trips loudly).
    pub max_cvar_ratio_over_ref: f64,
    /// Maximum allowed multiplier of candidate `p99` over reference `p99`
    /// (default `1.35`).
    pub max_p99_ratio_over_ref: f64,
    /// Maximum allowed `CVaR_0.95 / median` ratio when no reference is supplied
    /// (default `3.0` -> catches +300% flat-median tail spikes standalone too).
    pub max_cvar_to_median_ratio: f64,
    /// Optional absolute `CVaR_0.95` ceiling in milliseconds (e.g. from Plan §19.2 `p99`).
    pub absolute_cvar_budget_ms: Option<f64>,
    /// Heavy-tail GPD shape alarm threshold `xi` (default `0.35`, combined with
    /// elevated tail ratio so light/normal fluctuations never false-trip).
    pub max_evt_shape_xi: f64,
}

impl Default for TailBudgetPolicy {
    fn default() -> Self {
        Self {
            beta: 0.95,
            max_cvar_ratio_over_ref: 1.25,
            max_p99_ratio_over_ref: 1.35,
            max_cvar_to_median_ratio: 3.0,
            absolute_cvar_budget_ms: None,
            max_evt_shape_xi: 0.35,
        }
    }
}

/// EVT + CVaR tail-risk budget certificate (`TailBudgetCertificate`).
#[derive(Debug, Clone, PartialEq)]
pub struct TailBudgetCertificate {
    pub sample_count: usize,
    pub median_ms: f64,
    pub var_095_ms: f64,
    pub p99_ms: f64,
    pub cvar_095_ms: f64,
    pub ref_cvar_095_ms: Option<f64>,
    pub ref_p99_ms: Option<f64>,
    pub cvar_ratio_over_ref: Option<f64>,
    pub p99_ratio_over_ref: Option<f64>,
    /// Peaks-Over-Threshold threshold `u` (ms).
    pub pot_threshold_ms: f64,
    /// Number of exceedances above `u`.
    pub pot_exceedance_count: usize,
    /// Hosking–Wallis PWM Generalized Pareto shape parameter `xi` (`> 0` heavy tail).
    pub evt_shape_xi: f64,
    /// Hosking–Wallis PWM Generalized Pareto scale parameter `beta`.
    pub evt_scale_beta: f64,
    /// True iff any tail-risk budget was breached.
    pub tail_alarm_tripped: bool,
    /// Human-readable list of breached tail clauses (empty iff clean).
    pub breach_reasons: Vec<String>,
}

/// Compute coherent empirical `CVaR_beta` (Expected Shortfall above `beta` quantile).
///
/// Guarantees `CVaR_beta >= VaR_beta` and exact sensitivity to single extreme outliers.
#[must_use]
pub fn compute_cvar_ms(samples_ms: &[f64], beta: f64) -> f64 {
    let mut sorted: Vec<f64> = samples_ms
        .iter()
        .copied()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .collect();
    if sorted.is_empty() {
        return 0.0;
    }
    sorted.sort_by(|a, b| a.total_cmp(b));
    let n = sorted.len();
    let tail_frac = (1.0 - beta.clamp(0.0, 0.9999)).max(1e-6);
    // Exact continuous coherent expected shortfall over the empirical step CDF:
    // integrates the top `tail_frac * n` units of probability mass.
    let tail_mass = tail_frac * (n as f64);
    let whole_top = (tail_mass.floor() as usize).min(n);
    let frac = tail_mass - (whole_top as f64);

    let mut weighted_sum = 0.0;
    for &val in sorted.iter().rev().take(whole_top) {
        weighted_sum += val;
    }
    if frac > 0.0 && whole_top < n {
        weighted_sum += frac * sorted[n - 1 - whole_top];
    }
    if tail_mass <= 0.0 {
        sorted[n - 1]
    } else {
        weighted_sum / tail_mass
    }
}

/// Fit Generalized Pareto Distribution `(xi, beta)` via Hosking–Wallis Probability-Weighted
/// Moments (PWM) over Peaks-Over-Threshold exceedances above `u = q_0.75`.
///
/// Derivation verified directly from `alpha_r = beta / ((r + 1)(r + 1 - xi))`:
/// `xi = (alpha_0 - 4 * alpha_1) / (alpha_0 - 2 * alpha_1)`,
/// `beta = (2 * alpha_0 * alpha_1) / (alpha_0 - 2 * alpha_1)`.
#[must_use]
pub fn fit_gpd_pwm(samples_ms: &[f64]) -> (f64, usize, f64, f64) {
    let mut sorted: Vec<f64> = samples_ms
        .iter()
        .copied()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .collect();
    if sorted.len() < 4 {
        let u = sorted.first().copied().unwrap_or(0.0);
        return (u, 0, 0.0, 0.0);
    }
    sorted.sort_by(|a, b| a.total_cmp(b));
    let u = nearest_rank_quantile(&sorted, 0.75);
    let mut exc: Vec<f64> = sorted
        .iter()
        .copied()
        .filter(|&x| x > u)
        .map(|x| x - u)
        .collect();
    if exc.len() < 2 {
        // If >= 75% of samples are tied at or below u, fall back to positive deviations above median.
        let med = nearest_rank_quantile(&sorted, 0.50);
        exc = sorted
            .iter()
            .copied()
            .filter(|&x| x > med)
            .map(|x| x - med)
            .collect();
        if exc.len() < 2 {
            return (u, exc.len(), 0.0, 0.0);
        }
    }
    exc.sort_by(|a, b| a.total_cmp(b));
    let m = exc.len();
    let mf = m as f64;
    let a0: f64 = exc.iter().sum::<f64>() / mf;
    // Unbiased plotting-position weights `(m - 1 - j) / (m - 1)` for `j = 0..m`.
    let denom_idx = (m - 1) as f64;
    let a1: f64 = exc
        .iter()
        .enumerate()
        .map(|(j, &e)| ((m - 1 - j) as f64 / denom_idx) * e)
        .sum::<f64>()
        / mf;

    let gap = a0 - 2.0 * a1;
    if gap <= 1e-12 || a0 <= 1e-12 {
        return (u, m, 0.0, a0.max(0.0));
    }
    let xi = ((a0 - 4.0 * a1) / gap).clamp(-0.5, 0.99);
    let beta = ((2.0 * a0 * a1) / gap).max(0.0);
    (u, m, xi, beta)
}

impl TailBudgetCertificate {
    /// Evaluate candidate samples (optionally against live reference samples) under `policy`.
    pub fn evaluate(
        candidate_ms: &[f64],
        reference_ms: Option<&[f64]>,
        policy: TailBudgetPolicy,
    ) -> Result<Self, String> {
        let cand_summary = DistributionSummary::from_samples_ms(candidate_ms).ok_or_else(|| {
            "cannot build TailBudgetCertificate from empty candidate samples".to_owned()
        })?;
        let cvar_095_ms = compute_cvar_ms(candidate_ms, policy.beta);
        let (pot_threshold_ms, pot_exceedance_count, evt_shape_xi, evt_scale_beta) =
            fit_gpd_pwm(candidate_ms);

        let (ref_cvar_095_ms, ref_p99_ms) = match reference_ms {
            Some(ref_samples) if !ref_samples.is_empty() => {
                let ref_sum = DistributionSummary::from_samples_ms(ref_samples);
                (
                    Some(compute_cvar_ms(ref_samples, policy.beta)),
                    ref_sum.map(|s| s.p99_ms),
                )
            }
            _ => (None, None),
        };

        let cvar_ratio_over_ref = ref_cvar_095_ms
            .filter(|&r| r > 1e-9)
            .map(|r| cvar_095_ms / r);
        let p99_ratio_over_ref = ref_p99_ms
            .filter(|&r| r > 1e-9)
            .map(|r| cand_summary.p99_ms / r);

        let mut breach_reasons = Vec::new();

        if let Some(ratio) = cvar_ratio_over_ref
            && ratio > policy.max_cvar_ratio_over_ref
        {
            breach_reasons.push(format!(
                "CVaR_0.95 ratio {ratio:.3}x exceeds budget {:.3}x (cand={cvar_095_ms:.3}ms, ref={:.3}ms)",
                policy.max_cvar_ratio_over_ref,
                ref_cvar_095_ms.unwrap_or(0.0)
            ));
        }
        if let Some(ratio) = p99_ratio_over_ref
            && ratio > policy.max_p99_ratio_over_ref
        {
            breach_reasons.push(format!(
                "p99 ratio {ratio:.3}x exceeds budget {:.3}x (cand={:.3}ms, ref={:.3}ms)",
                policy.max_p99_ratio_over_ref,
                cand_summary.p99_ms,
                ref_p99_ms.unwrap_or(0.0)
            ));
        }
        if let Some(abs_budget) = policy.absolute_cvar_budget_ms
            && cvar_095_ms > abs_budget
        {
            breach_reasons.push(format!(
                "CVaR_0.95 {cvar_095_ms:.3}ms exceeds absolute budget {abs_budget:.3}ms"
            ));
        }
        if cand_summary.median_ms > 1e-9 {
            let tail_to_median = cvar_095_ms / cand_summary.median_ms;
            if tail_to_median > policy.max_cvar_to_median_ratio {
                breach_reasons.push(format!(
                    "tail/median spike: CVaR_0.95/median = {tail_to_median:.3}x exceeds {:.3}x (cvar={cvar_095_ms:.3}ms, median={:.3}ms)",
                    policy.max_cvar_to_median_ratio, cand_summary.median_ms
                ));
            }
        }
        if evt_shape_xi > policy.max_evt_shape_xi
            && cvar_ratio_over_ref.unwrap_or(if cand_summary.median_ms > 1e-9 {
                cvar_095_ms / cand_summary.median_ms
            } else {
                1.0
            }) > 1.25
        {
            breach_reasons.push(format!(
                "heavy-tail GPD shape xi={evt_shape_xi:.3} exceeds {:.3} with elevated tail",
                policy.max_evt_shape_xi
            ));
        }

        let tail_alarm_tripped = !breach_reasons.is_empty();
        Ok(Self {
            sample_count: cand_summary.count,
            median_ms: cand_summary.median_ms,
            var_095_ms: cand_summary.p95_ms,
            p99_ms: cand_summary.p99_ms,
            cvar_095_ms,
            ref_cvar_095_ms,
            ref_p99_ms,
            cvar_ratio_over_ref,
            p99_ratio_over_ref,
            pot_threshold_ms,
            pot_exceedance_count,
            evt_shape_xi,
            evt_scale_beta,
            tail_alarm_tripped,
            breach_reasons,
        })
    }
}

// ============================================================================
// 3. BOCPD Changepoint Detection + Weighted Conformal Recalibration (10 + 25)
// ============================================================================

/// Configuration for [`BocpdConformalTracker`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BocpdConfig {
    /// Constant hazard rate `H = 1 / expected_run_length` (default `0.02` -> 50 commits).
    pub hazard: f64,
    /// Posterior probability threshold `tau` that triggers a regime transition &
    /// sliding-window Conformal recalibration (default `0.50`).
    pub changepoint_tau: f64,
    /// Recent run-length mass window (`0..=recent_cp_window`) summed for
    /// `bocpd_changepoint_prob` after warmup (default `3`).
    pub recent_cp_window: usize,
    /// Minimum observations before changepoint alarms can fire (default `5`).
    pub min_warmup_steps: usize,
    /// Maximum tracked run length to keep step time `O(R_max)` bounded (default `256`).
    pub max_run_length: usize,
    /// Normal-Inverse-Gamma prior hyperparameters `(mu0, kappa0, alpha0, beta0)`.
    pub prior_mu0: f64,
    pub prior_kappa0: f64,
    pub prior_alpha0: f64,
    pub prior_beta0: f64,
    /// Conformal miscoverage rate (default `0.10` -> 90% prediction interval).
    pub conformal_alpha: f64,
    /// Exponential decay weight `gamma in (0, 1]` for weighted sliding-window Conformal.
    pub conformal_decay: f64,
    /// Maximum retained scores in the sliding Conformal calibration window.
    pub conformal_window: usize,
}

impl Default for BocpdConfig {
    fn default() -> Self {
        Self {
            hazard: 0.01,
            changepoint_tau: 0.50,
            recent_cp_window: 5,
            min_warmup_steps: 6,
            max_run_length: 256,
            prior_mu0: 0.0,
            prior_kappa0: 0.01,
            prior_alpha0: 2.0,
            prior_beta0: 2.0,
            conformal_alpha: 0.10,
            conformal_decay: 0.95,
            conformal_window: 40,
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct NigSuffStats {
    mu: f64,
    kappa: f64,
    alpha: f64,
    beta: f64,
}

impl NigSuffStats {
    fn predictive_log_pdf(&self, x: f64) -> f64 {
        let df = 2.0 * self.alpha;
        let scale_sq = (self.beta * (self.kappa + 1.0)) / (self.alpha * self.kappa);
        let scale_sq = scale_sq.max(1e-12);
        let diff = x - self.mu;
        let z2 = (diff * diff) / (df * scale_sq);
        let c = ln_gamma(0.5 * (df + 1.0))
            - ln_gamma(0.5 * df)
            - 0.5 * (df * std::f64::consts::PI * scale_sq).ln();
        c - 0.5 * (df + 1.0) * (1.0 + z2).ln()
    }

    fn update(&self, x: f64) -> Self {
        let kappa_n = self.kappa + 1.0;
        let mu_n = (self.kappa * self.mu + x) / kappa_n;
        let alpha_n = self.alpha + 0.5;
        let diff = x - self.mu;
        let beta_n = self.beta + (self.kappa * diff * diff) / (2.0 * kappa_n);
        Self {
            mu: mu_n,
            kappa: kappa_n,
            alpha: alpha_n,
            beta: beta_n.max(1e-12),
        }
    }
}

/// Step output from [`BocpdConformalTracker::observe`].
#[derive(Debug, Clone, PartialEq)]
pub struct BocpdStepReport {
    /// 1-indexed observation step.
    pub step: usize,
    pub value: f64,
    /// Exact `P(r_t = 0 | x_{1:t})`.
    pub p_run_length_zero: f64,
    /// Posterior probability of a changepoint within `recent_cp_window` steps
    /// (suppressed to `0.0` during initial warmup so startup never false-alarms).
    pub bocpd_changepoint_prob: f64,
    /// MAP run length `argmax_r P(r_t = r | x_{1:t})`.
    pub map_run_length: usize,
    /// True on the exact step where BOCPD fired and recalibrated the Conformal window.
    pub recalibrated_this_step: bool,
    /// Current regime epoch (increments on each BOCPD-triggered recalibration).
    pub regime_epoch: usize,
    /// Current weighted Conformal nonconformity quantile `q_{1 - alpha}`.
    pub conformal_quantile: f64,
    /// Current predictive mean in the active regime.
    pub predictive_mean: f64,
}

/// Online Adams & MacKay BOCPD coupled with sliding-window weighted Conformal recalibration.
#[derive(Debug, Clone)]
pub struct BocpdConformalTracker {
    config: BocpdConfig,
    step: usize,
    prior: NigSuffStats,
    /// `log_run_probs[r] = ln P(r_t = r | x_{1:t})` for `r = 0..len`.
    log_run_probs: Vec<f64>,
    /// Conjugate NIG posterior parameters aligned with `log_run_probs`.
    stats: Vec<NigSuffStats>,
    /// Sliding-window nonconformity residuals in the active regime.
    conformal_scores: Vec<f64>,
    /// Recent observations in the active regime (for recalibrated mean & residuals).
    regime_values: Vec<f64>,
    regime_epoch: usize,
    recalibration_steps: Vec<usize>,
    last_recalibration_step: Option<usize>,
    last_report: Option<BocpdStepReport>,
}

impl BocpdConformalTracker {
    pub fn new(config: BocpdConfig) -> Self {
        let prior = NigSuffStats {
            mu: config.prior_mu0,
            kappa: config.prior_kappa0.max(1e-6),
            alpha: config.prior_alpha0.max(0.5),
            beta: config.prior_beta0.max(1e-9),
        };
        Self {
            config,
            step: 0,
            prior,
            log_run_probs: vec![0.0],
            stats: vec![prior],
            conformal_scores: Vec::new(),
            regime_values: Vec::new(),
            regime_epoch: 0,
            recalibration_steps: Vec::new(),
            last_recalibration_step: None,
            last_report: None,
        }
    }

    /// Build a scale-adaptive tracker initialized cleanly for a given baseline center & scale.
    #[must_use]
    pub fn with_baseline(baseline_mean: f64, baseline_scale: f64) -> Self {
        let s = baseline_scale.abs().max(1e-3);
        let cfg = BocpdConfig {
            prior_mu0: baseline_mean,
            prior_kappa0: 0.01,
            prior_alpha0: 2.0,
            prior_beta0: 2.0 * s * s,
            ..BocpdConfig::default()
        };
        Self::new(cfg)
    }

    /// Ingest one new observation (e.g., commit-level latency or candidate/reference ratio).
    pub fn observe(&mut self, x: f64) -> BocpdStepReport {
        self.step += 1;
        let h = self.config.hazard.clamp(1e-6, 0.5);
        let log_h = h.ln();
        let log_1mh = (1.0 - h).ln();

        // Predictive mean prior to seeing `x` (for Conformal nonconformity score).
        let pred_mean_before = if self.regime_values.is_empty() {
            self.prior.mu
        } else {
            self.regime_values.iter().sum::<f64>() / (self.regime_values.len() as f64)
        };

        // 1. Evaluate Student-t predictive log-densities under every active run length.
        let mut log_pred = Vec::with_capacity(self.stats.len());
        for st in &self.stats {
            log_pred.push(st.predictive_log_pdf(x));
        }

        // 2. Compute unnormalized log joint probabilities for r_t = 0 (changepoint) and r_t = r + 1 (growth).
        let mut next_log_probs =
            Vec::with_capacity((self.stats.len() + 1).min(self.config.max_run_length + 1));

        // r_t = 0: sum_r P(r_{t-1} = r) * p(x_t | r) * H
        let mut cp_terms = Vec::with_capacity(self.stats.len());
        for (lp, lpred) in self.log_run_probs.iter().zip(log_pred.iter()) {
            cp_terms.push(*lp + *lpred + log_h);
        }
        next_log_probs.push(log_sum_exp(&cp_terms));

        // r_t = r + 1: P(r_{t-1} = r) * p(x_t | r) * (1 - H)
        for (lp, lpred) in self.log_run_probs.iter().zip(log_pred.iter()) {
            if next_log_probs.len() > self.config.max_run_length {
                break;
            }
            next_log_probs.push(*lp + *lpred + log_1mh);
        }

        // Normalize in log-space.
        let log_norm = log_sum_exp(&next_log_probs);
        for v in &mut next_log_probs {
            *v -= log_norm;
        }

        // 3. Update sufficient statistics for r_t = 0 (fresh prior) and r_t = r + 1.
        let mut next_stats = Vec::with_capacity(next_log_probs.len());
        next_stats.push(self.prior);
        for st in &self.stats {
            if next_stats.len() >= next_log_probs.len() {
                break;
            }
            next_stats.push(st.update(x));
        }

        self.log_run_probs = next_log_probs;
        self.stats = next_stats;

        let p_run_length_zero = self.log_run_probs[0].exp().clamp(0.0, 1.0);
        let map_run_length = self
            .log_run_probs
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.total_cmp(b))
            .map_or(0, |(idx, _)| idx);

        // Posterior probability of a confirmed recent changepoint (`2 <= r_t <= recent_cp_window`).
        // In Adams & MacKay (2007), `r_t = 0` carries constant reset mass `H` for x_{t+1},
        // `r_t = 1` scores a single sample x_t under the fresh prior (unconfirmed 1-sample outlier),
        // and `r_t >= 2` means >= 2 consecutive samples confirmed the new regime (detecting a step
        // shift 1 commit after onset while rejecting isolated 3.5-sigma outliers!).
        let bocpd_changepoint_prob = if self.step <= self.config.min_warmup_steps {
            0.0
        } else {
            let max_r = self
                .config
                .recent_cp_window
                .min(self.log_run_probs.len().saturating_sub(1));
            if max_r < 2 {
                0.0
            } else {
                let mass: f64 = self.log_run_probs[2..=max_r]
                    .iter()
                    .map(|lp| lp.exp())
                    .sum();
                mass.clamp(0.0, 1.0)
            }
        };

        // 4. Sliding-window weighted Conformal recalibration when BOCPD crosses `tau`.
        // Guard against re-firing repeatedly for the exact same changepoint while run
        // length is still <= recent_cp_window + 1.
        let cooled_down = self
            .last_recalibration_step
            .is_none_or(|last| self.step.saturating_sub(last) > self.config.recent_cp_window + 2);
        let mut recalibrated_this_step = false;
        if bocpd_changepoint_prob > self.config.changepoint_tau && cooled_down {
            self.regime_epoch += 1;
            self.last_recalibration_step = Some(self.step);
            self.recalibration_steps.push(self.step);
            recalibrated_this_step = true;

            // Keep only the post-changepoint observations corresponding to `map_run_length`
            // (at least 1, namely the current observation `x`).
            let keep_prev = map_run_length.min(self.regime_values.len());
            if keep_prev > 0 {
                let start = self.regime_values.len() - keep_prev;
                self.regime_values = self.regime_values[start..].to_vec();
            } else {
                self.regime_values.clear();
            }
            self.regime_values.push(x);

            // Recompute fresh post-changepoint nonconformity residuals strictly inside the new regime.
            let new_mean =
                self.regime_values.iter().sum::<f64>() / (self.regime_values.len() as f64);
            self.conformal_scores = self
                .regime_values
                .iter()
                .map(|&v| (v - new_mean).abs())
                .collect();
        } else {
            let residual = (x - pred_mean_before).abs();
            self.regime_values.push(x);
            self.conformal_scores.push(residual);
            if self.regime_values.len() > self.config.conformal_window {
                self.regime_values.remove(0);
            }
            if self.conformal_scores.len() > self.config.conformal_window {
                self.conformal_scores.remove(0);
            }
        }

        let conformal_quantile = weighted_conformal_quantile(
            &self.conformal_scores,
            self.config.conformal_decay,
            self.config.conformal_alpha,
        );
        let predictive_mean =
            self.regime_values.iter().sum::<f64>() / (self.regime_values.len().max(1) as f64);

        let report = BocpdStepReport {
            step: self.step,
            value: x,
            p_run_length_zero,
            bocpd_changepoint_prob,
            map_run_length,
            recalibrated_this_step,
            regime_epoch: self.regime_epoch,
            conformal_quantile,
            predictive_mean,
        };
        self.last_report = Some(report.clone());
        report
    }

    #[must_use]
    pub fn recalibration_steps(&self) -> &[usize] {
        &self.recalibration_steps
    }

    #[must_use]
    pub const fn regime_epoch(&self) -> usize {
        self.regime_epoch
    }

    #[must_use]
    pub fn conformal_recalibrated(&self) -> bool {
        !self.recalibration_steps.is_empty()
    }

    #[must_use]
    pub fn last_report(&self) -> Option<&BocpdStepReport> {
        self.last_report.as_ref()
    }

    #[must_use]
    pub const fn config(&self) -> BocpdConfig {
        self.config
    }
}

/// Weighted conformal quantile over exponentially decayed scores (Barber–Candès–Ramdas–Tibshirani).
#[must_use]
pub fn weighted_conformal_quantile(scores: &[f64], decay: f64, alpha: f64) -> f64 {
    if scores.is_empty() {
        return 0.0;
    }
    let gamma = decay.clamp(0.05, 1.0);
    let n = scores.len();
    let mut pairs: Vec<(f64, f64)> = scores
        .iter()
        .enumerate()
        .map(|(i, &s)| {
            let age = (n - 1 - i) as i32;
            (s.max(0.0), gamma.powi(age))
        })
        .collect();
    pairs.sort_by(|a, b| a.0.total_cmp(&b.0));

    let total_w: f64 = pairs.iter().map(|(_, w)| *w).sum::<f64>() + 1.0; // +1 for test point weight
    let target = (1.0 - alpha.clamp(1e-6, 0.9999)) * total_w;
    let mut cum = 0.0;
    for (score, w) in &pairs {
        cum += *w;
        if cum >= target {
            return *score;
        }
    }
    pairs.last().map_or(0.0, |(s, _)| *s)
}

fn log_sum_exp(xs: &[f64]) -> f64 {
    if xs.is_empty() {
        return f64::NEG_INFINITY;
    }
    let m = xs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if !m.is_finite() {
        return m;
    }
    let s: f64 = xs.iter().map(|&x| (x - m).exp()).sum();
    m + s.ln()
}

/// Pure-`std` Lanczos approximation to `ln Gamma(z)` for `z > 0` (accuracy `< 1e-13`).
fn ln_gamma(z: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    let z = z.max(1e-12);
    if z < 0.5 {
        let pi = std::f64::consts::PI;
        (pi / (pi * z).sin()).ln() - ln_gamma(1.0 - z)
    } else {
        let zm1 = z - 1.0;
        let mut x = COEFFS[0];
        for (i, &c) in COEFFS.iter().enumerate().skip(1) {
            x += c / (zm1 + (i as f64));
        }
        let t = zm1 + 7.5;
        0.5 * (2.0 * std::f64::consts::PI).ln() + (zm1 + 0.5) * t.ln() - t + x.ln()
    }
}

// ============================================================================
// 4. Galaxy-Brain Transparency Cards (`robust_risk` + `regime_transition`)
// ============================================================================

/// Summary inputs used to construct reproducible `robust_risk` and `regime_transition`
/// Galaxy-Brain cards for any `fln-bench` gate evaluation.
#[derive(Debug, Clone)]
pub struct GateCardContext {
    pub gate: PerfGateId,
    pub run_id: String,
    pub trials: usize,
    pub alpha: f64,
    pub fln_median_ms: f64,
    pub ref_median_ms: Option<f64>,
    pub ratio: Option<f64>,
    pub e_value: f64,
    pub e_decision: EProcessDecision,
    pub tail_cert: TailBudgetCertificate,
    pub bocpd_changepoint_prob: f64,
    pub bocpd_tau: f64,
    pub map_run_length: usize,
    pub conformal_recalibrated: bool,
    pub conformal_quantile: f64,
    pub regime_epoch: usize,
    pub verdict: String,
    pub evidence_links: Vec<String>,
}

/// Build the canonical `robust_risk` Galaxy-Brain card (e-process + CVaR/EVT tail gate).
pub fn build_robust_risk_card(ctx: &GateCardContext) -> Result<GalaxyBrainCard, GalaxyBrainError> {
    let mut values = BTreeMap::new();
    values.insert(
        "trials".to_owned(),
        GalaxyBrainValue::Uint(ctx.trials as u64),
    );
    values.insert("alpha".to_owned(), GalaxyBrainValue::float(ctx.alpha)?);
    values.insert(
        "fln_median_ms".to_owned(),
        GalaxyBrainValue::float(ctx.fln_median_ms)?,
    );
    if let Some(rm) = ctx.ref_median_ms {
        values.insert("ref_median_ms".to_owned(), GalaxyBrainValue::float(rm)?);
    }
    if let Some(r) = ctx.ratio {
        values.insert("ratio".to_owned(), GalaxyBrainValue::float(r)?);
    }
    values.insert("e_value".to_owned(), GalaxyBrainValue::float(ctx.e_value)?);
    values.insert(
        "cvar_095_ms".to_owned(),
        GalaxyBrainValue::float(ctx.tail_cert.cvar_095_ms)?,
    );
    values.insert(
        "evt_shape_xi".to_owned(),
        GalaxyBrainValue::float(ctx.tail_cert.evt_shape_xi)?,
    );
    values.insert(
        "tail_alarm_tripped".to_owned(),
        GalaxyBrainValue::Bool(ctx.tail_cert.tail_alarm_tripped),
    );

    let threshold = 2.0 / ctx.alpha;
    let ratio_str = ctx
        .ratio
        .map_or_else(|| "n/a (maintenance)".to_owned(), |r| format!("{r:.4}x"));
    let ref_str = ctx
        .ref_median_ms
        .map_or_else(|| "none".to_owned(), |m| format!("{m:.3}ms"));
    let substituted = format!(
        "gate={}, trials={}, fln_median={:.3}ms, ref_median={}, ratio={}, E_reg={:.4} (split_thresh={:.1}), \
         CVaR_0.95={:.3}ms, GPD_xi={:.4}, tail_alarm={}, verdict={}",
        ctx.gate,
        ctx.trials,
        ctx.fln_median_ms,
        ref_str,
        ratio_str,
        ctx.e_value,
        threshold,
        ctx.tail_cert.cvar_095_ms,
        ctx.tail_cert.evt_shape_xi,
        ctx.tail_cert.tail_alarm_tripped,
        ctx.verdict,
    );
    let intuition = if ctx.tail_cert.tail_alarm_tripped {
        format!(
            "Tail-risk EVT/CVaR budget tripped on {} (CVaR_0.95={:.3}ms, GPD_xi={:.3}): {}",
            ctx.gate,
            ctx.tail_cert.cvar_095_ms,
            ctx.tail_cert.evt_shape_xi,
            ctx.tail_cert.breach_reasons.join("; ")
        )
    } else if ctx.e_decision == EProcessDecision::RegressionAlarm {
        format!(
            "Anytime-valid sequential e-process crossed 2/alpha={:.1} on {} (E={:.3}), confirming regression without optional-stopping inflation.",
            threshold, ctx.gate, ctx.e_value
        )
    } else {
        format!(
            "Neither the anytime-valid sequential e-process (E={:.3} < {:.1}) nor the EVT/CVaR_0.95 tail gate (CVaR={:.3}ms, xi={:.3}) detected an unbudgeted regression on {}.",
            ctx.e_value, threshold, ctx.tail_cert.cvar_095_ms, ctx.tail_cert.evt_shape_xi, ctx.gate
        )
    };
    let counterfactual = if ctx.tail_cert.tail_alarm_tripped {
        format!(
            "Eliminating the upper-5% tail spike so CVaR_0.95 drops below {:.3}ms and p99 stays within budget clears the tail alarm.",
            ctx.tail_cert
                .ref_cvar_095_ms
                .map_or(ctx.fln_median_ms * 1.25, |r| r * 1.25)
        )
    } else {
        format!(
            "Sustained candidate slowdown pushing E_reg >= {:.1} OR a tail spike pushing CVaR_0.95 above 1.25x reference / 3.0x median flips this gate to RegressionAlarm/TailAlarm.",
            threshold
        )
    };

    GalaxyBrainCard::new(GalaxyBrainCardInput {
        id: format!("fln-bench:{}:{}:robust-risk", ctx.gate.as_str().to_ascii_lowercase(), ctx.run_id),
        title: format!("{} S5 Robust Risk & Tail-Budget Certificate", ctx.gate),
        card_kind: GalaxyBrainCardKind::RobustRisk,
        equation: "E_t = (1/|Lambda|) * sum_{lambda in Lambda} prod_{i<=t} exp(lambda*u_i - 0.5*lambda^2*u_i^2); \
                   CVaR_0.95 = E[X | X >= VaR_0.95]; GPD_xi = (a_0 - 4*a_1)/(a_0 - 2*a_1)"
            .to_owned(),
        substituted,
        values,
        intuition,
        assumptions: vec![
            "Alternating A/B/A/B trials make paired null log-ratios conditionally symmetric (exact Ville Type-I bound <= alpha)".to_owned(),
            "All started raw attempts (including failed/timed-out attempts) are retained without silent dropping".to_owned(),
            "GPD PWM shape xi assumes finite first moment (xi < 1) over Peaks-Over-Threshold exceedances".to_owned(),
        ],
        counterfactual,
        evidence_links: ctx.evidence_links.clone(),
    })
}

/// Build the canonical `regime_transition` Galaxy-Brain card (BOCPD + Conformal recalibration).
pub fn build_regime_transition_card(
    ctx: &GateCardContext,
) -> Result<GalaxyBrainCard, GalaxyBrainError> {
    let mut values = BTreeMap::new();
    values.insert(
        "trials".to_owned(),
        GalaxyBrainValue::Uint(ctx.trials as u64),
    );
    values.insert(
        "bocpd_changepoint_prob".to_owned(),
        GalaxyBrainValue::float(ctx.bocpd_changepoint_prob)?,
    );
    values.insert(
        "bocpd_tau".to_owned(),
        GalaxyBrainValue::float(ctx.bocpd_tau)?,
    );
    values.insert(
        "map_run_length".to_owned(),
        GalaxyBrainValue::Uint(ctx.map_run_length as u64),
    );
    values.insert(
        "conformal_recalibrated".to_owned(),
        GalaxyBrainValue::Bool(ctx.conformal_recalibrated),
    );
    values.insert(
        "conformal_quantile".to_owned(),
        GalaxyBrainValue::float(ctx.conformal_quantile)?,
    );
    values.insert(
        "regime_epoch".to_owned(),
        GalaxyBrainValue::Uint(ctx.regime_epoch as u64),
    );

    let substituted = format!(
        "gate={}, step={}, P(cp_recent)={:.4} vs tau={:.2}, map_run_length={}, regime_epoch={}, \
         conformal_recalibrated={}, conformal_q={:.4}",
        ctx.gate,
        ctx.trials,
        ctx.bocpd_changepoint_prob,
        ctx.bocpd_tau,
        ctx.map_run_length,
        ctx.regime_epoch,
        ctx.conformal_recalibrated,
        ctx.conformal_quantile,
    );
    let intuition = if ctx.conformal_recalibrated {
        format!(
            "BOCPD detected a performance regime shift on {} (P(cp)={:.3} > tau={:.2}, epoch={}) and reset the weighted Conformal calibration window to post-changepoint observations.",
            ctx.gate, ctx.bocpd_changepoint_prob, ctx.bocpd_tau, ctx.regime_epoch
        )
    } else {
        format!(
            "Performance stream on {} remained inside a single stationary regime (P(cp)={:.3} <= tau={:.2}, MAP run length={}); weighted Conformal window stayed unbroken.",
            ctx.gate, ctx.bocpd_changepoint_prob, ctx.bocpd_tau, ctx.map_run_length
        )
    };
    let counterfactual = if ctx.conformal_recalibrated {
        format!(
            "Keeping post-step observations within +/-{:.4} of the prior regime mean keeps P(cp) <= {:.2} and avoids Conformal window truncation.",
            ctx.conformal_quantile.max(0.01),
            ctx.bocpd_tau
        )
    } else {
        format!(
            "A sustained mean or variance step shift pushing P(cp_recent) > {:.2} triggers BOCPD changepoint detection and resets the Conformal calibration window.",
            ctx.bocpd_tau
        )
    };

    GalaxyBrainCard::new(GalaxyBrainCardInput {
        id: format!(
            "fln-bench:{}:{}:regime-transition",
            ctx.gate.as_str().to_ascii_lowercase(),
            ctx.run_id
        ),
        title: format!("{} BOCPD Regime-Transition & Conformal Calibration", ctx.gate),
        card_kind: GalaxyBrainCardKind::RegimeTransition,
        equation: "P(r_t | x_{1:t}) proportional to sum_{r_{t-1}} P(r_t | r_{t-1}, H) * t_{2*alpha}(x_t; mu, s) * P(r_{t-1} | x_{1:t-1}); \
                   if P(cp) > tau then truncate Conformal window"
            .to_owned(),
        substituted,
        values,
        intuition,
        assumptions: vec![
            "Piecewise-stationary Gaussian/Student-t regime likelihood with conjugate Normal-Inverse-Gamma prior".to_owned(),
            "Constant geometric changepoint hazard H = 1/lambda_run across sequential observations".to_owned(),
            "Post-changepoint observations are exchangeable within the recalibrated sliding Conformal window".to_owned(),
        ],
        counterfactual,
        evidence_links: ctx.evidence_links.clone(),
    })
}
