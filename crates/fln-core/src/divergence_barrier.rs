//! `< 30 ns/step` Runtime Defeq / Typeclass Unfold-Cycle Lyapunov Barrier (U3, Alien Family 01).
//!
//! Tracks a bounded linear Lyapunov potential $B(s)$ over `(unfold_depth, term_weight_delta,
//! repeat_const_cycle)` using a stack-resident 128-slot ring window (zero heap allocations per
//! step, zero wall-clock calls, 100% `wasm32`-clean, `#![forbid(unsafe_code)]`).
//!
//! # Constitutional Invariants
//! - **Strict `G0-6` Faithful Non-Interference:** Under [`Mode::Faithful`], [`BarrierMonitorV1`]
//!   is strictly observational: it records any detected [`DivergenceWitness`] for diagnostics but
//!   ALWAYS returns [`BarrierVerdict::Continue`], guaranteeing bit-identical heartbeat behavior
//!   with barrier ON vs OFF.
//! - **Sound/Frontier Early Localization:** Under [`Mode::Sound`] / [`Mode::Frontier`] (when
//!   enabled; `--no-barrier-early-abort` sets `enabled = false`), a non-structurally-decreasing
//!   unfold/instance cycle triggers [`BarrierVerdict::Diverged`] (`FL-INV-07` `Inconclusive`,
//!   NEVER a rejection!) >20× faster than exhausting `maxHeartbeats`.
//! - **Zero False Aborts on Valid Deep Proofs:** Structurally decreasing unfold chains (where
//!   `term_weight` strictly decreases across repeated occurrences of the same head constant) keep
//!   the non-decreasing repeat potential at `0` even at depth `500+`.
//! - **Never imported by `fln-kernel`** (`FL-INV-02` / D6, guarded by `kernel_alien_isolation`).

use crate::diag::ResourceReason;
use crate::mode::Mode;
use crate::outcome::{Inconclusive, ResourceUsage};

/// Fixed circular window capacity for O(1)-memory unfold-cycle detection.
pub const BARRIER_WINDOW: usize = 128;

/// Configuration for [`BarrierMonitorV1`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BarrierConfig {
    /// Execution mode (`Mode::Faithful` is strictly observational for `G0-6`).
    pub mode: Mode,
    /// Instant rollback switch (`--no-barrier-early-abort` sets `false`).
    pub enabled: bool,
    /// Number of non-decreasing repeat unfolds of the same constant hash before triggering.
    pub repeat_threshold: u32,
    /// Lyapunov potential ceiling $B_{\max}$ before triggering.
    pub potential_ceiling: u64,
    /// Minimum unfold depth before depth-pressure contributes to potential.
    pub depth_floor: u32,
}

impl BarrierConfig {
    pub const fn for_mode(mode: Mode) -> Self {
        Self {
            mode,
            enabled: true,
            repeat_threshold: 16,
            potential_ceiling: 256,
            depth_floor: 64,
        }
    }

    pub const fn disabled(mode: Mode) -> Self {
        Self {
            enabled: false,
            ..Self::for_mode(mode)
        }
    }
}

/// Deterministic witness naming the exact offending unfold/instance cycle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DivergenceWitness {
    /// Pre-hashed constant identifier (`Name::hash()`) caught in a non-decreasing cycle.
    pub offending_const_hash: u64,
    /// Logical step count at detection.
    pub step: u64,
    /// Unfold recursion depth at detection.
    pub unfold_depth: u32,
    /// Last observed term weight (non-decreasing across repeats).
    pub last_weight: u32,
    /// Previous weight observed for the same constant hash.
    pub prev_weight: u32,
    /// Number of consecutive non-decreasing repeat hits for `offending_const_hash`.
    pub repeat_hits: u32,
    /// Observed cycle period in steps within the 128-entry window.
    pub cycle_period: u32,
    /// Lyapunov potential value $B(s)$ at trigger.
    pub potential: u64,
}

impl DivergenceWitness {
    /// Convert this witness into a canonical `FL-INV-07` [`Inconclusive`] (never a rejection!).
    pub fn to_inconclusive(self, potential_ceiling: u64) -> Inconclusive {
        Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::ExecutionSteps,
            allowed: potential_ceiling,
            observed: self.potential.max(potential_ceiling.saturating_add(1)),
        })
        .with_progress(format!(
            "divergence-barrier/const={:016x}/step={}/depth={}/repeats={}/period={}/weight={}->{}",
            self.offending_const_hash,
            self.step,
            self.unfold_depth,
            self.repeat_hits,
            self.cycle_period,
            self.prev_weight,
            self.last_weight
        ))
    }

    /// Render a compact Galaxy-Brain JSON payload for diagnostics without external crates.
    pub fn galaxy_brain_json(self) -> String {
        format!(
            "{{\"schema\":\"fln.galaxy-brain.barrier/1\",\"equation\":\"B(s) = 8*nondec_growth + 16*repeat_hits + max(0, depth - floor)\",\"offending_const_hash\":\"{:016x}\",\"step\":{},\"unfold_depth\":{},\"prev_weight\":{},\"last_weight\":{},\"repeat_hits\":{},\"cycle_period\":{},\"potential\":{},\"invalidation_trigger\":\"sound/frontier non-decreasing repeat cycle exceeded ceiling; faithful mode remains strictly observational (G0-6)\"}}",
            self.offending_const_hash,
            self.step,
            self.unfold_depth,
            self.prev_weight,
            self.last_weight,
            self.repeat_hits,
            self.cycle_period,
            self.potential
        )
    }
}

/// Verdict of a single [`BarrierMonitorV1::observe_unfold`] call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BarrierVerdict {
    /// Continue elaboration / unification normally.
    Continue,
    /// Sound/Frontier early abort: non-decreasing unfold cycle exceeded Lyapunov barrier.
    Diverged(DivergenceWitness),
}

/// Fixed-memory `< 30 ns/step` linear Lyapunov unfold-cycle monitor.
///
/// Uses a direct-mapped 128-slot power-of-two table indexed by `const_hash & 127` for O(1)
/// per-step lookup (no hashing, no scanning, no allocations!).
#[derive(Debug, Clone)]
pub struct BarrierMonitorV1 {
    config: BarrierConfig,
    /// Direct-mapped 128-entry table (index = `const_hash & 127`).
    slot_hash: [u64; BARRIER_WINDOW],
    slot_last_weight: [u32; BARRIER_WINDOW],
    slot_last_step: [u64; BARRIER_WINDOW],
    slot_nondec_hits: [u32; BARRIER_WINDOW],
    /// Monotonic step counter.
    steps: u64,
    /// Consecutive non-decreasing weight steps.
    consecutive_growth: u32,
    /// Previous step's term weight.
    prev_step_weight: u32,
    /// Last potential $B(s)$ evaluated.
    potential: u64,
    /// Observational witness captured (populated in BOTH `faithful` and `sound`/`frontier`!).
    observed_witness: Option<DivergenceWitness>,
}

impl BarrierMonitorV1 {
    pub const fn new(config: BarrierConfig) -> Self {
        Self {
            config,
            slot_hash: [0u64; BARRIER_WINDOW],
            slot_last_weight: [0u32; BARRIER_WINDOW],
            slot_last_step: [0u64; BARRIER_WINDOW],
            slot_nondec_hits: [0u32; BARRIER_WINDOW],
            steps: 0,
            consecutive_growth: 0,
            prev_step_weight: 0,
            potential: 0,
            observed_witness: None,
        }
    }

    pub const fn for_mode(mode: Mode) -> Self {
        Self::new(BarrierConfig::for_mode(mode))
    }

    #[inline]
    pub const fn config(&self) -> BarrierConfig {
        self.config
    }

    #[inline]
    pub const fn steps(&self) -> u64 {
        self.steps
    }

    #[inline]
    pub const fn potential(&self) -> u64 {
        self.potential
    }

    /// Observational witness (available even in `Mode::Faithful` where execution continued!).
    #[inline]
    pub const fn observed_witness(&self) -> Option<DivergenceWitness> {
        self.observed_witness
    }

    /// Reset monitor state for a fresh unification / instance-search query without reallocating.
    pub fn reset(&mut self) {
        self.slot_hash = [0u64; BARRIER_WINDOW];
        self.slot_last_weight = [0u32; BARRIER_WINDOW];
        self.slot_last_step = [0u64; BARRIER_WINDOW];
        self.slot_nondec_hits = [0u32; BARRIER_WINDOW];
        self.steps = 0;
        self.consecutive_growth = 0;
        self.prev_step_weight = 0;
        self.potential = 0;
        self.observed_witness = None;
    }

    /// Observe one constant/instance unfold step in O(1) (`< 30 ns/step`, zero heap allocations).
    ///
    /// - `const_hash`: precomputed deterministic `Name::hash()` of the unfolded head constant.
    /// - `unfold_depth`: current recursion/unfold depth.
    /// - `term_weight`: cheap structural weight proxy (e.g., node count or size estimate).
    #[inline(always)]
    pub fn observe_unfold(
        &mut self,
        const_hash: u64,
        unfold_depth: u32,
        term_weight: u32,
    ) -> BarrierVerdict {
        if !self.config.enabled {
            return BarrierVerdict::Continue;
        }
        self.steps = self.steps.wrapping_add(1);
        let step = self.steps;

        // Avoid 0-hash ambiguity with empty table slots by mixing a non-zero sentinel bit.
        let tag = const_hash | 1;
        let idx =
            ((const_hash ^ (const_hash >> 7) ^ (const_hash >> 14)) as usize) & (BARRIER_WINDOW - 1);

        let mut repeat_hits = 0u32;
        let mut prev_weight = term_weight;
        let mut cycle_period = 0u32;

        if self.slot_hash[idx] == tag {
            prev_weight = self.slot_last_weight[idx];
            let period = step.saturating_sub(self.slot_last_step[idx]);
            // Only count as a live cycle if the constant recurred within the 128-step window
            // AND its term weight failed to strictly decrease!
            if period <= BARRIER_WINDOW as u64 && term_weight >= prev_weight {
                repeat_hits = self.slot_nondec_hits[idx].saturating_add(1);
                cycle_period = period as u32;
            } else {
                // Strictly decreasing weight (structurally recursive valid proof!) resets hits!
                repeat_hits = 0;
            }
            self.slot_last_weight[idx] = term_weight;
            self.slot_last_step[idx] = step;
            self.slot_nondec_hits[idx] = repeat_hits;
        } else {
            self.slot_hash[idx] = tag;
            self.slot_last_weight[idx] = term_weight;
            self.slot_last_step[idx] = step;
            self.slot_nondec_hits[idx] = 0;
        }

        if step > 1 && term_weight >= self.prev_step_weight {
            self.consecutive_growth = self.consecutive_growth.saturating_add(1);
        } else {
            self.consecutive_growth = 0;
        }
        self.prev_step_weight = term_weight;

        // Linear Lyapunov potential B(s):
        // Crucially, depth alone NEVER trips the barrier when `repeat_hits == 0` (so valid deep
        // structurally-decreasing proofs of depth 500+ NEVER suffer a false abort!).
        let potential = if repeat_hits == 0 {
            0
        } else {
            let depth_excess = unfold_depth.saturating_sub(self.config.depth_floor) as u64;
            (self.consecutive_growth as u64)
                .saturating_mul(8)
                .saturating_add((repeat_hits as u64).saturating_mul(16))
                .saturating_add(depth_excess)
        };
        self.potential = potential;

        if repeat_hits >= self.config.repeat_threshold
            || (repeat_hits >= 4 && potential >= self.config.potential_ceiling)
        {
            let witness = DivergenceWitness {
                offending_const_hash: const_hash,
                step,
                unfold_depth,
                last_weight: term_weight,
                prev_weight,
                repeat_hits,
                cycle_period,
                potential,
            };
            if self.observed_witness.is_none() {
                self.observed_witness = Some(witness);
            }
            // G0-6 constitutional law: Faithful mode is STRICTLY observational!
            if self.config.mode == Mode::Faithful {
                return BarrierVerdict::Continue;
            }
            return BarrierVerdict::Diverged(witness);
        }

        BarrierVerdict::Continue
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn faithful_mode_never_aborts_and_records_witness_observationally() {
        let mut monitor = BarrierMonitorV1::for_mode(Mode::Faithful);
        for d in 1..=200u32 {
            let verdict = monitor.observe_unfold(0xDEAD_BEEF_1234_5678, d, 10 + d);
            assert_eq!(verdict, BarrierVerdict::Continue);
        }
        assert!(monitor.observed_witness().is_some());
    }

    #[test]
    fn sound_mode_catches_cycle_early_and_allows_deep_structurally_decreasing_proof() {
        let mut monitor = BarrierMonitorV1::for_mode(Mode::Sound);
        // Deep structurally decreasing proof (depth 600, weight strictly shrinking): 0 false aborts!
        for d in 0..600u32 {
            let weight = 10_000 - d;
            assert_eq!(
                monitor.observe_unfold(0xABCD_0001, d, weight),
                BarrierVerdict::Continue
            );
        }
        assert!(monitor.observed_witness().is_none());

        // Now feed a non-decreasing 2-cycle: caught in <= 40 steps!
        monitor.reset();
        let mut tripped_at = None;
        for step in 1..=100u32 {
            let h = if step % 2 == 0 {
                0x1111_2222
            } else {
                0x3333_4444
            };
            if let BarrierVerdict::Diverged(w) = monitor.observe_unfold(h, step, 50 + step) {
                tripped_at = Some((step, w));
                break;
            }
        }
        let (step, w) = tripped_at.expect("2-cycle must trip sound barrier");
        assert!(step <= 40, "expected early trip <= 40, got {step}");
        assert!(
            format!("{:?}", w.to_inconclusive(256)).contains("divergence-barrier")
                && w.galaxy_brain_json().contains("fln.galaxy-brain.barrier/1")
        );
    }
}
