//! Rank-9 untrusted solver trait/function-pointer ports for `fln-verdict`
//! (Rank 13) and `fln-anvil` (Rank 14), wired in `fln` (Rank 19) with ZERO
//! upward workspace dependencies (plan §12, beads
//! `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! # FL-INV-06 Authority Law
//! Every provider in this module is an **untrusted accelerator**: its output
//! never grants admission authority. Every closed proof goal still produces an
//! ordinary Lean `Expr` proof term checked by Crucible K1 and `fln-checker`.

#![forbid(unsafe_code)]

use fln_core::expr::{Expr, FVarId};
use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_env::environment::Environment;

/// Result returned by [`BvDecideProvider`] (implemented by `fln-verdict`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BvDecidePortOutcome {
    /// Verdict CDCL proved UNSAT and the independent streaming LRAT/RUP/Resolution
    /// checker verified the proof stream.
    Proved {
        /// Optional direct zero-axiom kernel proof term (e.g. `Bool.casesOn` tree).
        direct_proof: Option<Expr>,
        /// Number of CNF clauses bitblasted.
        sat_clauses: u64,
        /// Number of verified LRAT/RUP/Resolution proof steps.
        lrat_steps: u64,
        /// Independent proof-checker work units.
        checker_work_units: u64,
    },
    /// Goal is falsifiable; Verdict found and verified a concrete SAT counterexample.
    Counterexample { message: String },
    /// Goal falls outside the supported `bv_decide` fragment, or certificate check refused.
    Unsupported(String),
    /// Budget exhausted or cancelled (FL-INV-07).
    Inconclusive(String),
}

/// Decides a goal from its environment, local context, target and mode.
pub type BvDecideFn = fn(&Environment, &[(FVarId, Name, Expr)], &Expr, Mode) -> BvDecidePortOutcome;

/// Stateless Rank-9 provider port for `by bv_decide` (wired to `fln-verdict` in `fln`).
#[derive(Clone, Copy)]
pub struct BvDecideProvider(pub BvDecideFn);

impl std::fmt::Debug for BvDecideProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("BvDecideProvider")
    }
}

impl PartialEq for BvDecideProvider {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::fn_addr_eq(self.0, other.0)
    }
}

impl Eq for BvDecideProvider {}

/// Result returned by [`NormNumProvider`] (implemented by `fln-anvil::norm_num`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumPortOutcome {
    /// Numeric proposition evaluated to `true` and its `FLNNORMN` certificate
    /// passed independent verification.
    PropTrue {
        /// Encoded `FLNNORMN` certificate bytes (for observability/audit).
        certificate_bytes: Vec<u8>,
    },
    /// Numeric proposition evaluated to `false` (unprovable).
    PropFalse { message: String },
    /// Numeric term normalized to a canonical value with verified `FLNNORMN` cert.
    Normalized {
        value: Expr,
        certificate_bytes: Vec<u8>,
    },
    /// Expression is outside the supported `norm_num` domain.
    Unsupported(String),
    /// Budget exhausted (FL-INV-07).
    Inconclusive(String),
}

/// Stateless Rank-9 provider port for `by norm_num` (wired to `fln-anvil::norm_num` in `fln`).
#[derive(Clone, Copy)]
pub struct NormNumProvider(pub fn(&Expr) -> NormNumPortOutcome);

impl std::fmt::Debug for NormNumProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("NormNumProvider")
    }
}

impl PartialEq for NormNumProvider {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::fn_addr_eq(self.0, other.0)
    }
}

impl Eq for NormNumProvider {}

/// Returns the names of the `(pattern, name, priority)` rules that may match a target.
pub type RewriteIndexFn = fn(&[(Expr, Name, u32)], &Expr) -> Vec<Name>;

/// Stateless Rank-9 provider port for `CompiledDTree` Roaring + Leapfrog
/// candidate retrieval in CGSE priority order (wired to `fln-anvil::roaring_leapfrog` in `fln`).
#[derive(Clone, Copy)]
pub struct RewriteIndexProvider(pub RewriteIndexFn);

impl std::fmt::Debug for RewriteIndexProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("RewriteIndexProvider")
    }
}

impl PartialEq for RewriteIndexProvider {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::fn_addr_eq(self.0, other.0)
    }
}

impl Eq for RewriteIndexProvider {}

/// Returns the rule chain proving two sides equal under the hypothesis equalities.
pub type GrindHookFn = fn(&[(Expr, Expr, Name)], &Expr, &Expr) -> Option<Vec<Name>>;

/// Stateless Rank-9 provider port for Slotted+Colored E-Graph congruence closure
/// inside `grind` (wired to `fln-anvil::egraph::SlottedColoredEGraph` in `fln`).
///
/// Given hypothesis equalities `(lhs, rhs, hyp_name)` and target `(goal_lhs, goal_rhs)`,
/// returns `Some(chain_of_rule_names)` if equal inside a dedicated isolated color!
#[derive(Clone, Copy)]
pub struct GrindHookProvider(pub GrindHookFn);

impl std::fmt::Debug for GrindHookProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("GrindHookProvider")
    }
}

impl PartialEq for GrindHookProvider {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::fn_addr_eq(self.0, other.0)
    }
}

impl Eq for GrindHookProvider {}

/// Returns the query ids of the `(goal, query_id)` generators that may subsume a goal.
pub type SubsumptionIndexFn = fn(&[(Expr, usize)], &Expr) -> Vec<usize>;

/// Stateless Rank-9 provider port for Subsumption-Tabled SLG generator lookup
/// (Breakthrough T3; beads `fln-rc1218-bridge-program-gtxv.55` & `.56`),
/// backed by `fln-anvil::roaring_leapfrog::LeapfrogDTreeIndex` injected from
/// `fln` (Rank 19) with zero upward `fln-elab(9) -> fln-anvil(14)` edge.
///
/// Given indexed generator patterns `(goal_expr, query_id)` and a new subgoal
/// `query_expr`, returns candidate `query_id`s in deterministic order.
#[derive(Clone, Copy)]
pub struct SubsumptionIndexProvider(pub SubsumptionIndexFn);

impl std::fmt::Debug for SubsumptionIndexProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SubsumptionIndexProvider")
    }
}

impl PartialEq for SubsumptionIndexProvider {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::fn_addr_eq(self.0, other.0)
    }
}

impl Eq for SubsumptionIndexProvider {}
