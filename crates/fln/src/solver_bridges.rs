//! Rank-19 concrete bridges implementing `fln-elab`'s Rank-9 untrusted solver
//! ports (`BvDecideProvider`, `NormNumProvider`, `RewriteIndexProvider`,
//! `GrindHookProvider`) via `fln-verdict` (Rank 13) and `fln-anvil` (Rank 14)
//! (beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! Every bridge obeys FL-INV-06: independent certificate verification runs BEFORE
//! returning any positive result, and zero admission authority leaves this module.

#![forbid(unsafe_code)]

use fln_anvil::egraph::{ColorId, SlottedColoredEGraph};
use fln_anvil::norm_num::{
    NormNumEvalOutcome, NormNumLimits, NormNumValue, check_certificate as check_norm_num_cert,
    encode_certificate as encode_norm_num_cert, evaluate as evaluate_norm_num,
};
use fln_anvil::roaring_leapfrog::LeapfrogDTreeIndex;
use fln_core::expr::{Expr, FVarId};
use fln_core::mode::{Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_elab::solver_ports::{BvDecidePortOutcome, NormNumPortOutcome};
use fln_env::environment::Environment;
use fln_verdict::{BvDecideExprOutcome, BvDecideLimits, bv_decide_expr};

/// Bridge `by bv_decide` directly onto `fln-verdict` (41/41 BitblastConstruct ops,
/// owned CDCL solver, independent streaming LRAT/RUP/Resolution proof checker,
/// zero external CaDiCaL binary!).
pub fn verdict_bv_decide_bridge(
    env: &Environment,
    lctx: &[(FVarId, Name, Expr)],
    target: &Expr,
    mode: Mode,
) -> BvDecidePortOutcome {
    match bv_decide_expr(
        env,
        lctx,
        Name::from_components(["_bv_decide", "goal"]),
        Vec::new(),
        target,
        mode,
        ReproducibilityProfile::Standard,
        BvDecideLimits::default(),
    ) {
        BvDecideExprOutcome::Proved {
            receipt,
            telemetry,
            direct_proof,
            ..
        } => BvDecidePortOutcome::Proved {
            direct_proof,
            sat_clauses: telemetry.bitblast.clauses,
            lrat_steps: receipt.proof_steps,
            checker_work_units: receipt.work_units,
        },
        BvDecideExprOutcome::Counterexample { formatted, .. } => {
            BvDecidePortOutcome::Counterexample { message: formatted }
        }
        BvDecideExprOutcome::Refused(msg) => BvDecidePortOutcome::Unsupported(msg),
        BvDecideExprOutcome::Inconclusive(msg) => BvDecidePortOutcome::Inconclusive(msg),
    }
}

/// Bridge `by norm_num` directly onto `fln-anvil::norm_num` with mandatory
/// independent `FLNNORMN` certificate replay before returning `PropTrue` / `Normalized`.
pub fn anvil_norm_num_bridge(expr: &Expr) -> NormNumPortOutcome {
    let limits = NormNumLimits::default();
    match evaluate_norm_num(expr, limits) {
        NormNumEvalOutcome::Normalized(report) => {
            // FL-INV-06: independently verify the FLNNORMN certificate BEFORE returning!
            if check_norm_num_cert(&report.input, &report.certificate, limits).is_err() {
                return NormNumPortOutcome::Unsupported(
                    "FLNNORMN certificate failed independent replay".to_owned(),
                );
            }
            let cert_bytes = encode_norm_num_cert(&report.certificate, limits).unwrap_or_default();
            match report.value {
                NormNumValue::Prop(true) | NormNumValue::Bool(true) => {
                    NormNumPortOutcome::PropTrue {
                        certificate_bytes: cert_bytes,
                    }
                }
                NormNumValue::Prop(false) | NormNumValue::Bool(false) => {
                    NormNumPortOutcome::PropFalse {
                        message: "norm_num evaluated proposition to false".to_owned(),
                    }
                }
                NormNumValue::Nat(_) | NormNumValue::Int(_) | NormNumValue::Rat(_) => {
                    NormNumPortOutcome::Normalized {
                        value: report.result_expr,
                        certificate_bytes: cert_bytes,
                    }
                }
            }
        }
        NormNumEvalOutcome::Unsupported(reason) => {
            NormNumPortOutcome::Unsupported(format!("{reason:?}"))
        }
        NormNumEvalOutcome::Inconclusive(reason) => {
            NormNumPortOutcome::Inconclusive(format!("{reason:?}"))
        }
    }
}

/// Bridge `simp` / `synthInstance` candidate retrieval onto `fln-anvil`'s
/// Roaring-Bitmap + Leapfrog-Triejoin `CompiledDTree` index in CGSE order.
pub fn anvil_rewrite_index_bridge(rules: &[(Expr, Name, u32)], query: &Expr) -> Vec<Name> {
    let index = LeapfrogDTreeIndex::build(rules.to_vec());
    index.candidates_cgse(query)
}

/// Bridge Subsumption-Tabled SLG generator lookup onto `fln-anvil`'s
/// Roaring-Bitmap + Leapfrog-Triejoin `CompiledDTree` index (Breakthrough T3;
/// beads `fln-rc1218-bridge-program-gtxv.55` & `.56`), preserving Rank-9 -> Rank-14
/// dependency inversion (`fln-elab` never imports `fln-anvil`).
pub fn anvil_subsumption_index_bridge(generators: &[(Expr, usize)], query: &Expr) -> Vec<usize> {
    let rules: Vec<(Expr, Name, u32)> = generators
        .iter()
        .map(|(goal, qid)| {
            (
                goal.clone(),
                Name::num(Name::anonymous(), *qid as u64),
                1000u32.saturating_sub((*qid as u32).min(1000)),
            )
        })
        .collect();
    let index = LeapfrogDTreeIndex::build(rules);
    index
        .candidates_cgse(query)
        .into_iter()
        .filter_map(|n| match n.leaf_view() {
            fln_core::name::LeafView::Num(value) => usize::try_from(value).ok(),
            _ => None,
        })
        .collect()
}

/// Bridge `grind` equality queries onto `fln-anvil`'s **Slotted + Colored E-Graph**
/// inside an isolated assumption color with FL-INV-06 proof-chain verification.
pub fn anvil_grind_hook_bridge(
    hypotheses: &[(Expr, Expr, Name)],
    goal_lhs: &Expr,
    goal_rhs: &Expr,
) -> Option<Vec<Name>> {
    let mut eg = SlottedColoredEGraph::new();
    let branch_color = eg.fork_color(ColorId::BASE)?;
    let lhs_cls = eg.add_expr(goal_lhs).class;
    let rhs_cls = eg.add_expr(goal_rhs).class;
    for (hl, hr, hname) in hypotheses {
        let cl = eg.add_expr(hl).class;
        let cr = eg.add_expr(hr).class;
        eg.union_in_color(branch_color, cl, cr, hname.clone());
    }
    let proof = eg.extract_colored_proof(branch_color, lhs_cls, rhs_cls)?;
    eg.verify_colored_proof(&proof).ok()?;
    Some(proof.steps.into_iter().map(|s| s.rule).collect())
}
