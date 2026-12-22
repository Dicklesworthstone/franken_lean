//! Compiled zero-mock verification binary for Bet B1 + B4 Provenance Semirings,
//! LVars Speculative Parallelism, Perturbation Demotion, and `LedgerGraph`
//! Declaration-Granular Early-Cutoff Invalidation (beads `gtxv.25` & `gtxv.26`).

#![forbid(unsafe_code)]

use std::process::ExitCode;
use std::time::Instant;

use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_hash::domain::{Digest, Domain, hash};
use fln_ledger::{
    BodyClass, CacheOutcome, ChangeClass, DeclEffectSummary, EffectAtom, Epoch, LedgerLimits,
    PerturbationVerdict, ProvenancePoly, build_ledger_graph_from_summaries,
    execute_waves_deterministic, plan_speculative_waves, validate_by_perturbation,
};

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn d(s: &str) -> Digest {
    hash(Domain::DeclContent, s.as_bytes())
}

fn main() -> ExitCode {
    let t0 = Instant::now();

    // 1. Build a 4-module, 12-declaration Provenance Semiring batch:
    //    - Base.thmA (Theorem), Base.defB (Definition), Base.indC (Inductive) — all independent -> Wave 0!
    //    - Mid.usesThmA (reads Type(Base.thmA)), Mid.usesDefB (reads Value(Base.defB)) -> Wave 1!
    //    - Top.usesMidA (reads Type(Mid.usesThmA)), Top.usesMidB (reads Type(Mid.usesDefB)) -> Wave 2!
    let decls = vec![
        DeclEffectSummary {
            name: n("Base.thmA"),
            module: Some(n("Base")),
            body_class: BodyClass::Theorem,
            statement_hash: d("Base.thmA:ty:v1"),
            value_hash: Some(d("Base.thmA:proof:v1")),
            reads: ProvenancePoly::zero(),
            writes: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Base.thmA")), 1)
                .with_atom(EffectAtom::Value(n("Base.thmA")), 1),
        },
        DeclEffectSummary {
            name: n("Base.defB"),
            module: Some(n("Base")),
            body_class: BodyClass::Definition,
            statement_hash: d("Base.defB:ty:v1"),
            value_hash: Some(d("Base.defB:body:v1")),
            reads: ProvenancePoly::zero(),
            writes: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Base.defB")), 1)
                .with_atom(EffectAtom::Value(n("Base.defB")), 1),
        },
        DeclEffectSummary {
            name: n("Base.indC"),
            module: Some(n("Base")),
            body_class: BodyClass::Inductive,
            statement_hash: d("Base.indC:ty:v1"),
            value_hash: None,
            reads: ProvenancePoly::zero(),
            writes: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Base.indC")), 1),
        },
        DeclEffectSummary {
            name: n("Mid.usesThmA"),
            module: Some(n("Mid")),
            body_class: BodyClass::Theorem,
            statement_hash: d("Mid.usesThmA:ty:v1"),
            value_hash: Some(d("Mid.usesThmA:proof:v1")),
            reads: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Base.thmA")), 1),
            writes: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Mid.usesThmA")), 1)
                .with_atom(EffectAtom::Value(n("Mid.usesThmA")), 1),
        },
        DeclEffectSummary {
            name: n("Mid.usesDefB"),
            module: Some(n("Mid")),
            body_class: BodyClass::Definition,
            statement_hash: d("Mid.usesDefB:ty:v1"),
            value_hash: Some(d("Mid.usesDefB:body:v1")),
            reads: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Base.defB")), 1)
                .with_atom(EffectAtom::Value(n("Base.defB")), 1),
            writes: ProvenancePoly::zero()
                .with_atom(EffectAtom::Type(n("Mid.usesDefB")), 1)
                .with_atom(EffectAtom::Value(n("Mid.usesDefB")), 1),
        },
        DeclEffectSummary {
            name: n("Top.usesMidA"),
            module: Some(n("Top")),
            body_class: BodyClass::Theorem,
            statement_hash: d("Top.usesMidA:ty:v1"),
            value_hash: Some(d("Top.usesMidA:proof:v1")),
            reads: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Mid.usesThmA")), 1),
            writes: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Top.usesMidA")), 1),
        },
        DeclEffectSummary {
            name: n("Top.usesMidB"),
            module: Some(n("Top")),
            body_class: BodyClass::Theorem,
            statement_hash: d("Top.usesMidB:ty:v1"),
            value_hash: Some(d("Top.usesMidB:proof:v1")),
            reads: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Mid.usesDefB")), 1),
            writes: ProvenancePoly::zero().with_atom(EffectAtom::Type(n("Top.usesMidB")), 1),
        },
    ];

    // 2. LVars Speculative Wave Planning + {1, 8, 32}-thread FL-INV-01 determinism!
    let waves = plan_speculative_waves(&decls);
    if waves.len() != 3
        || waves[0].declarations.len() != 3
        || waves[1].declarations.len() != 2
        || waves[2].declarations.len() != 2
    {
        eprintln!("unexpected LVars waves: {waves:?}");
        return ExitCode::from(1);
    }
    let eval_fn = |nm: &Name| d(&format!("elab_result:{}", nm.to_display_string()));
    let r1 = execute_waves_deterministic(&waves, 1, eval_fn);
    let r8 = execute_waves_deterministic(&waves, 8, eval_fn);
    let r32 = execute_waves_deterministic(&waves, 32, eval_fn);
    let parallel_det = r1 == r8 && r8 == r32 && r1.len() == decls.len();

    // 3. Weld the EXACT SAME Provenance Semiring summaries into Bet B1 LedgerGraph!
    let graph = match build_ledger_graph_from_summaries(&decls, Epoch(1), Mode::Sound) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("build_ledger_graph_from_summaries failed: {e}");
            return ExitCode::from(1);
        }
    };
    let thm_a_digest = graph
        .get_active(&n("Base.thmA"))
        .expect("Base.thmA")
        .record
        .hash;

    // 3a. Proof-body-only edit to Base.thmA (`ChangeClass::Body`):
    //     Reference file-cone rebuilds ALL 7 declarations across Base/Mid/Top;
    //     Native LedgerGraph cuts off at Base.thmA ONLY (1 decl; 6 bypassed; Top.usesMidA = CacheHit)!
    let body_dual = match graph.explain_rebuild(
        thm_a_digest,
        ChangeClass::Body,
        None,
        &n("Top.usesMidA"),
        LedgerLimits::default(),
        &mut || false,
    ) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("body explain_rebuild failed: {e}");
            return ExitCode::from(1);
        }
    };
    let proof_body_early_cutoff_ok = body_dual.reference_file_cone.len() == 7
        && body_dual.native_true_cone == vec![n("Base.thmA")]
        && body_dual.bypassed_declarations.len() == 6
        && body_dual.target_explain.cache == CacheOutcome::Hit;

    // 3b. Interface edit to Base.thmA (`ChangeClass::Interface`):
    //     Native LedgerGraph rebuilds ONLY {Base.thmA, Mid.usesThmA, Top.usesMidA} (3 decls),
    //     bypassing {Base.defB, Base.indC, Mid.usesDefB, Top.usesMidB} (4 decls saved)!
    let iface_dual = match graph.explain_rebuild(
        thm_a_digest,
        ChangeClass::Interface,
        None,
        &n("Top.usesMidB"),
        LedgerLimits::default(),
        &mut || false,
    ) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("iface explain_rebuild failed: {e}");
            return ExitCode::from(1);
        }
    };
    let true_cone_bypass_ok = iface_dual.reference_file_cone.len() == 7
        && iface_dual.native_true_cone.len() == 3
        && iface_dual.bypassed_declarations.len() == 4
        && iface_dual.target_explain.cache == CacheOutcome::Hit;

    // 4. Perturbation-test fail-closed demotion to Top_opaque!
    let mut sneaky_producer = decls[0].clone();
    let victim_consumer = decls[1].clone();
    let pert_verdict = validate_by_perturbation(
        &mut sneaky_producer,
        &victim_consumer,
        d("victim_before"),
        d("victim_after_hidden_effect"),
    );
    let perturbation_demoted = matches!(pert_verdict, PerturbationVerdict::DemotedToOpaque { .. })
        && sneaky_producer.writes.is_top()
        && !sneaky_producer.commutes_with(&victim_consumer);
    let post_demote_waves = plan_speculative_waves(&[sneaky_producer, victim_consumer]);
    let barrier_inserted = post_demote_waves.len() == 2 && post_demote_waves[0].has_opaque_barrier;

    let ok = parallel_det
        && proof_body_early_cutoff_ok
        && true_cone_bypass_ok
        && perturbation_demoted
        && barrier_inserted;

    println!(
        "{{\"schema\":\"fln.ledger-semiring-verify/1\",\"lvars_waves\":{},\"parallel_1_8_32_deterministic\":{parallel_det},\"proof_body_ref_cone\":{},\"proof_body_native_cone\":{},\"proof_body_bypassed\":{},\"proof_body_early_cutoff_ok\":{proof_body_early_cutoff_ok},\"iface_ref_cone\":{},\"iface_native_cone\":{},\"iface_bypassed\":{},\"true_cone_bypass_ok\":{true_cone_bypass_ok},\"perturbation_demoted_to_top_opaque\":{perturbation_demoted},\"barrier_inserted\":{barrier_inserted},\"elapsed_ms\":{},\"verdict\":\"{}\"}}",
        waves.len(),
        body_dual.reference_file_cone.len(),
        body_dual.native_true_cone.len(),
        body_dual.bypassed_declarations.len(),
        iface_dual.reference_file_cone.len(),
        iface_dual.native_true_cone.len(),
        iface_dual.bypassed_declarations.len(),
        t0.elapsed().as_millis(),
        if ok { "PASS" } else { "FAIL" }
    );
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
