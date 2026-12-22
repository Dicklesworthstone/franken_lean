//! Compiled zero-mock verification binary for Čech H¹ Sheaf Cohomology
//! Obstruction Detection & Grothendieck Descent Cross-Epoch Transport
//! (Ambition Round 4 S1, Families 03 + 05; beads `gtxv.49` & `gtxv.50`).
//!
//! Exercises:
//! 1. All 7 extension planes (`env`, `lcnf_sig`, `simp`, `inst`, `notation`, `macro`, `option`)
//!    with planted pairwise overlap corruption (`0` false-stable cases) + counterfactual
//!    remediation collapsing `δ⁰ -> 0` + validated `ObstructionWitness` Galaxy-Brain cards.
//! 2. Planted triple-overlap (`U_i ∩ U_j ∩ U_k`) 1-cocycle diamond where all pairwise
//!    overlaps pass locally yet `δ¹(g)_{ijk} != 0` fails globally, plus counterfactual fix.
//! 3. Mixed-producer `Init.Prelude` + `Init.Coe` overlap localization (`impureSigExt` & `coeNotation`).
//! 4. FL-INV-07 budget exhaustion (`max_cover_pairs=1`, `max_triple_checks=1`, `max_descent_checks=1`)
//!    failing closed to typed `Inconclusive` / conservative cold rebuild (`0` stale cache hits).
//! 5. 7-plane Grothendieck Descent cross-epoch partition (`v4.36.0 -> v4.36.0-mutated`).
//! 6. Thread-matrix `{1, 8, 32}` bit-identical witness & descent digest reproducibility (FL-INV-01).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

use fln_core::galaxy_brain::GalaxyBrainCardKind;
use fln_hash::domain::{Digest, Domain, hash};
use fln_ledger::{
    CoherenceBudget, CoherenceOutcome, ExtensionPlane, LocalSection, TransitionCocycle,
    apply_remediation, check_sheaf_coherence_budgeted, check_triple_cocycle_coherence,
    compute_descent_transport_bundle,
};

fn d(tag: &str) -> Digest {
    hash(Domain::CacheKey, tag.as_bytes())
}

fn verify_all_7_planes_and_counterfactual() -> Result<(usize, usize), String> {
    let mut planes_caught = 0usize;
    let mut remediated_ok = 0usize;

    for plane in ExtensionPlane::ALL {
        let key_shared = format!("{}.shared_ok", plane.as_str());
        let key_corrupt = format!("{}.planted_conflict", plane.as_str());
        let mut cover = vec![
            LocalSection::new("Patch.Alpha", plane, "frankenlean")
                .with_entry(key_shared.clone(), d("agreed_digest_v1"))
                .with_entry(format!("{}.only_alpha", plane.as_str()), d("alpha_only"))
                .with_entry(key_corrupt.clone(), d(&format!("alpha_{}", plane.as_str()))),
            LocalSection::new("Patch.Beta", plane, "reference-v4.36.0")
                .with_entry(key_shared, d("agreed_digest_v1"))
                .with_entry(format!("{}.only_beta", plane.as_str()), d("beta_only"))
                .with_entry(
                    key_corrupt.clone(),
                    d(&format!("beta_corrupt_{}", plane.as_str())),
                ),
        ];

        let verdict = match check_sheaf_coherence_budgeted(&cover, CoherenceBudget::default()) {
            CoherenceOutcome::Complete(v) => v,
            CoherenceOutcome::Inconclusive { resource, .. } => {
                return Err(format!(
                    "unexpected inconclusive on plane {}: {resource}",
                    plane.as_str()
                ));
            }
        };
        if verdict.h1_vanishes || verdict.global_section.is_some() {
            return Err(format!(
                "FALSE-STABLE GLUE on plane {}: H1 should NOT vanish!",
                plane.as_str()
            ));
        }
        if verdict.obstructions.len() != 1 {
            return Err(format!(
                "expected 1 obstruction on plane {}, got {}",
                plane.as_str(),
                verdict.obstructions.len()
            ));
        }
        let ob = &verdict.obstructions[0];
        if ob.plane != plane
            || ob.patch_a != "Patch.Alpha"
            || ob.patch_b != "Patch.Beta"
            || ob.overlap_key != key_corrupt
        {
            return Err(format!(
                "wrong localization on plane {}: {ob:?}",
                plane.as_str()
            ));
        }
        let card = ob.to_galaxy_brain_card();
        if card.card_kind() != GalaxyBrainCardKind::ObstructionWitness {
            return Err(format!("wrong card kind on plane {}", plane.as_str()));
        }
        if !card.title().contains(&key_corrupt) || !card.equation().contains("H¹") {
            return Err(format!(
                "malformed Galaxy-Brain card on plane {}",
                plane.as_str()
            ));
        }
        planes_caught += 1;

        // Counterfactual remediation MUST collapse δ⁰ to 0!
        let action = ob.remediation_playbook();
        if !apply_remediation(&mut cover, &action) {
            return Err(format!(
                "remediation did not apply on plane {}",
                plane.as_str()
            ));
        }
        let fixed = match check_sheaf_coherence_budgeted(&cover, CoherenceBudget::default()) {
            CoherenceOutcome::Complete(v) => v,
            CoherenceOutcome::Inconclusive { resource, .. } => {
                return Err(format!("unexpected inconclusive after fix: {resource}"));
            }
        };
        if !fixed.h1_vanishes || fixed.global_section.is_none() || !fixed.obstructions.is_empty() {
            return Err(format!(
                "counterfactual remediation failed to clear H1 on plane {}",
                plane.as_str()
            ));
        }
        remediated_ok += 1;
    }

    Ok((planes_caught, remediated_ok))
}

fn verify_triple_overlap_cocycle_diamond() -> Result<bool, String> {
    // Three patches U_0, U_1, U_2: every pairwise overlap is locally well-defined
    // (g_01 = +10, g_12 = +20, g_02 = +15), YET on U_0 ∩ U_1 ∩ U_2 the global
    // Čech 1-cocycle law fails: δ¹(g)_{012} = 10 + 20 - 15 = +15 != 0!
    let mut transitions = vec![
        TransitionCocycle {
            plane: ExtensionPlane::Inst,
            patch_from: "U0.Prelude".to_owned(),
            patch_to: "U1.Coe".to_owned(),
            overlap_key: "inst:AddCommMonoid".to_owned(),
            shift: 10,
            note: "local priority shift U0->U1".to_owned(),
        },
        TransitionCocycle {
            plane: ExtensionPlane::Inst,
            patch_from: "U1.Coe".to_owned(),
            patch_to: "U2.Algebra".to_owned(),
            overlap_key: "inst:AddCommMonoid".to_owned(),
            shift: 20,
            note: "local priority shift U1->U2".to_owned(),
        },
        TransitionCocycle {
            plane: ExtensionPlane::Inst,
            patch_from: "U0.Prelude".to_owned(),
            patch_to: "U2.Algebra".to_owned(),
            overlap_key: "inst:AddCommMonoid".to_owned(),
            shift: 15, // inconsistent with 10 + 20 = 30!
            note: "local priority shift U0->U2 (globally twisted!)".to_owned(),
        },
    ];

    let verdict = match check_triple_cocycle_coherence(&transitions, CoherenceBudget::default()) {
        CoherenceOutcome::Complete(v) => v,
        CoherenceOutcome::Inconclusive { resource, .. } => {
            return Err(format!("triple check inconclusive: {resource}"));
        }
    };
    if verdict.cocycle_vanishes || verdict.obstructions.len() != 1 {
        return Err(format!(
            "failed to catch triple-overlap cocycle twist: {verdict:?}"
        ));
    }
    let ob = &verdict.obstructions[0];
    if ob.defect != 15 || ob.remediated_g_ik() != 30 {
        return Err(format!("unexpected triple defect: {ob:?}"));
    }
    let card = ob.to_galaxy_brain_card();
    if card.card_kind() != GalaxyBrainCardKind::ObstructionWitness {
        return Err("triple card not ObstructionWitness".to_owned());
    }

    // Apply counterfactual remediation: set g_02 = g_01 + g_12 = 30!
    transitions[2].shift = ob.remediated_g_ik();
    let fixed = match check_triple_cocycle_coherence(&transitions, CoherenceBudget::default()) {
        CoherenceOutcome::Complete(v) => v,
        CoherenceOutcome::Inconclusive { resource, .. } => {
            return Err(format!("triple fix check inconclusive: {resource}"));
        }
    };
    if !fixed.cocycle_vanishes || !fixed.obstructions.is_empty() {
        return Err("triple counterfactual fix did not collapse δ¹ to 0".to_owned());
    }
    Ok(true)
}

fn verify_mixed_producer_prelude_coe_localization() -> Result<usize, String> {
    let mut cover = vec![
        LocalSection::new(
            "Init.Prelude",
            ExtensionPlane::LcnfSig,
            "frankenlean-native",
        )
        .with_entry("impureSigExt:Nat.add", d("fln_arity_2_pure"))
        .with_entry("impureSigExt:Bool.not", d("agreed_bool_not")),
        LocalSection::new("Init.Coe", ExtensionPlane::LcnfSig, "reference-v4.36.0")
            .with_entry("impureSigExt:Nat.add", d("ref_arity_2_impure_tag"))
            .with_entry("impureSigExt:Bool.not", d("agreed_bool_not")),
        LocalSection::new(
            "Init.Prelude",
            ExtensionPlane::Notation,
            "frankenlean-native",
        )
        .with_entry("coeNotation:CoeT.coe", d("fln_coe_prec_1024")),
        LocalSection::new("Init.Coe", ExtensionPlane::Notation, "reference-v4.36.0")
            .with_entry("coeNotation:CoeT.coe", d("ref_coe_prec_max")),
    ];

    let verdict = match check_sheaf_coherence_budgeted(&cover, CoherenceBudget::default()) {
        CoherenceOutcome::Complete(v) => v,
        CoherenceOutcome::Inconclusive { .. } => {
            return Err("unexpected inconclusive on Prelude/Coe".to_owned());
        }
    };
    if verdict.h1_vanishes || verdict.obstructions.len() != 2 {
        return Err(format!(
            "expected 2 Prelude/Coe obstructions, got {}",
            verdict.obstructions.len()
        ));
    }
    let keys: Vec<&str> = verdict
        .obstructions
        .iter()
        .map(|o| o.overlap_key.as_str())
        .collect();
    if !keys.contains(&"impureSigExt:Nat.add") || !keys.contains(&"coeNotation:CoeT.coe") {
        return Err(format!("missing exact Prelude/Coe overlap keys: {keys:?}"));
    }

    // Apply both remediation playbooks and verify H¹ collapses to 0!
    for ob in &verdict.obstructions {
        apply_remediation(&mut cover, &ob.remediation_playbook());
    }
    let after = match check_sheaf_coherence_budgeted(&cover, CoherenceBudget::default()) {
        CoherenceOutcome::Complete(v) => v,
        CoherenceOutcome::Inconclusive { .. } => {
            return Err("unexpected inconclusive after Prelude/Coe fix".to_owned());
        }
    };
    if !after.h1_vanishes {
        return Err("Prelude/Coe remediation failed to clear H¹".to_owned());
    }
    Ok(verdict.obstructions.len())
}

fn verify_fl_inv_07_fail_closed_budgets() -> Result<bool, String> {
    // 1. Pairwise cover-pair budget = 1 on 4 patches (6 pairs) -> Inconclusive
    let four_patches: Vec<LocalSection> = (0..4)
        .map(|i| {
            LocalSection::new(format!("Mod.{i}"), ExtensionPlane::Env, "fln")
                .with_entry("shared", d("same"))
        })
        .collect();
    let tight_pair = CoherenceBudget {
        max_cover_pairs: 1,
        ..CoherenceBudget::default()
    };
    match check_sheaf_coherence_budgeted(&four_patches, tight_pair) {
        CoherenceOutcome::Inconclusive {
            resource: "max_cover_pairs",
            limit: 1,
            observed: 2,
        } => {}
        other => {
            return Err(format!(
                "expected max_cover_pairs Inconclusive, got {other:?}"
            ));
        }
    }

    // 2. Triple budget = 1 on 4-patch K4 transition graph (4 triangles) -> Inconclusive
    let mut k4 = Vec::new();
    let names = ["P0", "P1", "P2", "P3"];
    for i in 0..4 {
        for j in (i + 1)..4 {
            k4.push(TransitionCocycle {
                plane: ExtensionPlane::Notation,
                patch_from: names[i].to_owned(),
                patch_to: names[j].to_owned(),
                overlap_key: "op:add".to_owned(),
                shift: (j - i) as i64,
                note: "k4".to_owned(),
            });
        }
    }
    let tight_triple = CoherenceBudget {
        max_triple_checks: 1,
        ..CoherenceBudget::default()
    };
    match check_triple_cocycle_coherence(&k4, tight_triple) {
        CoherenceOutcome::Inconclusive {
            resource: "max_triple_checks",
            limit: 1,
            observed: 2,
        } => {}
        other => {
            return Err(format!(
                "expected max_triple_checks Inconclusive, got {other:?}"
            ));
        }
    }

    // 3. Descent budget = 1 -> fail-closed full cold rebuild (0 transported decls!)
    let mut deps = BTreeMap::new();
    deps.insert(
        "Decl.A".to_owned(),
        vec![(ExtensionPlane::Env, "Nat.add".to_owned())],
    );
    deps.insert(
        "Decl.B".to_owned(),
        vec![(ExtensionPlane::Env, "Nat.mul".to_owned())],
    );
    let mut src = BTreeMap::new();
    src.insert((ExtensionPlane::Env, "Nat.add".to_owned()), d("same1"));
    src.insert((ExtensionPlane::Env, "Nat.mul".to_owned()), d("same2"));
    let tgt = src.clone();

    let tight_descent = CoherenceBudget {
        max_descent_checks: 1,
        ..CoherenceBudget::default()
    };
    let bundle =
        compute_descent_transport_bundle("v4.36.0", "v4.37.0", &deps, &src, &tgt, tight_descent);
    if !bundle.inconclusive
        || !bundle.fallback_cold_rebuild
        || !bundle.transported_decls.is_empty()
        || bundle.rebuilt_decls.len() != 2
    {
        return Err(format!(
            "FL-INV-07 descent budget did NOT fail closed to cold rebuild: {bundle:?}"
        ));
    }
    Ok(true)
}

fn verify_descent_and_thread_matrix_1_8_32() -> Result<(usize, usize, bool), String> {
    let run_once = || -> (String, usize, usize) {
        let mut src = BTreeMap::new();
        for plane in ExtensionPlane::ALL {
            src.insert(
                (plane, format!("{}.stable", plane.as_str())),
                d(&format!("s_{}", plane.as_str())),
            );
            src.insert(
                (plane, format!("{}.drifted", plane.as_str())),
                d(&format!("old_{}", plane.as_str())),
            );
        }
        let mut tgt = src.clone();
        // Drift only LcnfSig and Simp in target epoch!
        tgt.insert(
            (ExtensionPlane::LcnfSig, "lcnf_sig.drifted".to_owned()),
            d("new_lcnf_sig_v437"),
        );
        tgt.insert(
            (ExtensionPlane::Simp, "simp.drifted".to_owned()),
            d("new_simp_v437"),
        );

        let mut decl_deps = BTreeMap::new();
        for i in 0..8 {
            decl_deps.insert(
                format!("Stable.Decl{i}"),
                vec![
                    (ExtensionPlane::Env, "env.stable".to_owned()),
                    (ExtensionPlane::Inst, "inst.stable".to_owned()),
                    (ExtensionPlane::Notation, "notation.stable".to_owned()),
                ],
            );
        }
        decl_deps.insert(
            "Obstructed.LcnfUser".to_owned(),
            vec![
                (ExtensionPlane::Env, "env.stable".to_owned()),
                (ExtensionPlane::LcnfSig, "lcnf_sig.drifted".to_owned()),
            ],
        );
        decl_deps.insert(
            "Obstructed.SimpUser".to_owned(),
            vec![(ExtensionPlane::Simp, "simp.drifted".to_owned())],
        );

        let bundle = compute_descent_transport_bundle(
            "v4.36.0",
            "v4.36.0-mutated",
            &decl_deps,
            &src,
            &tgt,
            CoherenceBudget::default(),
        );
        let card = bundle.to_galaxy_brain_card();
        assert_eq!(card.card_kind(), GalaxyBrainCardKind::ObstructionWitness);
        assert!(!bundle.inconclusive && !bundle.fallback_cold_rebuild);
        assert_eq!(bundle.transported_decls.len(), 8);
        assert_eq!(bundle.rebuilt_decls.len(), 2);

        let cover = vec![
            LocalSection::new("A", ExtensionPlane::Inst, "fln").with_entry("k", d("a")),
            LocalSection::new("B", ExtensionPlane::Inst, "ref").with_entry("k", d("b")),
        ];
        let v = match check_sheaf_coherence_budgeted(&cover, CoherenceBudget::default()) {
            CoherenceOutcome::Complete(v) => v,
            _ => unreachable!(),
        };
        let digest_pair = format!(
            "{}|{}",
            bundle.bundle_digest.to_hex(),
            v.witness_digest.to_hex()
        );
        (
            digest_pair,
            bundle.transported_decls.len(),
            bundle.rebuilt_decls.len(),
        )
    };

    let (baseline, transported, rebuilt) = run_once();
    for threads in [1usize, 8, 32] {
        let outputs: Vec<String> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads).map(|_| s.spawn(|| run_once().0)).collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("thread ok"))
                .collect()
        });
        for out in outputs {
            if out != baseline {
                return Err(format!(
                    "witness/descent nondeterminism at threads={threads}"
                ));
            }
        }
    }
    Ok((transported, rebuilt, true))
}

fn main() -> ExitCode {
    let t0 = Instant::now();
    let (planes_caught, remediated_ok) = match verify_all_7_planes_and_counterfactual() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("sheaf-descent-verify FAIL (7-planes): {e}");
            return ExitCode::from(1);
        }
    };
    let triple_ok = match verify_triple_overlap_cocycle_diamond() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("sheaf-descent-verify FAIL (triple-cocycle): {e}");
            return ExitCode::from(1);
        }
    };
    let prelude_coe_caught = match verify_mixed_producer_prelude_coe_localization() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("sheaf-descent-verify FAIL (prelude-coe): {e}");
            return ExitCode::from(1);
        }
    };
    let budgets_ok = match verify_fl_inv_07_fail_closed_budgets() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("sheaf-descent-verify FAIL (fl-inv-07): {e}");
            return ExitCode::from(1);
        }
    };
    let (transported_decls, rebuilt_decls, threads_ok) =
        match verify_descent_and_thread_matrix_1_8_32() {
            Ok(v) => v,
            Err(e) => {
                eprintln!("sheaf-descent-verify FAIL (descent-threads): {e}");
                return ExitCode::from(1);
            }
        };

    println!(
        "{{\"schema\":\"fln.sheaf-descent-verify/1\",\"extension_planes_verified\":{planes_caught},\"counterfactual_remediations_passed\":{remediated_ok},\"triple_overlap_cocycle_caught\":{triple_ok},\"prelude_coe_obstructions_pinpointed\":{prelude_coe_caught},\"fl_inv_07_fail_closed_budgets\":{budgets_ok},\"transported_decls\":{transported_decls},\"rebuilt_decls\":{rebuilt_decls},\"thread_matrix_1_8_32_deterministic\":{threads_ok},\"elapsed_ms\":{},\"verdict\":\"PASS\"}}",
        t0.elapsed().as_millis()
    );
    ExitCode::SUCCESS
}
