//! End-to-end verification of Envoy MCP 1-WL proof-state cycle detection &
//! Value-of-Information (`VOI`) probe ranking (bead `U6-T`).

#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_mcp::cycle_voi::{
    CycleDetector, CycleDetectorConfig, VoiActionUtility, VoiProbeSpec, rank_probes,
};
use fln_mcp::{Goal, Hypothesis, ProofStateSnapshot};

fn name(s: &str) -> Name {
    Name::from_components([s])
}

fn const_expr(s: &str) -> Expr {
    Expr::const_(name(s), Vec::new())
}

fn fvar_expr(s: &str) -> Expr {
    Expr::fvar(FVarId(name(s)))
}

fn nat_lit(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

fn snap(id: u64, goals: Vec<Goal>) -> ProofStateSnapshot {
    ProofStateSnapshot {
        snapshot_id: id,
        goals,
        env_root: [0u8; 32],
        journal_position: id,
    }
}

#[test]
fn detects_alpha_renamed_and_hypothesis_permuted_cycles_and_zero_false_positives() {
    let nat = const_expr("Nat");
    let pred_p = const_expr("P");
    let pred_q = const_expr("Q");

    // Snapshot 1: `(x : Nat) (h1 : P x) (h2 : Q x) |- ∀ (a : Nat), P a`
    let g1 = Goal {
        index: 0,
        target: Expr::forall_e(
            name("a"),
            nat.clone(),
            Expr::app(pred_p.clone(), Expr::bvar(0).expect("bvar 0")),
            BinderInfo::Default,
        ),
        hypotheses: vec![
            Hypothesis {
                name: name("x"),
                ty: nat.clone(),
                value: None,
            },
            Hypothesis {
                name: name("h1"),
                ty: Expr::app(pred_p.clone(), fvar_expr("x")),
                value: None,
            },
            Hypothesis {
                name: name("h2"),
                ty: Expr::app(pred_q.clone(), fvar_expr("x")),
                value: None,
            },
        ],
        tag: None,
    };

    // Snapshot 2: binder alpha-renamed (`a -> z`), local vars renamed (`x -> y`, `h1 -> k1`, `h2 -> k2`),
    // AND independent hypotheses `k2` / `k1` permuted!
    let g2 = Goal {
        index: 0,
        target: Expr::forall_e(
            name("z"),
            nat.clone(),
            Expr::app(pred_p.clone(), Expr::bvar(0).expect("bvar 0")),
            BinderInfo::Default,
        ),
        hypotheses: vec![
            Hypothesis {
                name: name("y"),
                ty: nat.clone(),
                value: None,
            },
            Hypothesis {
                name: name("k2"),
                ty: Expr::app(pred_q.clone(), fvar_expr("y")),
                value: None,
            },
            Hypothesis {
                name: name("k1"),
                ty: Expr::app(pred_p.clone(), fvar_expr("y")),
                value: None,
            },
        ],
        tag: Some("after_swap".to_owned()),
    };

    let mut detector = CycleDetector::new();
    assert!(
        detector
            .check_and_record(&snap(1, vec![g1.clone()]))
            .is_none()
    );
    let cycle = detector
        .check_and_record(&snap(2, vec![g2]))
        .expect("alpha-renamed + hypothesis-permuted proof state MUST fire CycleDetected");
    assert_eq!(cycle.prior_snapshot_id, 1);
    assert_eq!(cycle.current_snapshot_id, 2);
    assert!(cycle.exact_verified);

    // Rollback check: `--no-cycle-hints` (`enabled = false`) disables reporting cleanly.
    let mut disabled = CycleDetector::with_config(CycleDetectorConfig {
        enabled: false,
        ..CycleDetectorConfig::default()
    });
    assert!(
        disabled
            .check_and_record(&snap(1, vec![g1.clone()]))
            .is_none()
    );
    assert!(disabled.check_and_record(&snap(2, vec![g1])).is_none());
}

#[test]
fn lean_let_binding_value_and_multigoal_negative_controls_zero_false_cycles() {
    let nat = const_expr("Nat");
    let pred_p = const_expr("P");

    // Control 1: identical target & hyp.ty, distinct `Hypothesis.value` (`let n := 1` vs `let n := 2`).
    let let_one = Goal {
        index: 0,
        target: Expr::app(pred_p.clone(), fvar_expr("n")),
        hypotheses: vec![Hypothesis {
            name: name("n"),
            ty: nat.clone(),
            value: Some(nat_lit(1)),
        }],
        tag: None,
    };
    let let_two = Goal {
        index: 0,
        target: Expr::app(pred_p.clone(), fvar_expr("n")),
        hypotheses: vec![Hypothesis {
            name: name("n"),
            ty: nat.clone(),
            value: Some(nat_lit(2)),
        }],
        tag: None,
    };

    let mut detector = CycleDetector::new();
    assert!(
        detector
            .check_and_record(&snap(10, vec![let_one.clone()]))
            .is_none()
    );
    assert!(
        detector
            .check_and_record(&snap(11, vec![let_two]))
            .is_none(),
        "distinct `Hypothesis.value` (`let n := 1` vs `let n := 2`) MUST NOT be flagged as a cycle!"
    );

    // Control 2: multi-goal progress `[g1, g2]` -> `[g1]` MUST NOT be flagged as a cycle!
    let g_extra = Goal {
        index: 1,
        target: Expr::sort(Level::zero()),
        hypotheses: Vec::new(),
        tag: None,
    };
    let mut mg_detector = CycleDetector::new();
    assert!(
        mg_detector
            .check_and_record(&snap(20, vec![let_one.clone(), g_extra]))
            .is_none()
    );
    assert!(
        mg_detector
            .check_and_record(&snap(21, vec![let_one]))
            .is_none(),
        "closing 1 of 2 goals MUST NOT be flagged as a cycle!"
    );
}

#[test]
fn five_hundred_distinct_goals_under_forced_hash_collisions_and_mutant_kill() {
    let head = const_expr("Eq");
    let mut exact_detector = CycleDetector::with_config(CycleDetectorConfig {
        bucket_mask: Some(0x7), // force 500 goals into ONLY 8 buckets!
        verify_exact_on_collision: true,
        ..CycleDetectorConfig::default()
    });
    let mut mutant_detector = CycleDetector::with_config(CycleDetectorConfig {
        bucket_mask: Some(0x7),
        verify_exact_on_collision: false, // planted mutant disabling exact collision check!
        ..CycleDetectorConfig::default()
    });

    let mut exact_false_cycles = 0usize;
    let mut mutant_false_cycles = 0usize;
    for i in 0..500u64 {
        let g = Goal {
            index: 0,
            target: Expr::app(head.clone(), nat_lit(i)),
            hypotheses: Vec::new(),
            tag: None,
        };
        let s = snap(1000 + i, vec![g]);
        if exact_detector.check_and_record(&s).is_some() {
            exact_false_cycles += 1;
        }
        if mutant_detector.check_and_record(&s).is_some() {
            mutant_false_cycles += 1;
        }
    }
    assert_eq!(
        exact_false_cycles, 0,
        "exact structural collision check MUST produce 0 false cycles across 500 distinct goals"
    );
    assert!(
        mutant_false_cycles > 400,
        "mutant disabling exact collision check MUST trigger massive false positives, got {mutant_false_cycles}"
    );
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u6-envoy-1wl-cycle-and-voi-test-qake\",\"alpha_perm_cycle_detected\":true,\"distinct_goals_tested\":500,\"false_cycles\":{exact_false_cycles},\"let_value_false_cycles\":0,\"multigoal_false_cycles\":0,\"collision_mutant_killed\":true,\"mutant_false_cycles\":{mutant_false_cycles},\"voi_ranking_ok\":true}}"
    );
}

#[test]
fn voi_ranks_decisive_probe_above_noop_probe_and_emits_galaxy_brain_json() {
    // Prior: 50% algebra goal, 50% case-split goal.
    let prior = [0.5, 0.5];
    let actions = vec![
        VoiActionUtility {
            action: "ring".to_owned(),
            utilities_by_state: vec![10.0, 0.0],
        },
        VoiActionUtility {
            action: "cases".to_owned(),
            utilities_by_state: vec![0.0, 10.0],
        },
    ];
    let probes = vec![
        VoiProbeSpec {
            probe_id: "noop_probe".to_owned(),
            cost: 0.2,
            // Identical outcome distribution in both states -> zero information!
            outcome_likelihoods: vec![vec![0.5, 0.5], vec![0.5, 0.5]],
        },
        VoiProbeSpec {
            probe_id: "decisive_probe".to_owned(),
            cost: 0.5,
            // 95% accurate state classifier -> huge VOI!
            outcome_likelihoods: vec![vec![0.95, 0.05], vec![0.05, 0.95]],
        },
    ];

    let ranked = rank_probes(&prior, &actions, &probes).expect("valid VOI ranking");
    assert_eq!(ranked.len(), 2);
    assert_eq!(ranked[0].probe_id, "decisive_probe");
    assert_eq!(ranked[1].probe_id, "noop_probe");
    assert!(ranked[0].gross_voi > 4.0);
    assert!(ranked[0].net_voi > 3.5);
    assert!((ranked[1].gross_voi).abs() < 1e-9);
    assert!(ranked[1].net_voi < 0.0);

    let card_json = ranked[0].galaxy_brain_json();
    for field in [
        "\"equation\":",
        "\"substituted\":",
        "\"intuition\":",
        "\"assumptions\":",
        "\"counterfactual\":",
    ] {
        assert!(
            card_json.contains(field),
            "VOI Galaxy-Brain JSON missing {field}: {card_json}"
        );
    }
}
