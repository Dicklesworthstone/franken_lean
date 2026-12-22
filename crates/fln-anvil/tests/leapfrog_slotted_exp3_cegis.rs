//! Comprehensive verification of Roaring+Leapfrog `CompiledDTree` equivalence
//! over 50,000 rules, Slotted+Colored E-Graph alpha-equivalence & strict branch
//! isolation, tampered `FLNNORMN`/`FLNEGRPH` certificate rejection, EXP3
//! no-regret + `--mode faithful` zero-drift, Conformal Risk Control across 500
//! goals, and CEGIS counterexample archive blocking
//! (beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use fln_anvil::adaptive_portfolio::{
    CegisCounterexampleArchive, CegisPromotionVerdict, ConformalBudgetController,
    Exp3PortfolioAllocator,
};
use fln_anvil::dtree::DTree;
use fln_anvil::egraph::{
    ColorId, ColoredProofError, EGraphProveOutcome, EGraphRule, GroundTerm, SlottedColoredEGraph,
    check_certificate as check_egraph_cert, decode_certificate as decode_egraph_cert,
    encode_certificate as encode_egraph_cert, prove_equality,
};
use fln_anvil::norm_num::{
    NormNumEvalOutcome, NormNumLimits, check_certificate as check_norm_num_cert,
    decode_certificate as decode_norm_num_cert, encode_certificate as encode_norm_num_cert,
    evaluate as evaluate_norm_num,
};
use fln_anvil::roaring_leapfrog::LeapfrogDTreeIndex;
use fln_core::expr::{BinderInfo, Expr, Literal, MVarId, NatLit};
use fln_core::galaxy_brain::GalaxyBrainCardKind;
use fln_core::mode::Mode;
use fln_core::name::Name;

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn c(s: &str) -> Expr {
    Expr::const_(n(s), vec![])
}

fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(f, a), b)
}

fn mvar(s: &str) -> Expr {
    Expr::mvar(MVarId(n(s)))
}

fn nat_lit(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

#[test]
fn leapfrog_roaring_dtree_matches_naive_dtree_exactly_over_50000_rules_with_cgse_order() {
    let heads = [
        "Nat.add",
        "Nat.mul",
        "List.append",
        "Int.add",
        "BitVec.xor",
        "HAdd.hAdd",
        "HMul.hMul",
        "Eq",
        "LE.le",
        "And",
    ];
    let arg_syms = [
        "Nat.zero",
        "Nat.succ",
        "List.nil",
        "Bool.true",
        "Bool.false",
        "a",
        "b",
        "c",
        "d",
        "e",
    ];

    let mut naive = DTree::new();
    let mut entries = Vec::with_capacity(50_000);

    for i in 0..50_000_u32 {
        let h = heads[(i as usize) % heads.len()];
        let a0 = if i % 7 == 0 {
            mvar("x")
        } else if i % 5 == 0 {
            nat_lit(u64::from(i % 20))
        } else {
            c(arg_syms[((i / 10) as usize) % arg_syms.len()])
        };
        let a1 = if i % 11 == 0 {
            mvar("y")
        } else if i % 13 == 0 {
            app2(c("Nat.add"), mvar("z"), nat_lit(u64::from(i % 4)))
        } else {
            c(arg_syms[((i / 100) as usize) % arg_syms.len()])
        };
        let pat = if i == 49_999 {
            // Wildcard head rule!
            mvar("any_head")
        } else {
            app2(c(h), a0, a1)
        };
        let rname = Name::from_components(["Mathlib", "Simp", &format!("r_{i:05}")]);
        let prio = 100 + (i % 10) * 10;
        naive.insert(&pat, rname.clone());
        entries.push((pat, rname, prio));
    }

    let index = LeapfrogDTreeIndex::build(entries);
    assert_eq!(index.rule_count(), 50_000);

    // Query across diverse concrete, nested, literal, and wildcard queries!
    let queries = [
        app2(c("Nat.add"), c("Nat.zero"), c("Nat.zero")),
        app2(c("Nat.mul"), nat_lit(5), c("a")),
        app2(
            c("List.append"),
            c("List.nil"),
            app2(c("Nat.add"), c("a"), nat_lit(2)),
        ),
        app2(c("BitVec.xor"), c("b"), c("c")),
        app2(c("Eq"), mvar("q"), c("Bool.true")),
        app2(c("Eq"), mvar("q"), app2(c("Nat.add"), c("a"), mvar("q"))),
        mvar("unknown_head"),
        c("Unseen.head"),
    ];

    for q in &queries {
        let expected_set: BTreeSet<Name> = naive.candidates(q).into_iter().collect();
        let got_vec = index.candidates_cgse(q);
        let got_set: BTreeSet<Name> = got_vec.iter().cloned().collect();
        assert_eq!(
            got_set, expected_set,
            "Leapfrog Roaring candidate set diverged from naive DTree on query {q:?}"
        );
        // Verify deduplication + deterministic repeat query!
        assert_eq!(got_vec.len(), got_set.len());
        assert_eq!(got_vec, index.candidates_cgse(q));
    }
}

#[test]
fn wildcard_head_matches_an_application_without_indexed_argument_positions() {
    let pattern = mvar("x");
    let index = LeapfrogDTreeIndex::build(vec![(pattern, n("wild"), 1)]);
    let query = app2(c("f"), c("a"), c("b"));
    assert_eq!(index.candidates_cgse(&query), vec![n("wild")]);
}

#[test]
fn slotted_colored_egraph_alpha_equivalence_and_strict_branch_isolation() {
    let mut eg = SlottedColoredEGraph::new();

    // 1. Slotted native alpha-equivalence: `fun (x : Nat) => f x c` == `fun (z : Nat) => f z c`!
    let lam_x = Expr::lam(
        n("x"),
        c("Nat"),
        app2(c("f"), Expr::bvar(0).unwrap(), c("k")),
        BinderInfo::Default,
    );
    let lam_z = Expr::lam(
        n("z"),
        c("Nat"),
        app2(c("f"), Expr::bvar(0).unwrap(), c("k")),
        BinderInfo::Default,
    );
    let lam_other = Expr::lam(
        n("x"),
        c("Nat"),
        app2(c("f"), c("k"), Expr::bvar(0).unwrap()),
        BinderInfo::Default,
    );
    let cx = eg.add_expr(&lam_x).class;
    let cz = eg.add_expr(&lam_z).class;
    let co = eg.add_expr(&lam_other).class;
    assert_eq!(
        cx, cz,
        "alpha-equivalent lambdas MUST share one slotted e-class"
    );
    assert_ne!(cx, co, "argument-swapped lambda MUST remain distinct");

    // 2. Colored branch isolation: assumption in color c1 propagates congruence inside c1
    //    and NEVER leaks into BASE or sibling c2!
    let a = eg.add_expr(&c("a")).class;
    let b = eg.add_expr(&c("b")).class;
    let d = eg.add_expr(&c("d")).class;
    let fa = eg.add_expr(&Expr::app(c("g"), c("a"))).class;
    let fb = eg.add_expr(&Expr::app(c("g"), c("b"))).class;
    let fd = eg.add_expr(&Expr::app(c("g"), c("d"))).class;

    let c1 = eg.fork_color(ColorId::BASE).expect("c1");
    let c2 = eg.fork_color(ColorId::BASE).expect("c2");

    // Assert `a = b` in c1 only, and `b = d` in c2 only!
    assert!(eg.union_in_color(c1, a, b, n("h_ab")));
    assert!(eg.union_in_color(c2, b, d, n("h_bd")));

    // Congruence inside c1: g a = g b!
    assert!(eg.are_equal_in_color(c1, fa, fb));
    // Strict isolation: g a != g b in BASE and in sibling c2!
    assert!(!eg.are_equal_in_color(ColorId::BASE, fa, fb));
    assert!(!eg.are_equal_in_color(c2, fa, fb));
    assert!(!eg.are_equal_in_color(c1, fa, fd));
    assert!(eg.are_equal_in_color(c2, fb, fd));

    // Extract & independently verify proof in c1; tamper color -> MUST fail with ColorLeak!
    let proof_c1 = eg.extract_colored_proof(c1, fa, fb).expect("proof in c1");
    assert!(eg.verify_colored_proof(&proof_c1).is_ok());

    let mut leaked_proof = proof_c1.clone();
    leaked_proof.target_color = c2;
    assert!(matches!(
        eg.verify_colored_proof(&leaked_proof),
        Err(ColoredProofError::ColorLeak { .. })
    ));
}

#[test]
fn tampered_norm_num_and_egraph_certificates_fail_closed_fl_inv_06() {
    // 1. FLNNORMN certificate tamper drill: compute `2 + 3 = 5`, encode, corrupt, verify refusal!
    let expr = app2(c("Nat.add"), nat_lit(2), nat_lit(3));
    let nn_limits = NormNumLimits::default();
    let NormNumEvalOutcome::Normalized(eval) = evaluate_norm_num(&expr, nn_limits) else {
        panic!("expected NormNum normalized result for 2 + 3");
    };
    let cert_bytes = encode_norm_num_cert(&eval.certificate, nn_limits).expect("encode FLNNORMN");
    let decoded = decode_norm_num_cert(&cert_bytes, nn_limits).expect("valid FLNNORMN decodes");
    assert!(check_norm_num_cert(&eval.input, &decoded, nn_limits).is_ok());

    // Tamper payload bytes -> either decode fails or independent checker rejects!
    let mut tampered = cert_bytes.clone();
    let mid = tampered.len() / 2;
    tampered[mid] ^= 0x5A;
    let tampered_ok = decode_norm_num_cert(&tampered, nn_limits)
        .ok()
        .and_then(|c| check_norm_num_cert(&eval.input, &c, nn_limits).ok())
        .is_some();
    assert!(
        !tampered_ok,
        "tampered FLNNORMN certificate MUST be refused under FL-INV-06"
    );

    // 2. FLNEGRPH certificate tamper drill: prove `f(a) = f(b)` via rule `a -> b`, corrupt, verify refusal!
    let t_fa = GroundTerm::app(n("f"), vec![GroundTerm::atom(n("a"))]);
    let t_fb = GroundTerm::app(n("f"), vec![GroundTerm::atom(n("b"))]);
    let rules = vec![EGraphRule::ground(
        n("h_ab"),
        GroundTerm::atom(n("a")),
        GroundTerm::atom(n("b")),
        None,
    )];
    let EGraphProveOutcome::Proved {
        certificate: cert, ..
    } = prove_equality(&rules, &t_fa, &t_fb)
    else {
        panic!("egraph must prove f(a) = f(b)");
    };
    let eg_bytes = encode_egraph_cert(&cert).expect("encode FLNEGRPH");
    let eg_dec = decode_egraph_cert(&eg_bytes).expect("valid FLNEGRPH decodes");
    assert!(check_egraph_cert(&rules, &t_fa, &t_fb, &eg_dec).is_ok());

    let mut eg_tampered = eg_bytes.clone();
    if let Some(b) = eg_tampered.last_mut() {
        *b ^= 0xFF;
    }
    let eg_tampered_ok = decode_egraph_cert(&eg_tampered)
        .ok()
        .and_then(|c| check_egraph_cert(&rules, &t_fa, &t_fb, &c).ok())
        .is_some();
    assert!(
        !eg_tampered_ok,
        "tampered FLNEGRPH certificate MUST be refused under FL-INV-06"
    );
}

#[test]
fn exp3_regret_bound_faithful_zero_drift_conformal_abort_rate_and_cegis_archive() {
    // 1. EXP3 adversarial shifting solver sequence (K = 4 arms, T = 400 rounds)
    let arms = vec![
        "norm_num".to_owned(),
        "simp".to_owned(),
        "egraph".to_owned(),
        "bv_decide".to_owned(),
    ];
    let mut exp3 = Exp3PortfolioAllocator::new(arms.clone(), Mode::Sound, 400, 0xE3_1218);
    let mut arm_totals = [0.0f64; 4];
    for t in 0..400_u64 {
        // Shifting adversarial rewards: arm 2 dominates rounds 0..250, arm 3 dominates 250..400.
        let rewards = if t < 250 {
            [0.15, 0.25, 0.95, 0.20]
        } else {
            [0.10, 0.20, 0.40, 0.90]
        };
        for (i, &r) in rewards.iter().enumerate() {
            arm_totals[i] += r;
        }
        let chosen = exp3.select_arm();
        exp3.observe(chosen, rewards[chosen]);
    }
    let best_fixed = arm_totals.into_iter().fold(0.0f64, f64::max);
    let emp_regret = exp3.empirical_regret_against(best_fixed);
    let bound = exp3.theoretical_regret_bound();
    assert!(
        emp_regret < bound,
        "EXP3 empirical regret {emp_regret:.2} exceeded theoretical bound {bound:.2}"
    );
    let regret_card = exp3.to_galaxy_brain_card(best_fixed);
    assert_eq!(
        regret_card.card_kind(),
        GalaxyBrainCardKind::RegretDashboard
    );
    assert!(regret_card.to_canonical_json().contains("regret_dashboard"));

    // 2. `--mode faithful` pins fixed deterministic schedule with ZERO adaptive drift!
    let mut faithful = Exp3PortfolioAllocator::new(arms, Mode::Faithful, 400, 0xE3_1218);
    assert!(faithful.is_faithful_frozen());
    let initial_probs = faithful.probabilities();
    let mut seq = Vec::new();
    for _ in 0..12 {
        let a = faithful.select_arm();
        seq.push(a);
        faithful.observe(a, if a == 2 { 1.0 } else { 0.0 });
    }
    assert_eq!(seq, vec![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]);
    assert_eq!(
        faithful.probabilities(),
        initial_probs,
        "Mode::Faithful MUST exhibit zero adaptive weight drift"
    );

    // 3. Conformal Risk Control across 500 tactic goals: empirical abort rate <= alpha (0.05)!
    let alpha = 0.05;
    let mut ctrl = ConformalBudgetController::new(alpha, 100, 10, 10_000, 1_000);
    // Warm up 20 goals, then measure across 500 exchangeable goals!
    let mut seed = 0xC0AF_1218_u64;
    let mut next_cost = || -> u64 {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let u = (seed >> 33) % 1000;
        // Heavy-tailed realistic tactic step costs: 96% in [20..400], 4% spikes in [401..800].
        if u < 960 {
            20 + (u % 380)
        } else {
            401 + (u % 400)
        }
    };
    for _ in 0..500 {
        let cost = next_cost();
        ctrl.observe_goal(cost);
    }
    let rate = ctrl.empirical_abort_rate();
    assert!(
        rate <= alpha,
        "Conformal empirical premature-abort rate {rate:.4} exceeded target alpha {alpha:.3}"
    );
    let conf_card = ctrl.to_galaxy_brain_card();
    assert_eq!(conf_card.card_kind(), GalaxyBrainCardKind::ConformalBudget);
    assert!(conf_card.to_canonical_json().contains("conformal_budget"));

    // 4. CEGIS counterexample archive blocks re-promotion of an unsound rewrite mutant!
    let mut archive = CegisCounterexampleArchive::new();
    let unsound_lhs = app2(c("Nat.sub"), mvar("x"), mvar("y"));
    let unsound_rhs = app2(c("Nat.sub"), mvar("y"), mvar("x"));
    assert!(matches!(
        archive.check_promotion(&unsound_lhs, &unsound_rhs),
        CegisPromotionVerdict::Allowed { .. }
    ));
    archive.record_counterexample(
        n("bad_sub_comm"),
        &unsound_lhs,
        &unsound_rhs,
        "counterexample x=1, y=0: 1-0=1 != 0-1=0",
    );
    assert!(matches!(
        archive.check_promotion(&unsound_lhs, &unsound_rhs),
        CegisPromotionVerdict::BlockedByArchive { .. }
    ));
    assert_eq!(archive.archive_hits(), 1);
}
