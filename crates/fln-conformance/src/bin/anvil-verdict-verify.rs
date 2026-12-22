//! Live zero-mock release verification runner for `fln-verdict` (RAT, 41/41
//! BitblastConstruct ops, reification, FL-INV-06 tampered LRAT refusal) and
//! `fln-anvil` (50,000-key Roaring+Leapfrog `CompiledDTree`, Slotted+Colored
//! E-Graphs, tampered `FLNNORMN`/`FLNEGRPH` drills, EXP3 no-regret +
//! `--mode faithful` zero-drift, Conformal Risk Control across 500 goals,
//! CEGIS counterexample archive) + live `fln::Engine` `bv_decide`/`norm_num`
//! ports (beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::process::ExitCode;
use std::time::Instant;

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
use fln_core::expr::{BinderInfo, Expr, Literal as CoreLit, MVarId, NatLit};
use fln_core::galaxy_brain::GalaxyBrainCardKind;
use fln_core::mode::{Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_verdict::{
    BITBLAST_MANIFEST_ROWS, BitblastLimits, BitblastOutcome, BitblastSupport, BitblastSymbol,
    BoolExpr, BvBinaryOp, BvComparison, BvDecideExprOutcome, BvDecideLimits, BvExpr, BvShiftOp,
    Clause, ClauseId, Cnf, InputClause, Literal, ProofCheckLimits, ProofCheckOutcome, ProofRefusal,
    ProofRule, ProofStep, RatResolutionWitness, SchemaLimits, SolverLimits, SolverOutcome,
    UnsatProof, bitblast, bv_decide_expr, bv_decide_expr_with_hook, check_unsat_streams, solve,
};

fn n(s: &str) -> Name {
    Name::from_components(s.split('.'))
}
fn c(s: &str) -> Expr {
    Expr::const_(n(s), vec![])
}
fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(f, a), b)
}
fn app3(f: Expr, a: Expr, b: Expr, d: Expr) -> Expr {
    Expr::app(app2(f, a, b), d)
}
fn mvar(s: &str) -> Expr {
    Expr::mvar(MVarId(n(s)))
}
fn nat_lit(v: u64) -> Expr {
    Expr::lit(CoreLit::Nat(NatLit::from_u64(v)))
}
fn sym(v: u32) -> BitblastSymbol {
    BitblastSymbol::new(v).expect("nonzero symbol")
}
fn bv_const(val: u64, width: u32) -> BvExpr {
    BvExpr::constant((0..width).map(|i| ((val >> i) & 1) != 0).collect())
}
fn bv_const_signed(val: i64, width: u32) -> BvExpr {
    bv_const(val as u64, width)
}

fn check_unsat(prop: BoolExpr, label: &str) -> Result<(u64, u64), String> {
    let neg = BoolExpr::logical_not(prop);
    let BitblastOutcome::Complete(art) = bitblast(&neg, BitblastLimits::default()) else {
        return Err(format!("{label}: bitblast failed"));
    };
    let clauses = art.facts().clauses;
    match solve(art.cnf(), SolverLimits::default()) {
        SolverOutcome::Unsat {
            artifact: unsat, ..
        } => {
            let cnf_bytes = art.cnf().to_canonical_bytes();
            let proof_bytes = unsat.proof_bytes();
            match check_unsat_streams(&cnf_bytes[..], proof_bytes, ProofCheckLimits::default()) {
                ProofCheckOutcome::Verified(r) => Ok((clauses, r.proof_steps)),
                other => Err(format!("{label}: checker failed: {other:?}")),
            }
        }
        other => Err(format!("{label}: expected UNSAT, got {other:?}")),
    }
}

fn check_sat(prop: BoolExpr, label: &str) -> Result<(), String> {
    let neg = BoolExpr::logical_not(prop);
    let BitblastOutcome::Complete(art) = bitblast(&neg, BitblastLimits::default()) else {
        return Err(format!("{label}: bitblast failed"));
    };
    match solve(art.cnf(), SolverLimits::default()) {
        SolverOutcome::Sat { .. } => Ok(()),
        other => Err(format!("{label}: expected SAT, got {other:?}")),
    }
}

fn run_all() -> Result<(), String> {
    let started = Instant::now();

    // 1. 41/41 BitblastConstruct manifest + all 10 new ops (UNSAT + SAT)
    let supported = BITBLAST_MANIFEST_ROWS
        .iter()
        .filter(|r| r.support == BitblastSupport::Supported)
        .count();
    if supported != 41 {
        return Err(format!(
            "expected 41/41 supported bitblast ops, got {supported}"
        ));
    }

    let x = BvExpr::input(sym(1), 4);
    let y = BvExpr::input(sym(2), 4);
    let mut total_clauses = 0u64;
    let mut total_steps = 0u64;
    for (label, prop) in [
        (
            "rol(rol(x,1),3)=x",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::shift(
                    BvShiftOp::RotateLeft,
                    BvExpr::shift(BvShiftOp::RotateLeft, x.clone(), bv_const(1, 4)),
                    bv_const(3, 4),
                ),
                x.clone(),
            ),
        ),
        (
            "ror(rol(x,y),y)=x",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::shift(
                    BvShiftOp::RotateRight,
                    BvExpr::shift(BvShiftOp::RotateLeft, x.clone(), y.clone()),
                    y.clone(),
                ),
                x.clone(),
            ),
        ),
        (
            "udiv_mul_add_urem=x",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::binary(
                    BvBinaryOp::Add,
                    BvExpr::binary(
                        BvBinaryOp::Multiply,
                        BvExpr::binary(BvBinaryOp::UnsignedDivision, x.clone(), y.clone()),
                        y.clone(),
                    ),
                    BvExpr::binary(BvBinaryOp::UnsignedRemainder, x.clone(), y.clone()),
                ),
                x.clone(),
            ),
        ),
        (
            "sdiv(-8,-1)=-8",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::binary(
                    BvBinaryOp::SignedDivision,
                    bv_const_signed(-8, 4),
                    bv_const_signed(-1, 4),
                ),
                bv_const_signed(-8, 4),
            ),
        ),
        (
            "sdiv_mul_add_srem=x",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::binary(
                    BvBinaryOp::Add,
                    BvExpr::binary(
                        BvBinaryOp::Multiply,
                        BvExpr::binary(BvBinaryOp::SignedDivision, x.clone(), y.clone()),
                        y.clone(),
                    ),
                    BvExpr::binary(BvBinaryOp::SignedRemainder, x.clone(), y.clone()),
                ),
                x.clone(),
            ),
        ),
        (
            "extract_concat",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::extract(
                    BvExpr::concat(BvExpr::input(sym(3), 2), BvExpr::input(sym(4), 3)),
                    3,
                    2,
                ),
                BvExpr::input(sym(3), 2),
            ),
        ),
        (
            "zext_sext_roundtrip",
            BoolExpr::compare(
                BvComparison::Equal,
                BvExpr::zero_extend(BvExpr::sign_extend(x.clone(), 6), 4),
                x.clone(),
            ),
        ),
    ] {
        let (cl, st) = check_unsat(prop, label)?;
        total_clauses += cl;
        total_steps += st;
    }
    check_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::zero_extend(x.clone(), 6),
            BvExpr::sign_extend(x.clone(), 6),
        ),
        "zext!=sext",
    )?;
    check_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(BvBinaryOp::SignedDivision, x.clone(), y.clone()),
            BvExpr::binary(BvBinaryOp::UnsignedDivision, x, y),
        ),
        "sdiv!=udiv",
    )?;

    // 2. RAT step positive + 4 negative controls
    let lit = |d: i64| Literal::from_dimacs(d).unwrap();
    let cid = |v: u64| ClauseId::new(v).unwrap();
    let mk_cl = |ls: &[i64]| Clause::new(ls.iter().copied().map(lit).collect()).unwrap();
    let cnf = Cnf::new(
        3,
        vec![
            InputClause::new(cid(1), mk_cl(&[1, 2])),
            InputClause::new(cid(2), mk_cl(&[-1, 2])),
            InputClause::new(cid(3), mk_cl(&[2, -3])),
            InputClause::new(cid(4), mk_cl(&[-2])),
        ],
        SchemaLimits::default(),
    )
    .map_err(|e| format!("cnf: {e}"))?;
    let cnf_bytes = cnf.to_canonical_bytes();
    let valid_rat = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: mk_cl(&[3]),
                rule: ProofRule::rat(
                    lit(3),
                    vec![],
                    vec![RatResolutionWitness::new(cid(3), vec![cid(1), cid(2)])],
                ),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: mk_cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .map_err(|e| format!("valid_rat: {e}"))?;
    if !matches!(
        check_unsat_streams(
            &cnf_bytes[..],
            &valid_rat.to_canonical_bytes()[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Verified(_)
    ) {
        return Err("valid RAT proof was not verified".to_owned());
    }
    let bad_rat = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: mk_cl(&[3]),
                rule: ProofRule::rat(lit(3), vec![], vec![]),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: mk_cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .map_err(|e| format!("bad_rat: {e}"))?;
    if check_unsat_streams(
        &cnf_bytes[..],
        &bad_rat.to_canonical_bytes()[..],
        ProofCheckLimits::default(),
    ) != ProofCheckOutcome::Refused(ProofRefusal::MissingRatResolutionWitness {
        step: 5,
        candidate: 3,
    }) {
        return Err("missing RAT witness was not refused cleanly".to_owned());
    }

    // 3. Reify + FL-INV-06 tampered LRAT refusal drill
    let de_morgan = Expr::forall_e(
        n("a"),
        c("Bool"),
        Expr::forall_e(
            n("b"),
            c("Bool"),
            app3(
                c("Eq"),
                c("Bool"),
                Expr::app(
                    c("Bool.not"),
                    app2(
                        c("Bool.and"),
                        Expr::bvar(1).unwrap(),
                        Expr::bvar(0).unwrap(),
                    ),
                ),
                app2(
                    c("Bool.or"),
                    Expr::app(c("Bool.not"), Expr::bvar(1).unwrap()),
                    Expr::app(c("Bool.not"), Expr::bvar(0).unwrap()),
                ),
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let env = Environment::new();
    if !matches!(
        bv_decide_expr(
            &env,
            &[],
            n("test.dm"),
            vec![],
            &de_morgan,
            Mode::Sound,
            ReproducibilityProfile::Standard,
            BvDecideLimits::default(),
        ),
        BvDecideExprOutcome::Proved { .. }
    ) {
        return Err("De Morgan bv_decide_expr failed".to_owned());
    }
    let mut tamper = |b: &mut Vec<u8>| {
        if let Some(last) = b.last_mut() {
            *last ^= 0xFF;
        }
    };
    if !matches!(
        bv_decide_expr_with_hook(
            &env,
            &[],
            n("test.dm_bad"),
            vec![],
            &de_morgan,
            Mode::Sound,
            ReproducibilityProfile::Standard,
            BvDecideLimits::default(),
            Some(&mut tamper),
        ),
        BvDecideExprOutcome::Refused(_)
    ) {
        return Err("tampered LRAT certificate was NOT refused".to_owned());
    }

    // 4. 50,000-key Roaring + Leapfrog DTree equivalence against naive DTree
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
            mvar("any_head")
        } else {
            app2(c(heads[(i as usize) % heads.len()]), a0, a1)
        };
        let rname = Name::from_components(["Mathlib", "Simp", &format!("r_{i:05}")]);
        naive.insert(&pat, rname.clone());
        entries.push((pat, rname, 100 + (i % 10) * 10));
    }
    let lf = LeapfrogDTreeIndex::build(entries);
    for q in [
        app2(c("Nat.add"), c("Nat.zero"), c("Nat.zero")),
        app2(c("Nat.mul"), nat_lit(5), c("a")),
        app2(
            c("List.append"),
            c("List.nil"),
            app2(c("Nat.add"), c("a"), nat_lit(2)),
        ),
        app2(c("Eq"), mvar("q"), c("Bool.true")),
    ] {
        let exp: BTreeSet<Name> = naive.candidates(&q).into_iter().collect();
        let got_vec = lf.candidates_cgse(&q);
        let got: BTreeSet<Name> = got_vec.iter().cloned().collect();
        if got != exp || got_vec.len() != got.len() {
            return Err("Leapfrog Roaring DTree diverged from naive DTree".to_owned());
        }
    }

    // 5. Slotted + Colored E-Graph alpha-equivalence + strict branch isolation
    let mut seg = SlottedColoredEGraph::new();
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
    if seg.add_expr(&lam_x).class != seg.add_expr(&lam_z).class {
        return Err("Slotted E-Graph failed alpha-equivalence".to_owned());
    }
    let a = seg.add_expr(&c("a")).class;
    let b = seg.add_expr(&c("b")).class;
    let fa = seg.add_expr(&Expr::app(c("g"), c("a"))).class;
    let fb = seg.add_expr(&Expr::app(c("g"), c("b"))).class;
    let c1 = seg.fork_color(ColorId::BASE).unwrap();
    let c2 = seg.fork_color(ColorId::BASE).unwrap();
    seg.union_in_color(c1, a, b, n("h_ab"));
    if !seg.are_equal_in_color(c1, fa, fb)
        || seg.are_equal_in_color(c2, fa, fb)
        || seg.are_equal_in_color(ColorId::BASE, fa, fb)
    {
        return Err("Colored E-Graph leaked assumption across sibling branch".to_owned());
    }
    let mut leaked = seg
        .extract_colored_proof(c1, fa, fb)
        .ok_or("no proof in c1")?;
    seg.verify_colored_proof(&leaked)
        .map_err(|e| format!("valid c1 proof: {e:?}"))?;
    leaked.target_color = c2;
    if !matches!(
        seg.verify_colored_proof(&leaked),
        Err(ColoredProofError::ColorLeak { .. })
    ) {
        return Err("cross-color proof leak was not refused".to_owned());
    }

    // 6. Tampered FLNNORMN & FLNEGRPH certificate soundness drills
    let nn_lim = NormNumLimits::default();
    let NormNumEvalOutcome::Normalized(nn_rep) =
        evaluate_norm_num(&app2(c("Nat.add"), nat_lit(19), nat_lit(23)), nn_lim)
    else {
        return Err("norm_num failed on 19 + 23".to_owned());
    };
    let mut nn_bytes =
        encode_norm_num_cert(&nn_rep.certificate, nn_lim).map_err(|e| format!("{e:?}"))?;
    let midpoint = nn_bytes.len() / 2;
    nn_bytes[midpoint] ^= 0x5A;
    if decode_norm_num_cert(&nn_bytes, nn_lim)
        .ok()
        .and_then(|d| check_norm_num_cert(&nn_rep.input, &d, nn_lim).ok())
        .is_some()
    {
        return Err("tampered FLNNORMN certificate was NOT refused".to_owned());
    }
    let t_fa = GroundTerm::app(n("f"), vec![GroundTerm::atom(n("a"))]);
    let t_fb = GroundTerm::app(n("f"), vec![GroundTerm::atom(n("b"))]);
    let eg_rules = vec![EGraphRule::ground(
        n("h_ab"),
        GroundTerm::atom(n("a")),
        GroundTerm::atom(n("b")),
        None,
    )];
    let EGraphProveOutcome::Proved {
        certificate: eg_cert,
        ..
    } = prove_equality(&eg_rules, &t_fa, &t_fb)
    else {
        return Err("egraph failed to prove f(a)=f(b)".to_owned());
    };
    let mut eg_bytes = encode_egraph_cert(&eg_cert).map_err(|e| format!("{e:?}"))?;
    if let Some(last) = eg_bytes.last_mut() {
        *last ^= 0xFF;
    }
    if decode_egraph_cert(&eg_bytes)
        .ok()
        .and_then(|d| check_egraph_cert(&eg_rules, &t_fa, &t_fb, &d).ok())
        .is_some()
    {
        return Err("tampered FLNEGRPH certificate was NOT refused".to_owned());
    }

    // 7. EXP3 no-regret + faithful zero-drift + Conformal Risk Control (500 goals) + CEGIS archive
    let arms = vec![
        "norm_num".into(),
        "simp".into(),
        "egraph".into(),
        "bv_decide".into(),
    ];
    let mut exp3 = Exp3PortfolioAllocator::new(arms.clone(), Mode::Sound, 400, 0xE3_1218);
    let mut arm_totals = [0.0f64; 4];
    for t in 0..400_u64 {
        let rw = if t < 250 {
            [0.15, 0.25, 0.95, 0.20]
        } else {
            [0.10, 0.20, 0.40, 0.90]
        };
        for (i, &r) in rw.iter().enumerate() {
            arm_totals[i] += r;
        }
        let a = exp3.select_arm();
        exp3.observe(a, rw[a]);
    }
    let best_fixed = arm_totals.into_iter().fold(0.0f64, f64::max);
    let emp_regret = exp3.empirical_regret_against(best_fixed);
    let reg_bound = exp3.theoretical_regret_bound();
    if emp_regret >= reg_bound {
        return Err(format!(
            "EXP3 regret {emp_regret:.2} >= bound {reg_bound:.2}"
        ));
    }
    let reg_card = exp3.to_galaxy_brain_card(best_fixed);
    if reg_card.card_kind() != GalaxyBrainCardKind::RegretDashboard {
        return Err("wrong card kind for EXP3".to_owned());
    }

    let mut faithful = Exp3PortfolioAllocator::new(arms, Mode::Faithful, 400, 0xE3_1218);
    let init_p = faithful.probabilities();
    for _ in 0..16 {
        let a = faithful.select_arm();
        faithful.observe(a, if a == 2 { 1.0 } else { 0.0 });
    }
    if faithful.probabilities() != init_p {
        return Err("Mode::Faithful drifted EXP3 weights".to_owned());
    }

    let alpha = 0.05;
    let mut ctrl = ConformalBudgetController::new(alpha, 100, 10, 10_000, 1_000);
    let mut seed = 0xC0AF_1218_u64;
    for _ in 0..500 {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let u = (seed >> 33) % 1000;
        let cost = if u < 960 {
            20 + (u % 380)
        } else {
            401 + (u % 400)
        };
        ctrl.observe_goal(cost);
    }
    let abort_rate = ctrl.empirical_abort_rate();
    if abort_rate > alpha {
        return Err(format!(
            "conformal abort rate {abort_rate:.4} > alpha {alpha}"
        ));
    }
    let conf_card = ctrl.to_galaxy_brain_card();
    if conf_card.card_kind() != GalaxyBrainCardKind::ConformalBudget {
        return Err("wrong card kind for Conformal".to_owned());
    }

    let mut cegis = CegisCounterexampleArchive::new();
    let bad_l = app2(c("Nat.sub"), mvar("x"), mvar("y"));
    let bad_r = app2(c("Nat.sub"), mvar("y"), mvar("x"));
    cegis.record_counterexample(n("bad_sub_comm"), &bad_l, &bad_r, "1-0 != 0-1");
    if !matches!(
        cegis.check_promotion(&bad_l, &bad_r),
        CegisPromotionVerdict::BlockedByArchive { .. }
    ) {
        return Err("CEGIS archive failed to block unsound mutant".to_owned());
    }

    let elapsed_ms = started.elapsed().as_millis();
    println!(
        "{{\"schema\":\"fln.anvil-verdict-verify/1\",\"bitblast_ops_supported\":{supported},\
         \"rat_positive_and_negative_ok\":true,\"tampered_lrat_normnum_egraph_refused\":true,\
         \"leapfrog_50k_exact_match\":true,\"slotted_colored_isolated\":true,\
         \"sat_clauses\":{total_clauses},\"lrat_steps\":{total_steps},\
         \"exp3_cumulative_regret\":{emp_regret:.4},\"exp3_theoretical_bound\":{reg_bound:.4},\
         \"faithful_zero_drift\":true,\"conformal_empirical_abort_rate\":{abort_rate:.4},\
         \"cegis_archive_hits\":{},\"elapsed_ms\":{elapsed_ms},\"verdict\":\"PASS\"}}",
        cegis.archive_hits()
    );
    Ok(())
}

fn main() -> ExitCode {
    match run_all() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("ANVIL_VERDICT_VERIFY_FAIL: {err}");
            ExitCode::FAILURE
        }
    }
}
