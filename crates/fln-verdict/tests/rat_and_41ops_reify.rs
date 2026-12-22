//! Comprehensive verification of LRAT RAT checking, all 10 newly implemented
//! BitblastConstruct operations (41/41 coverage matching Lean v4.36.0 exact
//! semantics), Lean Expr reification, and FL-INV-06 tampered-certificate
//! refusal (beads `fln-rc1218-bridge-program-gtxv.21` & `.22`).

#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, Literal as CoreLit, NatLit};
use fln_core::mode::{Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_verdict::{
    BitblastLimits, BitblastOutcome, BitblastSymbol, BoolExpr, BvBinaryOp, BvComparison,
    BvDecideExprOutcome, BvDecideLimits, BvExpr, BvShiftOp, Clause, ClauseId, Cnf, InputClause,
    Literal, ProofCheckLimits, ProofCheckOutcome, ProofRefusal, ProofRule, ProofStep,
    RatResolutionWitness, SchemaLimits, SolverLimits, SolverOutcome, UnsatProof, bitblast,
    bv_decide_expr, bv_decide_expr_with_hook, check_unsat_streams, reify_lean_goal, solve,
};

fn sym(n: u32) -> BitblastSymbol {
    BitblastSymbol::new(n).expect("nonzero symbol")
}

fn bv_const(val: u64, width: u32) -> BvExpr {
    let bits: Vec<bool> = (0..width).map(|i| ((val >> i) & 1) != 0).collect();
    BvExpr::constant(bits)
}

fn bv_const_signed(val: i64, width: u32) -> BvExpr {
    bv_const(val as u64, width)
}

fn assert_valid_unsat(prop: BoolExpr, label: &str) {
    let neg = BoolExpr::logical_not(prop);
    let BitblastOutcome::Complete(art) = bitblast(&neg, BitblastLimits::default()) else {
        panic!("{label}: bitblast failed");
    };
    match solve(art.cnf(), SolverLimits::default()) {
        SolverOutcome::Unsat {
            artifact: unsat, ..
        } => {
            let cnf_bytes = art.cnf().to_canonical_bytes();
            let proof_bytes = unsat.proof_bytes();
            match check_unsat_streams(&cnf_bytes[..], proof_bytes, ProofCheckLimits::default()) {
                ProofCheckOutcome::Verified(_) => {}
                other => panic!("{label}: independent proof check failed: {other:?}"),
            }
        }
        other => panic!("{label}: expected UNSAT (valid theorem), got {other:?}"),
    }
}

fn assert_falsifiable_sat(prop: BoolExpr, label: &str) {
    let neg = BoolExpr::logical_not(prop);
    let BitblastOutcome::Complete(art) = bitblast(&neg, BitblastLimits::default()) else {
        panic!("{label}: bitblast failed");
    };
    match solve(art.cnf(), SolverLimits::default()) {
        SolverOutcome::Sat { .. } => {}
        other => panic!("{label}: expected SAT (counterexample), got {other:?}"),
    }
}

#[test]
fn all_10_new_bitblast_ops_match_lean_v436_semantics_both_unsat_and_sat() {
    let x = BvExpr::input(sym(1), 4);
    let y = BvExpr::input(sym(2), 4);

    // 1. RotateLeft: rol(0b1011#4, 1) = 0b0111 = 7, and rol(rol(x, k), 4-k) = x
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(BvShiftOp::RotateLeft, bv_const(0b1011, 4), bv_const(1, 4)),
            bv_const(7, 4),
        ),
        "rol(1011,1)=7",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(
                BvShiftOp::RotateLeft,
                BvExpr::shift(BvShiftOp::RotateLeft, x.clone(), bv_const(1, 4)),
                bv_const(3, 4),
            ),
            x.clone(),
        ),
        "rol(rol(x,1),3)=x",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(BvShiftOp::RotateLeft, x.clone(), bv_const(1, 4)),
            x.clone(),
        ),
        "rol(x,1)=x is falsifiable",
    );

    // 2. RotateRight: ror(0b1011#4, 1) = 0b1101 = 13, and ror(rol(x, k), k) = x
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(BvShiftOp::RotateRight, bv_const(0b1011, 4), bv_const(1, 4)),
            bv_const(13, 4),
        ),
        "ror(1011,1)=13",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(
                BvShiftOp::RotateRight,
                BvExpr::shift(BvShiftOp::RotateLeft, x.clone(), y.clone()),
                y.clone(),
            ),
            x.clone(),
        ),
        "ror(rol(x,y),y)=x",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::shift(BvShiftOp::RotateRight, x.clone(), bv_const(2, 4)),
            bv_const(0, 4),
        ),
        "ror(x,2)=0 is falsifiable",
    );

    // 3 & 4. UnsignedDivision & UnsignedRemainder (Lean v4.36.0: x / 0 = 0, x % 0 = x, (x/y)*y + x%y = x!)
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(BvBinaryOp::UnsignedDivision, x.clone(), bv_const(0, 4)),
            bv_const(0, 4),
        ),
        "udiv(x,0)=0",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(BvBinaryOp::UnsignedRemainder, x.clone(), bv_const(0, 4)),
            x.clone(),
        ),
        "urem(x,0)=x",
    );
    // Universal Euclidean identity: (x / y) * y + (x % y) = x for ALL 4-bit x, y (even y = 0!)
    assert_valid_unsat(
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
        "udiv_mul_add_urem=x",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(BvBinaryOp::UnsignedDivision, x.clone(), y.clone()),
            bv_const(0, 4),
        ),
        "udiv(x,y)=0 is falsifiable",
    );

    // 5 & 6. SignedDivision & SignedRemainder (Lean v4.36.0: sdiv(x,0)=0, srem(x,0)=x,
    //        sdiv(-8,-1)=-8, srem(-8,-1)=0, sdiv(-7,2)=-3, srem(-7,2)=-1, (x.sdiv y)*y + x.srem y = x!)
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(
                BvBinaryOp::SignedDivision,
                bv_const_signed(-8, 4),
                bv_const_signed(-1, 4),
            ),
            bv_const_signed(-8, 4),
        ),
        "sdiv(-8,-1)=-8",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(
                BvBinaryOp::SignedRemainder,
                bv_const_signed(-8, 4),
                bv_const_signed(-1, 4),
            ),
            bv_const(0, 4),
        ),
        "srem(-8,-1)=0",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(
                BvBinaryOp::SignedDivision,
                bv_const_signed(-7, 4),
                bv_const(2, 4),
            ),
            bv_const_signed(-3, 4),
        ),
        "sdiv(-7,2)=-3",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(
                BvBinaryOp::SignedRemainder,
                bv_const_signed(-7, 4),
                bv_const(2, 4),
            ),
            bv_const_signed(-1, 4),
        ),
        "srem(-7,2)=-1",
    );
    assert_valid_unsat(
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
        "sdiv_mul_add_srem=x",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::binary(BvBinaryOp::SignedDivision, x.clone(), y.clone()),
            BvExpr::binary(BvBinaryOp::UnsignedDivision, x.clone(), y.clone()),
        ),
        "sdiv=udiv is falsifiable",
    );

    // 7 & 8. Concatenation & Extraction: extract(hi ++ lo) recovers hi & lo
    let hi = BvExpr::input(sym(3), 2);
    let lo = BvExpr::input(sym(4), 3);
    let cat = BvExpr::concat(hi.clone(), lo.clone());
    assert_valid_unsat(
        BoolExpr::compare(BvComparison::Equal, BvExpr::extract(cat.clone(), 0, 3), lo),
        "extract_lo(hi++lo)=lo",
    );
    assert_valid_unsat(
        BoolExpr::compare(BvComparison::Equal, BvExpr::extract(cat, 3, 2), hi),
        "extract_hi(hi++lo)=hi",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::concat(bv_const(0b11, 2), bv_const(0b010, 3)),
            bv_const(26, 5),
        ),
        "append(11,010)=26",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::extract(bv_const(0b1101, 4), 2, 4),
            bv_const(3, 4),
        ),
        "extractLsb'(2,4,1101)=3",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::extract(x.clone(), 0, 2),
            BvExpr::extract(x.clone(), 2, 2),
        ),
        "low2=high2 is falsifiable",
    );

    // 9 & 10. ZeroExtension & SignExtension
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::zero_extend(bv_const(0b1010, 4), 6),
            bv_const(10, 6),
        ),
        "setWidth(6, 1010)=10",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::sign_extend(bv_const(0b1010, 4), 6),
            bv_const(58, 6),
        ),
        "signExtend(6, 1010)=58",
    );
    assert_valid_unsat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::zero_extend(BvExpr::sign_extend(x.clone(), 6), 4),
            x.clone(),
        ),
        "truncate(signExtend(x,6),4)=x",
    );
    assert_falsifiable_sat(
        BoolExpr::compare(
            BvComparison::Equal,
            BvExpr::zero_extend(x.clone(), 6),
            BvExpr::sign_extend(x, 6),
        ),
        "zeroExtend=signExtend is falsifiable for negative x",
    );
}

fn lit(d: i64) -> Literal {
    Literal::from_dimacs(d).expect("valid literal")
}

fn cid(n: u64) -> ClauseId {
    ClauseId::new(n).expect("nonzero clause id")
}

fn cl(lits: &[i64]) -> Clause {
    Clause::new(lits.iter().copied().map(lit).collect()).expect("valid clause")
}

#[test]
fn rat_step_verification_accepts_valid_lrat_and_refuses_invalid_pivots_and_missing_witnesses() {
    // Formula over variables {1, 2, 3}:
    //   c1: ( 1 ∨  2)
    //   c2: ( 1 ∨ -2)
    //   c3: (-1 ∨  2)
    //   c4: (-1 ∨ -2)
    // Notice variable 3 does not appear negatively anywhere!
    // Actually let's test a REAL non-trivial RAT step where ~pivot DOES appear in a live clause:
    //   c1: ( 1 ∨  2)
    //   c2: (-1 ∨  2)
    //   c3: ( 1 ∨ -2)
    //   c4: (-1 ∨ -2)
    //   c5: (-3 ∨  1)   <-- contains ~pivot (-3)
    //   c6: (-3 ∨ -1)   <-- contains ~pivot (-3)
    // Step 7 (RAT on pivot +3): derive C = (+3) with:
    //   - witness for c5 (-3 ∨ 1): resolvent is (1). Under ¬(1) => x1=F; then c1=(1∨2) forces x2=T, c3=(1∨-2) conflicts! -> ants [1, 3]!
    //   - witness for c6 (-3 ∨ -1): resolvent is (-1). Under ¬(-1) => x1=T; then c2=(-1∨2) forces x2=T, c4=(-1∨-2) conflicts! -> ants [2, 4]!
    // Step 8 (RUP): derive (1) from [1, 3] ... actually let's derive empty clause using c5, c6, c7:
    //   Step 8 (RUP): derive (1) from [5, 7]
    //   Step 9 (RUP): derive () from [6, 7, 8]
    //   Step 10 (Conclude 9)
    // Note: C = (+3) is NOT RUP from {c1..c6} unless using c1..c4, wait: {c1..c4} is UNSAT,
    // so let's make {c1..c6} genuinely NON-RUP on (+3) by making {c1..c4} satisfiable EXCEPT via RAT!
    // Pure literal / blocked clause RAT example on satisfiable prefix before concluding:
    //   c1: ( 1 ∨  2)
    //   c2: (-1 ∨  2)
    //   c3: (-2 ∨  3)
    //   c4: (-2 ∨ -3)
    // Now add c5 = (-1 ∨ -3) via RAT? Even simpler:
    //   c1: ( 1 ∨  2)
    //   c2: (-1 ∨  2)
    //   c3: ( 2 ∨ -3)   <-- contains ~pivot (-3); resolvent of (+3) with c3 is (2), RUP via [1, 2]!
    //   c4: (-2)
    //   Step 5 (RAT on pivot +3, rup_ants = [], witnesses = [(c3, [1, 2])]): derives (+3)!
    //   Notice (+3) is NOT RUP from rup_ants=[] (empty!), so ONLY the RAT rule can verify Step 5!
    //   Step 6 (RUP on [1, 2, 4]): derives ()!
    //   Step 7 (Conclude 6).
    let cnf = Cnf::new(
        3,
        vec![
            InputClause::new(cid(1), cl(&[1, 2])),
            InputClause::new(cid(2), cl(&[-1, 2])),
            InputClause::new(cid(3), cl(&[2, -3])),
            InputClause::new(cid(4), cl(&[-2])),
        ],
        SchemaLimits::default(),
    )
    .expect("cnf");
    let cnf_bytes = cnf.to_canonical_bytes();

    // 1. Valid RAT proof MUST be Verified!
    let valid_proof = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: cl(&[3]),
                rule: ProofRule::rat(
                    lit(3),
                    vec![],
                    vec![RatResolutionWitness::new(cid(3), vec![cid(1), cid(2)])],
                ),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .expect("valid RAT proof encodes");
    let valid_bytes = valid_proof.to_canonical_bytes();
    let roundtrip = UnsatProof::from_canonical_bytes(&valid_bytes, &cnf, SchemaLimits::default())
        .expect("canonical RAT decode");
    assert_eq!(roundtrip, valid_proof);
    assert!(matches!(
        check_unsat_streams(
            &cnf_bytes[..],
            &valid_bytes[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Verified(_)
    ));

    // 2. Negative control A: pivot literal NOT in derived clause -> InvalidRatPivot!
    let bad_pivot_proof = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: cl(&[3]),
                rule: ProofRule::rat(lit(-3), vec![], vec![]),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .expect("bad pivot encodes");
    assert_eq!(
        check_unsat_streams(
            &cnf_bytes[..],
            &bad_pivot_proof.to_canonical_bytes()[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Refused(ProofRefusal::InvalidRatPivot { step: 5 })
    );

    // 3. Negative control B: missing witness for live clause c3 containing ~pivot -> MissingRatResolutionWitness!
    let missing_witness = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: cl(&[3]),
                rule: ProofRule::rat(lit(3), vec![], vec![]),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .expect("missing witness encodes");
    assert_eq!(
        check_unsat_streams(
            &cnf_bytes[..],
            &missing_witness.to_canonical_bytes()[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Refused(ProofRefusal::MissingRatResolutionWitness {
            step: 5,
            candidate: 3
        })
    );

    // 4. Negative control C: witness names a clause (c1) NOT containing ~pivot -> RatCandidateMissingNegatedPivot!
    let wrong_cand = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: cl(&[3]),
                rule: ProofRule::rat(
                    lit(3),
                    vec![],
                    vec![
                        RatResolutionWitness::new(cid(1), vec![cid(2)]),
                        RatResolutionWitness::new(cid(3), vec![cid(1), cid(2)]),
                    ],
                ),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .expect("wrong cand encodes");
    assert_eq!(
        check_unsat_streams(
            &cnf_bytes[..],
            &wrong_cand.to_canonical_bytes()[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Refused(ProofRefusal::RatCandidateMissingNegatedPivot {
            step: 5,
            candidate: 1
        })
    );

    // 5. Negative control D: witness antecedents do NOT derive conflict on resolvent -> RatResolventDidNotConflict!
    let weak_ants = UnsatProof::new(
        &cnf,
        vec![
            ProofStep::Derive {
                id: cid(5),
                clause: cl(&[3]),
                rule: ProofRule::rat(
                    lit(3),
                    vec![],
                    vec![RatResolutionWitness::new(cid(3), vec![cid(1)])], // missing c2!
                ),
            },
            ProofStep::Derive {
                id: cid(6),
                clause: cl(&[]),
                rule: ProofRule::rup(vec![cid(1), cid(2), cid(4)]),
            },
            ProofStep::Conclude {
                empty_clause: cid(6),
            },
        ],
        SchemaLimits::default(),
    )
    .expect("weak ants encodes");
    assert_eq!(
        check_unsat_streams(
            &cnf_bytes[..],
            &weak_ants.to_canonical_bytes()[..],
            ProofCheckLimits::default()
        ),
        ProofCheckOutcome::Refused(ProofRefusal::RatResolventDidNotConflict {
            step: 5,
            candidate: 3
        })
    );
}

#[test]
fn reify_and_bv_decide_expr_refuse_tampered_lrat_and_report_counterexamples() {
    let c = |s: &str| Expr::const_(Name::from_components(s.split('.')), vec![]);
    let app2 = |f: Expr, a: Expr, b: Expr| Expr::app(Expr::app(f, a), b);
    let app3 = |f: Expr, a: Expr, b: Expr, d: Expr| Expr::app(app2(f, a, b), d);
    let nat = |v: u64| Expr::lit(CoreLit::Nat(NatLit::from_u64(v)));

    // ∀ (a b : Bool), (!(a && b)) = (!a || !b)  (De Morgan tautology)
    let lhs = Expr::app(
        c("Bool.not"),
        app2(
            c("Bool.and"),
            Expr::bvar(1).unwrap(),
            Expr::bvar(0).unwrap(),
        ),
    );
    let rhs = app2(
        c("Bool.or"),
        Expr::app(c("Bool.not"), Expr::bvar(1).unwrap()),
        Expr::app(c("Bool.not"), Expr::bvar(0).unwrap()),
    );
    let body = app3(c("Eq"), c("Bool"), lhs, rhs);
    let de_morgan = Expr::forall_e(
        Name::from_components(["a"]),
        c("Bool"),
        Expr::forall_e(
            Name::from_components(["b"]),
            c("Bool"),
            body,
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    let reified = reify_lean_goal(&[], &de_morgan).expect("De Morgan reifies cleanly");
    assert_eq!(reified.inputs.len(), 2);
    assert!(reified.supports_direct_bool_cases_proof());

    // 1. Clean run verifies UNSAT receipt (in empty env, direct_proof is None because Bool.casesOn isn't seeded,
    //    and receipt proves independent LRAT verification succeeded!).
    let env = Environment::new();
    let ok_outcome = bv_decide_expr(
        &env,
        &[],
        Name::from_components(["test", "de_morgan"]),
        vec![],
        &de_morgan,
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BvDecideLimits::default(),
    );
    assert!(
        matches!(ok_outcome, BvDecideExprOutcome::Proved { .. }),
        "expected Proved for De Morgan, got {ok_outcome:?}"
    );

    // 2. FL-INV-06 Tampered LRAT certificate drill: flip a byte in proof_bytes before independent replay!
    let mut tamper = |bytes: &mut Vec<u8>| {
        if let Some(last) = bytes.last_mut() {
            *last ^= 0xFF;
        }
    };
    let tampered_outcome = bv_decide_expr_with_hook(
        &env,
        &[],
        Name::from_components(["test", "de_morgan_tampered"]),
        vec![],
        &de_morgan,
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BvDecideLimits::default(),
        Some(&mut tamper),
    );
    assert!(
        matches!(tampered_outcome, BvDecideExprOutcome::Refused(_)),
        "tampered LRAT stream MUST fail closed with Refused, got {tampered_outcome:?}"
    );

    // 3. Falsifiable BitVec goal: ∀ (x : BitVec 4), BitVec.rotateLeft 4 x 1 = x  -> Counterexample!
    let bv4 = Expr::app(c("BitVec"), nat(4));
    let rol_bad = Expr::forall_e(
        Name::from_components(["x"]),
        bv4.clone(),
        app3(
            c("Eq"),
            bv4,
            app3(
                c("BitVec.rotateLeft"),
                nat(4),
                Expr::bvar(0).unwrap(),
                nat(1),
            ),
            Expr::bvar(0).unwrap(),
        ),
        BinderInfo::Default,
    );
    let sat_outcome = bv_decide_expr(
        &env,
        &[],
        Name::from_components(["test", "rol_bad"]),
        vec![],
        &rol_bad,
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BvDecideLimits::default(),
    );
    match sat_outcome {
        BvDecideExprOutcome::Counterexample { formatted, .. } => {
            assert!(
                formatted.contains("x = "),
                "counterexample must name variable x: {formatted}"
            );
        }
        other => panic!("expected Counterexample for falsifiable rotateLeft, got {other:?}"),
    }
}
