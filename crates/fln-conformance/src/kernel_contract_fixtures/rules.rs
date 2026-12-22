//! All 88 `KERNEL_CONTRACT.md` judgment rules (`KR-100`..`KR-987`) in exact
//! contract order, each paired with a live executable **positive** fixture and
//! a discriminating **negative** (or typed `KernelInconclusive`) control.

#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::Level;
use fln_core::options::{DataValue, KVMap};
use fln_env::constants::{
    AxiomVal, ConstantInfo, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_kernel::{Declaration, InductiveBlock};

use super::builders::{
    app, app2, app3, app4, app5, app6, arrow, ax_info, base_axioms, block_to_infos, bool_block, bv,
    cst, cst2, cval, def_val, eq_app, eq_block, eq_refl_app, exact_quotient_rows, idxbox_block,
    lam, mutual_inductive_block, mylist_block, myor_block, mytree_nested_block, n, nat_block,
    nat_ops_axioms, nn, opaque_val, pi, polybox_block, prop, psigma_block, rtree_block,
    simple_struct_block, sort1, sort2, string_prelude, thm_val, unsafe_ax_info,
};
use super::{
    BudgetOverride, CheckTarget, ExpectedOutcome, FixtureSpec, RuleFixturePair,
    StateMachineScenario,
};

fn std_prelude(
    with_eq: bool,
    with_bool: bool,
    with_nat: bool,
    with_string: bool,
) -> Vec<ConstantInfo> {
    let mut out = base_axioms();
    if with_eq {
        out.extend(block_to_infos(&eq_block()));
    }
    if with_bool || with_nat {
        out.extend(block_to_infos(&bool_block()));
    }
    if with_nat {
        out.extend(block_to_infos(&nat_block()));
        out.extend(nat_ops_axioms());
    }
    if with_string {
        out.extend(string_prelude());
    }
    out
}

fn pair_prelude(with_eq: bool) -> Vec<ConstantInfo> {
    let mut out = std_prelude(with_eq, false, false, false);
    let pair = simple_struct_block(
        "Pair",
        "mk",
        sort1(),
        &[("fst", cst("A")), ("snd", cst("B"))],
        false,
    );
    out.extend(block_to_infos(&pair));
    out.push(ax_info(n("s"), vec![], cst("Pair")));
    out.push(ax_info(n("s2"), vec![], cst("Pair")));
    out
}

fn type_pair_prelude() -> Vec<ConstantInfo> {
    let mut out = base_axioms();
    let tpair = simple_struct_block(
        "TypePair",
        "mk",
        sort2(),
        &[("fst", sort1()), ("snd", sort1())],
        false,
    );
    out.extend(block_to_infos(&tpair));
    out
}

fn quot_full_prelude() -> Vec<ConstantInfo> {
    let mut out = std_prelude(true, false, false, false);
    for q in exact_quotient_rows() {
        out.push(ConstantInfo::Quot(q));
    }
    // h_resp : ∀ (x y : A), R x y → Eq.{1} B (f x) (f y)
    // Inside arrow(R x y, ...): x shifts from #1 to #2, y shifts from #0 to #1.
    let h_resp_ty = pi(
        "x",
        BinderInfo::Default,
        cst("A"),
        pi(
            "y",
            BinderInfo::Default,
            cst("A"),
            arrow(
                app2(cst("R"), bv(1), bv(0)),
                eq_app(
                    Level::one(),
                    cst("B"),
                    app(cst("f"), bv(2)),
                    app(cst("f"), bv(1)),
                ),
            ),
        ),
    );
    out.push(ax_info(n("h_resp"), vec![], h_resp_ty));
    out
}

fn nat_lit(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

fn str_lit(s: &str) -> Expr {
    Expr::lit(Literal::Str(s.to_string()))
}

fn deep_id_app(depth: usize) -> Expr {
    let id_a = lam("x", BinderInfo::Default, cst("A"), bv(0));
    let mut e = cst("a");
    for _ in 0..depth {
        e = app(id_a.clone(), e);
    }
    e
}

fn single_ok(prelude: Vec<ConstantInfo>, decl: Declaration) -> FixtureSpec {
    FixtureSpec {
        expected: ExpectedOutcome::Accept,
        target: CheckTarget::Single {
            prelude,
            decl,
            budget: None,
        },
        reference_lean_timeout_source: None,
        allow_checker_defer: false,
        allow_ref_skip_reason: None,
    }
}

fn single_reject(prelude: Vec<ConstantInfo>, decl: Declaration) -> FixtureSpec {
    FixtureSpec {
        expected: ExpectedOutcome::Reject,
        target: CheckTarget::Single {
            prelude,
            decl,
            budget: None,
        },
        reference_lean_timeout_source: None,
        allow_checker_defer: false,
        allow_ref_skip_reason: None,
    }
}

fn single_inconclusive(
    prelude: Vec<ConstantInfo>,
    decl: Declaration,
    budget: BudgetOverride,
    ref_timeout_source: &'static str,
) -> FixtureSpec {
    FixtureSpec {
        expected: ExpectedOutcome::Inconclusive,
        target: CheckTarget::Single {
            prelude,
            decl,
            budget: Some(budget),
        },
        reference_lean_timeout_source: Some(ref_timeout_source),
        allow_checker_defer: false,
        allow_ref_skip_reason: None,
    }
}

fn ind_spec(
    expected: ExpectedOutcome,
    prelude: Vec<ConstantInfo>,
    block: InductiveBlock,
    allow_checker_defer: bool,
    allow_ref_skip_reason: Option<&'static str>,
) -> FixtureSpec {
    FixtureSpec {
        expected,
        target: CheckTarget::Inductive { prelude, block },
        reference_lean_timeout_source: None,
        allow_checker_defer,
        allow_ref_skip_reason,
    }
}

/// Complete ordered catalog of all 88 `KERNEL_CONTRACT.md` rule fixture pairs.
pub fn all_rule_fixtures() -> Vec<RuleFixturePair> {
    let mut out = Vec::with_capacity(88);
    push_typing_rules(&mut out);
    push_whnf_rules(&mut out);
    push_defeq_rules(&mut out);
    push_resource_rules(&mut out);
    push_universe_rules(&mut out);
    push_inductive_rules(&mut out);
    push_elim_and_recursor_rules(&mut out);
    push_structure_and_quotient_rules(&mut out);
    push_admission_and_state_machine_rules(&mut out);
    out
}

fn push_typing_rules(out: &mut Vec<RuleFixturePair>) {
    // KR-100: closed terms & precondition (loose bvar rejected)
    out.push(RuleFixturePair {
        rule_id: "KR-100",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(
                    n("kr100_pos"),
                    vec![],
                    pi("X", BinderInfo::Default, sort1(), arrow(bv(0), bv(1))),
                ),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr100_neg"), vec![], bv(0)),
                is_unsafe: false,
            }),
        ),
    });

    // KR-101: bound variables unreachable outside binder telescope
    out.push(RuleFixturePair {
        rule_id: "KR-101",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr101_pos"),
                vec![],
                arrow(cst("A"), cst("A")),
                lam("x", BinderInfo::Default, cst("A"), bv(0)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr101_neg"),
                vec![],
                arrow(cst("A"), cst("A")),
                lam("x", BinderInfo::Default, cst("A"), bv(1)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-102: free variables (telescope-bound ok; stray unknown fvar rejected)
    out.push(RuleFixturePair {
        rule_id: "KR-102",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(
                    n("kr102_pos"),
                    vec![],
                    pi(
                        "X",
                        BinderInfo::Default,
                        sort1(),
                        pi("x", BinderInfo::Default, bv(0), bv(1)),
                    ),
                ),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr102_neg"), vec![], Expr::fvar(FVarId(n("stray_fvar")))),
                is_unsafe: false,
            }),
        ),
    });

    // KR-103: metavariables are rejected
    out.push(RuleFixturePair {
        rule_id: "KR-103",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr103_pos"), vec![], sort1()),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr103_neg"), vec![], Expr::mvar(MVarId(n("stray_mvar")))),
                is_unsafe: false,
            }),
        ),
    });

    // KR-104: Sort u : Sort (u+1) and KR-140 undeclared universe parameter rejection
    let u = n("u");
    let u_lvl = Level::param(u.clone());
    out.push(RuleFixturePair {
        rule_id: "KR-104",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr104_pos"),
                vec![u.clone()],
                Expr::sort(Level::succ(u_lvl.clone()).expect("u+1")),
                Expr::sort(u_lvl.clone()),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                // Undeclared universe parameter `u` in empty level_params (KR-104 / KR-140)
                base: cval(n("kr104_neg"), vec![], Expr::sort(u_lvl)),
                is_unsafe: false,
            }),
        ),
    });

    // KR-105: Constants (level-arity match vs mismatch)
    let v = n("v");
    let u_lvl = Level::param(u.clone());
    let v_lvl = Level::param(v.clone());
    out.push(RuleFixturePair {
        rule_id: "KR-105",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr105_pos"),
                vec![u.clone()],
                Expr::sort(Level::succ(u_lvl.clone()).expect("u+1")),
                Expr::const_(n("Poly"), vec![u_lvl.clone()]),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr105_neg"),
                vec![u.clone(), v],
                Expr::sort(Level::succ(u_lvl.clone()).expect("u+1")),
                Expr::const_(n("Poly"), vec![u_lvl, v_lvl]),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-106: Application (well-typed vs domain mismatch)
    out.push(RuleFixturePair {
        rule_id: "KR-106",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr106_pos"),
                vec![],
                cst("B"),
                app(cst("f"), cst("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr106_neg"),
                vec![],
                cst("B"),
                app(cst("f"), cst("b")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-107: Lambda (sort domain ok; non-sort domain rejected)
    out.push(RuleFixturePair {
        rule_id: "KR-107",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr107_pos"),
                vec![],
                pi("X", BinderInfo::Default, sort1(), arrow(bv(0), bv(1))),
                lam(
                    "X",
                    BinderInfo::Default,
                    sort1(),
                    lam("x", BinderInfo::Default, bv(0), bv(0)),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr107_neg"),
                vec![],
                arrow(cst("A"), cst("A")),
                lam("x", BinderInfo::Default, cst("a"), bv(0)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-108: Dependent function types — imax rule (Prop impredicativity vs Type non-impredicative)
    out.push(RuleFixturePair {
        rule_id: "KR-108",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr108_pos"),
                vec![],
                prop(),
                pi("X", BinderInfo::Default, prop(), arrow(bv(0), bv(1))),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr108_neg"),
                vec![],
                prop(),
                pi("X", BinderInfo::Default, prop(), sort1()),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-109: Let (matching value type vs mismatching value type)
    out.push(RuleFixturePair {
        rule_id: "KR-109",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr109_pos"),
                vec![],
                cst("A"),
                Expr::let_e(n("x"), cst("A"), cst("a"), bv(0), false),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr109_neg"),
                vec![],
                cst("A"),
                Expr::let_e(n("x"), cst("A"), cst("b"), bv(0), false),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-110: Literals (Nat/String literal typing vs wrong type)
    out.push(RuleFixturePair {
        rule_id: "KR-110",
        family: "typing",
        positive: single_ok(
            std_prelude(false, false, true, true),
            Declaration::Defn(def_val(
                n("kr110_pos"),
                vec![],
                cst("Nat"),
                nat_lit(42),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(false, false, true, true),
            Declaration::Defn(def_val(
                n("kr110_neg"),
                vec![],
                cst("String"),
                nat_lit(42),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-111: Metadata is transparent
    let mut kv = KVMap::new();
    kv.insert(n("tag"), DataValue::OfNat(1));
    out.push(RuleFixturePair {
        rule_id: "KR-111",
        family: "typing",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr111_pos"),
                vec![],
                cst("A"),
                Expr::mdata(kv.clone(), cst("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr111_neg"),
                vec![],
                cst("A"),
                Expr::mdata(kv, cst("b")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-112: Projections (valid field 0 vs out-of-range field 2)
    out.push(RuleFixturePair {
        rule_id: "KR-112",
        family: "typing",
        positive: single_ok(
            pair_prelude(false),
            Declaration::Defn(def_val(
                n("kr112_pos"),
                vec![],
                cst("A"),
                Expr::proj(n("Pair"), 0, cst("s")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            pair_prelude(false),
            Declaration::Defn(def_val(
                n("kr112_neg"),
                vec![],
                cst("A"),
                Expr::proj(n("Pair"), 2, cst("s")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });
}

fn push_whnf_rules(out: &mut Vec<RuleFixturePair>) {
    // KR-200: The whnf strategy (delta unfolds regular def; wrong body rejects)
    let mut p200 = base_axioms();
    p200.push(ConstantInfo::Defn(def_val(
        n("AliasA"),
        vec![],
        sort1(),
        cst("A"),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(RuleFixturePair {
        rule_id: "KR-200",
        family: "whnf",
        positive: single_ok(
            p200.clone(),
            Declaration::Defn(def_val(
                n("kr200_pos"),
                vec![],
                cst("AliasA"),
                cst("a"),
                2,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p200,
            Declaration::Defn(def_val(
                n("kr200_neg"),
                vec![],
                cst("AliasA"),
                cst("b"),
                2,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-201: whnf-core performs no delta (opaque never delta-unfolds; mdata strips cleanly)
    let mut p201 = base_axioms();
    p201.push(ConstantInfo::Opaque(opaque_val(
        n("OpaqueA"),
        vec![],
        sort1(),
        cst("A"),
        false,
    )));
    p201.push(ax_info(n("oa"), vec![], cst("OpaqueA")));
    let mut kv = KVMap::new();
    kv.insert(n("k"), DataValue::OfBool(true));
    out.push(RuleFixturePair {
        rule_id: "KR-201",
        family: "whnf",
        positive: single_ok(
            p201.clone(),
            Declaration::Defn(def_val(
                n("kr201_pos"),
                vec![],
                cst("OpaqueA"),
                Expr::mdata(kv, cst("oa")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Single {
                prelude: p201,
                decl: Declaration::Defn(def_val(
                    n("kr201_neg"),
                    vec![],
                    cst("OpaqueA"),
                    cst("a"),
                    1,
                    DefinitionSafety::Safe,
                )),
                budget: None,
            },
            reference_lean_timeout_source: None,
            // OpaqueA vs A is actively rejected by K1, fln check-olean, and Reference
            // leanchecker; fln-checker conservatively defers opaque-constant heads
            // (never falsely accepts).
            allow_checker_defer: true,
            allow_ref_skip_reason: None,
        },
    });

    // KR-202: Beta (multi-argument batch beta reduction)
    let beta_ty = app2(
        lam(
            "X",
            BinderInfo::Default,
            sort1(),
            lam("Y", BinderInfo::Default, sort1(), bv(1)),
        ),
        cst("A"),
        cst("B"),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-202",
        family: "whnf",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr202_pos"),
                vec![],
                beta_ty.clone(),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr202_neg"),
                vec![],
                beta_ty,
                cst("b"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-203: Zeta — let and let-bound fvars
    let zeta_ty = Expr::let_e(n("T"), sort1(), cst("A"), bv(0), false);
    out.push(RuleFixturePair {
        rule_id: "KR-203",
        family: "whnf",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr203_pos"),
                vec![],
                zeta_ty.clone(),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr203_neg"),
                vec![],
                zeta_ty,
                cst("b"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-204: Projection reduction `(TypePair.mk A B).0 ⟶ A`
    let proj_ty = Expr::proj(
        n("TypePair"),
        0,
        app2(cst2("TypePair", "mk"), cst("A"), cst("B")),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-204",
        family: "whnf",
        positive: single_ok(
            type_pair_prelude(),
            Declaration::Defn(def_val(
                n("kr204_pos"),
                vec![],
                proj_ty.clone(),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            type_pair_prelude(),
            Declaration::Defn(def_val(
                n("kr204_neg"),
                vec![],
                proj_ty,
                cst("b"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-205: Recursor dispatch `Bool.rec.{2} (fun _ => Type) B A Bool.true ⟶ A`
    let rec_ty = app4(
        Expr::const_(
            nn("Bool", "rec"),
            vec![Level::succ(Level::one()).expect("2")],
        ),
        lam("_", BinderInfo::Default, cst("Bool"), sort1()),
        cst("B"),
        cst("A"),
        cst2("Bool", "true"),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-205",
        family: "whnf",
        positive: single_ok(
            std_prelude(false, true, false, false),
            Declaration::Defn(def_val(
                n("kr205_pos"),
                vec![],
                rec_ty.clone(),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(false, true, false, false),
            Declaration::Defn(def_val(
                n("kr205_neg"),
                vec![],
                rec_ty,
                cst("b"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });
}

fn push_defeq_rules(out: &mut Vec<RuleFixturePair>) {
    let one = Level::one();
    let two = Level::succ(Level::one()).expect("2");

    // KR-300: Resource hook and quick equality
    out.push(RuleFixturePair {
        rule_id: "KR-300",
        family: "defeq",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr300_pos"),
                vec![],
                cst("A"),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr300_neg"),
                vec![],
                cst("B"),
                cst("a"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-301: Quick structural/hash equality (literals)
    out.push(RuleFixturePair {
        rule_id: "KR-301",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr301_pos"),
                vec![],
                eq_app(one.clone(), cst("Nat"), nat_lit(7), nat_lit(7)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(7)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr301_neg"),
                vec![],
                eq_app(one.clone(), cst("Nat"), nat_lit(7), nat_lit(8)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(7)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-302: Binder congruence (alpha-eq passes; distinct domain rejects)
    let pi_x = pi("x", BinderInfo::Default, cst("A"), cst("B"));
    let pi_y = pi("y", BinderInfo::Default, cst("A"), cst("B"));
    let pi_bad = pi("x", BinderInfo::Default, cst("B"), cst("B"));
    out.push(RuleFixturePair {
        rule_id: "KR-302",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr302_pos"),
                vec![],
                eq_app(two.clone(), sort1(), pi_x.clone(), pi_y),
                eq_refl_app(two.clone(), sort1(), pi_x.clone()),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr302_neg"),
                vec![],
                eq_app(two.clone(), sort1(), pi_x.clone(), pi_bad),
                eq_refl_app(two.clone(), sort1(), pi_x),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-303: Level equality on Sorts
    let u = n("u");
    let u_lvl = Level::param(u.clone());
    let u1 = Level::succ(u_lvl.clone()).expect("u+1");
    let u2 = Level::succ(u1.clone()).expect("u+2");
    let u3 = Level::succ(u2.clone()).expect("u+3");
    let max_u_0_p1 =
        Level::succ(Level::max(u_lvl.clone(), Level::zero()).expect("max")).expect("max+1");
    out.push(RuleFixturePair {
        rule_id: "KR-303",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr303_pos"),
                vec![u.clone()],
                eq_app(
                    u3.clone(),
                    Expr::sort(u2.clone()),
                    Expr::sort(max_u_0_p1),
                    Expr::sort(u1.clone()),
                ),
                eq_refl_app(u3.clone(), Expr::sort(u2.clone()), Expr::sort(u1.clone())),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr303_neg"),
                vec![u.clone()],
                eq_app(
                    u3.clone(),
                    Expr::sort(u2.clone()),
                    Expr::sort(u1),
                    Expr::sort(one.clone()),
                ),
                eq_refl_app(u3, Expr::sort(u2), Expr::sort(one.clone())),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-304: The decide shortcut (`Nat.beq 12 12 = Bool.true` vs `Nat.beq 12 13 = Bool.true`)
    out.push(RuleFixturePair {
        rule_id: "KR-304",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, true, true, false),
            Declaration::Defn(def_val(
                n("kr304_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Bool"),
                    app2(cst2("Nat", "beq"), nat_lit(12), nat_lit(12)),
                    cst2("Bool", "true"),
                ),
                eq_refl_app(one.clone(), cst("Bool"), cst2("Bool", "true")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, true, true, false),
            Declaration::Defn(def_val(
                n("kr304_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Bool"),
                    app2(cst2("Nat", "beq"), nat_lit(12), nat_lit(13)),
                    cst2("Bool", "true"),
                ),
                eq_refl_app(one.clone(), cst("Bool"), cst2("Bool", "true")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-305: Cheap normalization, projections deferred (stuck projection congruence)
    let id_pair = lam("x", BinderInfo::Default, cst("Pair"), bv(0));
    out.push(RuleFixturePair {
        rule_id: "KR-305",
        family: "defeq",
        positive: single_ok(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr305_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("A"),
                    Expr::proj(n("Pair"), 0, cst("s")),
                    Expr::proj(n("Pair"), 0, app(id_pair, cst("s"))),
                ),
                eq_refl_app(one.clone(), cst("A"), Expr::proj(n("Pair"), 0, cst("s"))),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr305_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("A"),
                    Expr::proj(n("Pair"), 0, app2(cst2("Pair", "mk"), cst("a"), cst("b"))),
                    cst("a2"),
                ),
                eq_refl_app(one.clone(), cst("A"), cst("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-306: Definitional proof irrelevance in Prop (never in Type)
    out.push(RuleFixturePair {
        rule_id: "KR-306",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Thm(thm_val(
                n("kr306_pos"),
                vec![],
                eq_app(Level::zero(), cst("P"), cst("p1"), cst("p2")),
                eq_refl_app(Level::zero(), cst("P"), cst("p1")),
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Thm(thm_val(
                n("kr306_neg"),
                vec![],
                eq_app(one.clone(), cst("A"), cst("a"), cst("a2")),
                eq_refl_app(one.clone(), cst("A"), cst("a")),
            )),
        ),
    });

    // KR-307: The lazy-delta ladder
    let mut p307 = std_prelude(true, false, false, false);
    p307.push(ConstantInfo::Defn(def_val(
        n("D1"),
        vec![],
        sort1(),
        cst("A"),
        1,
        DefinitionSafety::Safe,
    )));
    p307.push(ConstantInfo::Defn(def_val(
        n("D2"),
        vec![],
        sort1(),
        cst("D1"),
        2,
        DefinitionSafety::Safe,
    )));
    out.push(RuleFixturePair {
        rule_id: "KR-307",
        family: "defeq",
        positive: single_ok(
            p307.clone(),
            Declaration::Defn(def_val(
                n("kr307_pos"),
                vec![],
                eq_app(two.clone(), sort1(), cst("D2"), cst("A")),
                eq_refl_app(two.clone(), sort1(), cst("A")),
                3,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p307,
            Declaration::Defn(def_val(
                n("kr307_neg"),
                vec![],
                eq_app(two.clone(), sort1(), cst("D2"), cst("B")),
                eq_refl_app(two.clone(), sort1(), cst("B")),
                3,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-308: Nat successor offsets (`Nat.succ (Nat.succ 1000) = 1002`)
    let succ2 = app(cst2("Nat", "succ"), app(cst2("Nat", "succ"), nat_lit(1000)));
    out.push(RuleFixturePair {
        rule_id: "KR-308",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr308_pos"),
                vec![],
                eq_app(one.clone(), cst("Nat"), succ2.clone(), nat_lit(1002)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(1002)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr308_neg"),
                vec![],
                eq_app(one.clone(), cst("Nat"), succ2, nat_lit(1003)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(1003)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-309: Delta ordering by definitional height + same-head congruence
    let mut p309 = std_prelude(true, false, true, false);
    p309.push(ConstantInfo::Defn(def_val(
        n("LowN"),
        vec![],
        cst("Nat"),
        nat_lit(3),
        1,
        DefinitionSafety::Safe,
    )));
    p309.push(ConstantInfo::Defn(def_val(
        n("HighN"),
        vec![],
        cst("Nat"),
        cst("LowN"),
        5,
        DefinitionSafety::Safe,
    )));
    p309.push(ConstantInfo::Defn(def_val(
        n("WrapN"),
        vec![],
        arrow(cst("Nat"), cst("Nat")),
        lam("x", BinderInfo::Default, cst("Nat"), bv(0)),
        2,
        DefinitionSafety::Safe,
    )));
    out.push(RuleFixturePair {
        rule_id: "KR-309",
        family: "defeq",
        positive: single_ok(
            p309.clone(),
            Declaration::Defn(def_val(
                n("kr309_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Nat"),
                    app(cst("WrapN"), cst("HighN")),
                    app(cst("WrapN"), nat_lit(3)),
                ),
                eq_refl_app(one.clone(), cst("Nat"), app(cst("WrapN"), nat_lit(3))),
                6,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p309,
            Declaration::Defn(def_val(
                n("kr309_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Nat"),
                    app(cst("WrapN"), cst("HighN")),
                    nat_lit(4),
                ),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(4)),
                6,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-310: Post-delta syntactic closure (same constant with equivalent vs distinct levels)
    let v = n("v");
    let v_lvl = Level::param(v.clone());
    let u_succ = Level::succ(u_lvl.clone()).expect("u+1");
    let u_succ2 = Level::succ(u_succ.clone()).expect("u+2");
    let max_uv_succ =
        Level::succ(Level::max(u_lvl.clone(), v_lvl.clone()).expect("max")).expect("max+1");
    let max_uv_succ2 = Level::succ(max_uv_succ.clone()).expect("max+2");
    out.push(RuleFixturePair {
        rule_id: "KR-310",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr310_pos"),
                vec![u.clone()],
                eq_app(
                    u_succ2.clone(),
                    Expr::sort(u_succ.clone()),
                    Expr::const_(
                        n("Poly"),
                        vec![Level::max(u_lvl.clone(), Level::zero()).expect("max")],
                    ),
                    Expr::const_(n("Poly"), vec![u_lvl.clone()]),
                ),
                eq_refl_app(
                    u_succ2,
                    Expr::sort(u_succ),
                    Expr::const_(n("Poly"), vec![u_lvl.clone()]),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr310_neg"),
                vec![u.clone(), v],
                eq_app(
                    max_uv_succ2.clone(),
                    Expr::sort(max_uv_succ.clone()),
                    Expr::const_(n("Poly"), vec![u_lvl.clone()]),
                    Expr::const_(n("Poly"), vec![v_lvl]),
                ),
                eq_refl_app(
                    max_uv_succ2,
                    Expr::sort(max_uv_succ),
                    Expr::const_(n("Poly"), vec![u_lvl]),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-311: Application congruence
    let id_a = lam("x", BinderInfo::Default, cst("A"), bv(0));
    out.push(RuleFixturePair {
        rule_id: "KR-311",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr311_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    app(cst("f"), app(id_a, cst("a"))),
                    app(cst("f"), cst("a")),
                ),
                eq_refl_app(one.clone(), cst("B"), app(cst("f"), cst("a"))),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr311_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    app(cst("f"), cst("a")),
                    app(cst("f"), cst("a2")),
                ),
                eq_refl_app(one.clone(), cst("B"), app(cst("f"), cst("a"))),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-312: Function eta (`fun x => f x ≟ f` vs `fun _ => b ≟ g`)
    out.push(RuleFixturePair {
        rule_id: "KR-312",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr312_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    arrow(cst("A"), cst("B")),
                    lam("x", BinderInfo::Default, cst("A"), app(cst("f"), bv(0))),
                    cst("f"),
                ),
                eq_refl_app(one.clone(), arrow(cst("A"), cst("B")), cst("f")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Single {
                prelude: std_prelude(true, false, false, false),
                decl: Declaration::Defn(def_val(
                    n("kr312_neg"),
                    vec![],
                    eq_app(
                        one.clone(),
                        arrow(cst("A"), cst("B")),
                        lam("_", BinderInfo::Default, cst("A"), cst("b")),
                        lam("_", BinderInfo::Default, cst("A"), cst("b2")),
                    ),
                    eq_refl_app(
                        one.clone(),
                        arrow(cst("A"), cst("B")),
                        lam("_", BinderInfo::Default, cst("A"), cst("b2")),
                    ),
                    1,
                    DefinitionSafety::Safe,
                )),
                budget: None,
            },
            reference_lean_timeout_source: None,
            // Lambda-vs-lambda inequality inside Eq is actively rejected by K1,
            // fln check-olean, and Reference leanchecker; fln-checker conservatively
            // defers Eq of two lambdas (never falsely accepts).
            allow_checker_defer: true,
            allow_ref_skip_reason: None,
        },
    });

    // KR-313: Nat literal acceleration (exact op set; pin has NO Nat.blt acceleration)
    let expr_74 = app2(
        cst2("Nat", "add"),
        app2(cst2("Nat", "mul"), nat_lit(6), nat_lit(7)),
        app2(cst2("Nat", "pow"), nat_lit(2), nat_lit(5)),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-313",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, true, true, false),
            Declaration::Defn(def_val(
                n("kr313_pos"),
                vec![],
                eq_app(one.clone(), cst("Nat"), expr_74, nat_lit(74)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(74)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, true, true, false),
            Declaration::Defn(def_val(
                n("kr313_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Nat"),
                    app2(cst2("Nat", "add"), nat_lit(6), nat_lit(7)),
                    nat_lit(14),
                ),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(14)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-314: String literal rules (`"a" ≟ String.ofList [Char.ofNat 97]` vs `"a" ≟ "b"`)
    let of_list_a = app(
        cst2("String", "ofList"),
        app3(
            Expr::const_(nn("List", "cons"), vec![Level::zero()]),
            cst("Char"),
            app(cst2("Char", "ofNat"), nat_lit(97)),
            app(
                Expr::const_(nn("List", "nil"), vec![Level::zero()]),
                cst("Char"),
            ),
        ),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-314",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, true, true),
            Declaration::Defn(def_val(
                n("kr314_pos"),
                vec![],
                eq_app(one.clone(), cst("String"), str_lit("a"), of_list_a),
                eq_refl_app(one.clone(), cst("String"), str_lit("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, true, true),
            Declaration::Defn(def_val(
                n("kr314_neg"),
                vec![],
                eq_app(one.clone(), cst("String"), str_lit("a"), str_lit("b")),
                eq_refl_app(one.clone(), cst("String"), str_lit("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-315: Unit-like eta (0-field 1-ctor structure vs 2-ctor non-unit inductive)
    let mut p315 = std_prelude(true, true, false, false);
    p315.extend(block_to_infos(&simple_struct_block(
        "MyUnit",
        "mk",
        sort1(),
        &[],
        false,
    )));
    p315.push(ax_info(n("u1"), vec![], cst("MyUnit")));
    p315.push(ax_info(n("u2"), vec![], cst("MyUnit")));
    out.push(RuleFixturePair {
        rule_id: "KR-315",
        family: "defeq",
        positive: single_ok(
            p315.clone(),
            Declaration::Defn(def_val(
                n("kr315_pos"),
                vec![],
                eq_app(one.clone(), cst("MyUnit"), cst("u1"), cst("u2")),
                eq_refl_app(one.clone(), cst("MyUnit"), cst("u1")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p315,
            Declaration::Defn(def_val(
                n("kr315_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Bool"),
                    cst2("Bool", "false"),
                    cst2("Bool", "true"),
                ),
                eq_refl_app(one.clone(), cst("Bool"), cst2("Bool", "false")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-316: Iota — recursor computation on Nat.rec with IH
    let nat_iota = app4(
        Expr::const_(nn("Nat", "rec"), vec![one.clone()]),
        lam("_", BinderInfo::Default, cst("Nat"), cst("Nat")),
        nat_lit(10),
        lam(
            "_",
            BinderInfo::Default,
            cst("Nat"),
            lam(
                "ih",
                BinderInfo::Default,
                cst("Nat"),
                app(cst2("Nat", "succ"), bv(0)),
            ),
        ),
        nat_lit(2),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-316",
        family: "defeq",
        positive: single_ok(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr316_pos"),
                vec![],
                eq_app(one.clone(), cst("Nat"), nat_iota.clone(), nat_lit(12)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(12)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr316_neg"),
                vec![],
                eq_app(one.clone(), cst("Nat"), nat_iota, nat_lit(11)),
                eq_refl_app(one.clone(), cst("Nat"), nat_lit(11)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-317: K-like reduction (opaque h : Eq A a a reduces Eq.rec; mismatched Eq A a a2 refuses)
    let mut p317 = std_prelude(true, false, false, false);
    p317.push(ax_info(
        n("h_eq_aa"),
        vec![],
        eq_app(one.clone(), cst("A"), cst("a"), cst("a")),
    ));
    p317.push(ax_info(
        n("h_eq_aa2"),
        vec![],
        eq_app(one.clone(), cst("A"), cst("a"), cst("a2")),
    ));
    let k_motive = lam(
        "x",
        BinderInfo::Default,
        cst("A"),
        lam(
            "_h",
            BinderInfo::Default,
            eq_app(one.clone(), cst("A"), cst("a"), bv(0)),
            cst("A"),
        ),
    );
    let k_red_ok = app6(
        Expr::const_(nn("Eq", "rec"), vec![one.clone(), one.clone()]),
        cst("A"),
        cst("a"),
        k_motive.clone(),
        cst("a"),
        cst("a"),
        cst("h_eq_aa"),
    );
    let k_red_bad = app6(
        Expr::const_(nn("Eq", "rec"), vec![one.clone(), one.clone()]),
        cst("A"),
        cst("a"),
        k_motive,
        cst("a"),
        cst("a2"),
        cst("h_eq_aa2"),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-317",
        family: "defeq",
        positive: single_ok(
            p317.clone(),
            Declaration::Defn(def_val(
                n("kr317_pos"),
                vec![],
                eq_app(one.clone(), cst("A"), k_red_ok, cst("a")),
                eq_refl_app(one.clone(), cst("A"), cst("a")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Single {
                prelude: p317,
                decl: Declaration::Defn(def_val(
                    n("kr317_neg"),
                    vec![],
                    eq_app(one.clone(), cst("A"), k_red_bad, cst("a")),
                    eq_refl_app(one.clone(), cst("A"), cst("a")),
                    1,
                    DefinitionSafety::Safe,
                )),
                budget: None,
            },
            reference_lean_timeout_source: None,
            // Stuck Eq.rec with mismatched index is actively rejected by K1 and
            // Reference leanchecker; fln-checker conservatively defers stuck recursors
            // (never falsely accepts).
            allow_checker_defer: true,
            allow_ref_skip_reason: None,
        },
    });

    // KR-318: Native reduction hooks removed from C++ kernel at v4.36.0 — native evaluation
    // is axiom-backed (`Lean.ofReduceBool`), never kernel-reduced in WHNF.
    let mut p318 = std_prelude(true, true, false, false);
    p318.push(ax_info(
        nn("Lean", "reduceBool"),
        vec![],
        arrow(cst("Bool"), cst("Bool")),
    ));
    p318.push(ax_info(
        nn("Lean", "ofReduceBool"),
        vec![],
        pi(
            "a",
            BinderInfo::Default,
            cst("Bool"),
            pi(
                "b",
                BinderInfo::Default,
                cst("Bool"),
                arrow(
                    eq_app(
                        one.clone(),
                        cst("Bool"),
                        app(cst2("Lean", "reduceBool"), bv(1)),
                        bv(0),
                    ),
                    // Inside arrow: a shifts #1 -> #2, b shifts #0 -> #1.
                    eq_app(one.clone(), cst("Bool"), bv(2), bv(1)),
                ),
            ),
        ),
    ));
    p318.push(ax_info(
        n("native_witness_ax"),
        vec![],
        eq_app(
            one.clone(),
            cst("Bool"),
            app(cst2("Lean", "reduceBool"), cst2("Bool", "true")),
            cst2("Bool", "true"),
        ),
    ));
    out.push(RuleFixturePair {
        rule_id: "KR-318",
        family: "defeq",
        positive: single_ok(
            p318.clone(),
            Declaration::Thm(thm_val(
                n("kr318_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("Bool"),
                    cst2("Bool", "true"),
                    cst2("Bool", "true"),
                ),
                app3(
                    cst2("Lean", "ofReduceBool"),
                    cst2("Bool", "true"),
                    cst2("Bool", "true"),
                    cst("native_witness_ax"),
                ),
            )),
        ),
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Single {
                prelude: p318,
                decl: Declaration::Thm(thm_val(
                    n("kr318_neg"),
                    vec![],
                    // Without the axiom, `Lean.reduceBool Bool.true` does NOT reduce in kernel v4.36.0!
                    eq_app(
                        one.clone(),
                        cst("Bool"),
                        app(cst2("Lean", "reduceBool"), cst2("Bool", "true")),
                        cst2("Bool", "true"),
                    ),
                    eq_refl_app(one, cst("Bool"), cst2("Bool", "true")),
                )),
                budget: None,
            },
            reference_lean_timeout_source: None,
            // Stuck axiom application `Lean.reduceBool Bool.true` vs `Bool.true` is
            // actively rejected by K1 and Reference leanchecker; fln-checker
            // conservatively defers stuck axiom heads (never falsely accepts).
            allow_checker_defer: true,
            allow_ref_skip_reason: None,
        },
    });
}

fn push_resource_rules(out: &mut Vec<RuleFixturePair>) {
    const REF_HEARTBEAT_SRC: &str = "\
set_option maxHeartbeats 1 in
def spin : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | n + 1 => go n + go n
  go 16
";
    // KR-400: Inference hook (sufficient budget accepts; tiny step budget -> KernelInconclusive)
    let deep_term = deep_id_app(24);
    out.push(RuleFixturePair {
        rule_id: "KR-400",
        family: "resource",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr400_pos"),
                vec![],
                cst("A"),
                deep_term.clone(),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_inconclusive(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr400_neg"),
                vec![],
                cst("A"),
                deep_term,
                1,
                DefinitionSafety::Safe,
            )),
            BudgetOverride {
                steps: Some(2),
                depth: None,
            },
            REF_HEARTBEAT_SRC,
        ),
    });

    // KR-401: Normalization hook (WHNF step budget -> KernelInconclusive)
    let mut p401 = std_prelude(true, false, true, false);
    p401.push(ConstantInfo::Defn(def_val(
        n("Step1"),
        vec![],
        cst("Nat"),
        app4(
            Expr::const_(nn("Nat", "rec"), vec![Level::one()]),
            lam("_", BinderInfo::Default, cst("Nat"), cst("Nat")),
            nat_lit(0),
            lam(
                "_",
                BinderInfo::Default,
                cst("Nat"),
                lam(
                    "ih",
                    BinderInfo::Default,
                    cst("Nat"),
                    app(cst2("Nat", "succ"), bv(0)),
                ),
            ),
            nat_lit(10),
        ),
        1,
        DefinitionSafety::Safe,
    )));
    let kr401_decl = Declaration::Defn(def_val(
        n("kr401_term"),
        vec![],
        eq_app(Level::one(), cst("Nat"), cst("Step1"), nat_lit(10)),
        eq_refl_app(Level::one(), cst("Nat"), nat_lit(10)),
        2,
        DefinitionSafety::Safe,
    ));
    out.push(RuleFixturePair {
        rule_id: "KR-401",
        family: "resource",
        positive: single_ok(p401.clone(), kr401_decl.clone()),
        negative: single_inconclusive(
            p401,
            kr401_decl,
            BudgetOverride {
                steps: Some(4),
                depth: None,
            },
            REF_HEARTBEAT_SRC,
        ),
    });

    // KR-402: Defeq hook (defeq step budget -> KernelInconclusive)
    let mut p402 = std_prelude(true, false, false, false);
    p402.push(ConstantInfo::Defn(def_val(
        n("Chain0"),
        vec![],
        sort1(),
        cst("A"),
        1,
        DefinitionSafety::Safe,
    )));
    for i in 1..=8u32 {
        p402.push(ConstantInfo::Defn(def_val(
            n(&format!("Chain{i}")),
            vec![],
            sort1(),
            cst(&format!("Chain{}", i - 1)),
            i + 1,
            DefinitionSafety::Safe,
        )));
    }
    let kr402_decl = Declaration::Defn(def_val(
        n("kr402_term"),
        vec![],
        eq_app(
            Level::succ(Level::one()).expect("2"),
            sort1(),
            cst("Chain8"),
            cst("A"),
        ),
        eq_refl_app(Level::succ(Level::one()).expect("2"), sort1(), cst("A")),
        10,
        DefinitionSafety::Safe,
    ));
    out.push(RuleFixturePair {
        rule_id: "KR-402",
        family: "resource",
        positive: single_ok(p402.clone(), kr402_decl.clone()),
        negative: single_inconclusive(
            p402,
            kr402_decl,
            BudgetOverride {
                steps: Some(5),
                depth: None,
            },
            REF_HEARTBEAT_SRC,
        ),
    });

    // KR-403: The counter mechanism (recursion depth exhaustion -> KernelInconclusive)
    let nested = deep_id_app(16);
    out.push(RuleFixturePair {
        rule_id: "KR-403",
        family: "resource",
        positive: single_ok(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr403_pos"),
                vec![],
                cst("A"),
                nested.clone(),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_inconclusive(
            base_axioms(),
            Declaration::Defn(def_val(
                n("kr403_neg"),
                vec![],
                cst("A"),
                nested,
                1,
                DefinitionSafety::Safe,
            )),
            BudgetOverride {
                steps: None,
                depth: Some(2),
            },
            REF_HEARTBEAT_SRC,
        ),
    });

    // KR-404: Diagnostics are never limits (observe_unfolds never flips Accept or Reject)
    let mut p404 = base_axioms();
    p404.push(ConstantInfo::Defn(def_val(
        n("ObsAlias"),
        vec![],
        sort1(),
        cst("A"),
        1,
        DefinitionSafety::Safe,
    )));
    out.push(RuleFixturePair {
        rule_id: "KR-404",
        family: "resource",
        positive: FixtureSpec {
            expected: ExpectedOutcome::Accept,
            target: CheckTarget::DiagnosticsParity {
                prelude: p404.clone(),
                decl: Declaration::Defn(def_val(
                    n("kr404_pos"),
                    vec![],
                    cst("ObsAlias"),
                    cst("a"),
                    2,
                    DefinitionSafety::Safe,
                )),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::DiagnosticsParity {
                prelude: p404,
                decl: Declaration::Defn(def_val(
                    n("kr404_neg"),
                    vec![],
                    cst("ObsAlias"),
                    cst("b"),
                    2,
                    DefinitionSafety::Safe,
                )),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
    });
}

fn push_universe_rules(out: &mut Vec<RuleFixturePair>) {
    let u = n("u");
    let v = n("v");
    let u_lvl = Level::param(u.clone());
    let v_lvl = Level::param(v.clone());

    // KR-500: Level normalization including imax collapse (`imax u 0 = 0` vs `imax u 1 ≠ 0`)
    let two = Level::succ(Level::one()).expect("2");
    let u_p2 = Level::succ(Level::succ(u_lvl.clone()).expect("u+1")).expect("u+2");
    let u_p3 = Level::succ(u_p2.clone()).expect("u+3");
    out.push(RuleFixturePair {
        rule_id: "KR-500",
        family: "universe",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr500_pos"),
                vec![u.clone()],
                eq_app(
                    two.clone(),
                    sort1(),
                    Expr::sort(Level::imax(u_lvl.clone(), Level::zero()).expect("imax")),
                    prop(),
                ),
                eq_refl_app(two, sort1(), prop()),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr500_neg"),
                vec![u.clone()],
                eq_app(
                    u_p3.clone(),
                    Expr::sort(u_p2.clone()),
                    Expr::sort(Level::imax(u_lvl.clone(), Level::one()).expect("imax")),
                    prop(),
                ),
                eq_refl_app(u_p3, Expr::sort(u_p2), prop()),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-501: Level equivalence (`max u v = max v u` vs `max u v ≠ u`)
    let max_uv = Level::max(u_lvl.clone(), v_lvl.clone()).expect("max");
    let max_vu = Level::max(v_lvl, u_lvl.clone()).expect("max");
    let max_uv_p1 = Level::succ(max_uv.clone()).expect("m+1");
    let max_uv_p2 = Level::succ(max_uv_p1.clone()).expect("m+2");
    out.push(RuleFixturePair {
        rule_id: "KR-501",
        family: "universe",
        positive: single_ok(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr501_pos"),
                vec![u.clone(), v.clone()],
                eq_app(
                    max_uv_p2.clone(),
                    Expr::sort(max_uv_p1.clone()),
                    Expr::sort(max_uv.clone()),
                    Expr::sort(max_vu),
                ),
                eq_refl_app(
                    max_uv_p2.clone(),
                    Expr::sort(max_uv_p1.clone()),
                    Expr::sort(max_uv.clone()),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, false, false),
            Declaration::Defn(def_val(
                n("kr501_neg"),
                vec![u, v],
                eq_app(
                    max_uv_p2.clone(),
                    Expr::sort(max_uv_p1.clone()),
                    Expr::sort(max_uv),
                    Expr::sort(u_lvl.clone()),
                ),
                eq_refl_app(max_uv_p2, Expr::sort(max_uv_p1), Expr::sort(u_lvl)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });
}

fn push_inductive_rules(out: &mut Vec<RuleFixturePair>) {
    // KR-600: Block preliminaries (fresh block ok; duplicate level params rejected)
    let pos600 = simple_struct_block("ColorBox", "mk", sort1(), &[], false);
    let mut neg600 = simple_struct_block("BadDupInd", "mk", sort1(), &[], false);
    neg600.types[0].base.level_params = vec![n("u"), n("u")];
    neg600.ctors[0].base.level_params = vec![n("u"), n("u")];
    out.push(RuleFixturePair {
        rule_id: "KR-600",
        family: "inductive",
        positive: ind_spec(ExpectedOutcome::Accept, vec![], pos600, false, None),
        negative: ind_spec(ExpectedOutcome::Reject, vec![], neg600, false, None),
    });

    // KR-601: Shared parameters across a mutual block
    out.push(RuleFixturePair {
        rule_id: "KR-601",
        family: "inductive",
        positive: ind_spec(
            ExpectedOutcome::Accept,
            vec![],
            mutual_inductive_block(sort1(), sort1()),
            false,
            None,
        ),
        negative: ind_spec(
            ExpectedOutcome::Reject,
            vec![],
            mutual_inductive_block(prop(), sort1()),
            false,
            None,
        ),
    });

    // KR-602: One universe per mutual block
    out.push(RuleFixturePair {
        rule_id: "KR-602",
        family: "inductive",
        positive: ind_spec(
            ExpectedOutcome::Accept,
            vec![],
            mutual_inductive_block(sort1(), sort1()),
            false,
            None,
        ),
        negative: ind_spec(
            ExpectedOutcome::Reject,
            vec![],
            mutual_inductive_block(sort1(), sort2()),
            false,
            None,
        ),
    });

    // KR-603: Constructor validity (valid return type vs wrong return type)
    let pos603 = simple_struct_block("WrapA", "mk", sort1(), &[("x", cst("A"))], false);
    let mut neg603 = simple_struct_block("BadCtorRet", "mk", sort1(), &[("x", cst("A"))], false);
    neg603.ctors[0].base.type_ = arrow(cst("A"), cst("A"));
    out.push(RuleFixturePair {
        rule_id: "KR-603",
        family: "inductive",
        positive: ind_spec(ExpectedOutcome::Accept, base_axioms(), pos603, false, None),
        negative: ind_spec(ExpectedOutcome::Reject, base_axioms(), neg603, false, None),
    });

    // KR-604: Field universes — the Prop exception (Type field ok in Prop; forbidden in Type)
    let pos604 = simple_struct_block("PropWrapType", "mk", prop(), &[("X", sort1())], true);
    let neg604 = simple_struct_block("TypeWrapType", "mk", sort1(), &[("X", sort1())], false);
    out.push(RuleFixturePair {
        rule_id: "KR-604",
        family: "inductive",
        positive: ind_spec(ExpectedOutcome::Accept, vec![], pos604, false, None),
        negative: ind_spec(ExpectedOutcome::Reject, vec![], neg604, false, None),
    });

    // KR-605: Valid recursive occurrence shape (index may not mention the block)
    let mut nat_p605 = block_to_infos(&nat_block());
    nat_p605.push(ax_info(n("IdxOf"), vec![], arrow(sort1(), cst("Nat"))));
    out.push(RuleFixturePair {
        rule_id: "KR-605",
        family: "inductive",
        positive: ind_spec(
            ExpectedOutcome::Accept,
            nat_p605.clone(),
            idxbox_block(false),
            false,
            None,
        ),
        negative: ind_spec(
            ExpectedOutcome::Reject,
            nat_p605,
            idxbox_block(true),
            false,
            None,
        ),
    });

    // KR-606: Strict positivity (strictly positive RTree ok; negative occurrence rejected)
    let nat_p = block_to_infos(&nat_block());
    let mut bad_pos = simple_struct_block(
        "BadPos",
        "mk",
        sort1(),
        &[("f", arrow(cst("BadPos"), prop()))],
        false,
    );
    bad_pos.types[0].is_rec = true;
    bad_pos.types[0].is_reflexive = true;
    out.push(RuleFixturePair {
        rule_id: "KR-606",
        family: "inductive",
        positive: ind_spec(
            ExpectedOutcome::Accept,
            nat_p.clone(),
            rtree_block(),
            false,
            None,
        ),
        negative: ind_spec(ExpectedOutcome::Reject, nat_p, bad_pos, false, None),
    });

    // KR-607: Recursivity and reflexivity flags (exact flags ok; forged is_rec=false rejected)
    let nat_p = block_to_infos(&nat_block());
    let mut bad607 = rtree_block();
    bad607.types[0].is_rec = false;
    out.push(RuleFixturePair {
        rule_id: "KR-607",
        family: "inductive",
        positive: ind_spec(
            ExpectedOutcome::Accept,
            nat_p.clone(),
            rtree_block(),
            false,
            None,
        ),
        // Note: Lean.Replay rebuilds InductiveVal flags from scratch rather than
        // cross-checking the untrusted decoded `is_rec` field; K1 and fln-checker
        // both cross-check decoded flags strictly (stronger than Reference replay).
        negative: ind_spec(
            ExpectedOutcome::Reject,
            nat_p,
            bad607,
            false,
            Some("reference_replay_recomputes_is_rec_instead_of_checking_wire_flag"),
        ),
    });

    // KR-608: Nested inductives compile to mutual blocks
    let mylist_p = block_to_infos(&mylist_block());
    let bad608 = simple_struct_block(
        "BadNested",
        "mk",
        sort1(),
        &[("xs", app(cst("MyList"), arrow(cst("BadNested"), prop())))],
        false,
    );
    out.push(RuleFixturePair {
        rule_id: "KR-608",
        family: "inductive",
        // fln-checker explicitly returns Deferred(Nested) on num_nested > 0;
        // K1 and Reference leanchecker both accept MyTree cleanly!
        positive: ind_spec(
            ExpectedOutcome::Accept,
            mylist_p.clone(),
            mytree_nested_block(),
            true,
            None,
        ),
        negative: ind_spec(ExpectedOutcome::Reject, mylist_p, bad608, false, None),
    });
}

fn push_elim_and_recursor_rules(out: &mut Vec<RuleFixturePair>) {
    // KR-700: Elimination restricted to Prop for multi-ctor Prop inductive (MyOr)
    let mut p700 = base_axioms();
    p700.extend(block_to_infos(&myor_block(false)));
    p700.push(ax_info(
        n("h_or"),
        vec![],
        app2(cst("MyOr"), cst("P"), cst("Q")),
    ));
    out.push(RuleFixturePair {
        rule_id: "KR-700",
        family: "elim",
        positive: single_ok(
            p700.clone(),
            Declaration::Thm(thm_val(
                n("kr700_pos"),
                vec![],
                cst("P"),
                app6(
                    cst2("MyOr", "rec"),
                    cst("P"),
                    cst("Q"),
                    lam(
                        "_",
                        BinderInfo::Default,
                        app2(cst("MyOr"), cst("P"), cst("Q")),
                        cst("P"),
                    ),
                    lam("hp", BinderInfo::Default, cst("P"), bv(0)),
                    lam("_hq", BinderInfo::Default, cst("Q"), cst("p1")),
                    cst("h_or"),
                ),
            )),
        ),
        negative: single_reject(
            p700,
            // Trying to instantiate MyOr.rec with an elimination universe fails!
            Declaration::Defn(def_val(
                n("kr700_neg"),
                vec![],
                cst("A"),
                app6(
                    Expr::const_(nn("MyOr", "rec"), vec![Level::one()]),
                    cst("P"),
                    cst("Q"),
                    lam(
                        "_",
                        BinderInfo::Default,
                        app2(cst("MyOr"), cst("P"), cst("Q")),
                        cst("A"),
                    ),
                    lam("_hp", BinderInfo::Default, cst("P"), cst("a")),
                    lam("_hq", BinderInfo::Default, cst("Q"), cst("a")),
                    cst("h_or"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-701: Subsingleton criterion (single-ctor Prop carrying data is Prop-only)
    let mut p701 = base_axioms();
    p701.extend(block_to_infos(&simple_struct_block(
        "ExistsData",
        "intro",
        prop(),
        &[("val", cst("A"))],
        true,
    )));
    p701.push(ax_info(n("h_ex"), vec![], cst("ExistsData")));
    out.push(RuleFixturePair {
        rule_id: "KR-701",
        family: "elim",
        positive: single_ok(
            p701.clone(),
            Declaration::Thm(thm_val(
                n("kr701_pos"),
                vec![],
                cst("P"),
                app3(
                    cst2("ExistsData", "rec"),
                    lam("_", BinderInfo::Default, cst("ExistsData"), cst("P")),
                    lam("_", BinderInfo::Default, cst("A"), cst("p1")),
                    cst("h_ex"),
                ),
            )),
        ),
        negative: single_reject(
            p701,
            Declaration::Defn(def_val(
                n("kr701_neg"),
                vec![],
                cst("A"),
                app3(
                    Expr::const_(nn("ExistsData", "rec"), vec![Level::one()]),
                    lam("_", BinderInfo::Default, cst("ExistsData"), cst("A")),
                    lam("x", BinderInfo::Default, cst("A"), bv(0)),
                    cst("h_ex"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-702: Elimination level (collision-avoided fresh u_1 on PolyBox.rec.{u_1, u})
    let mut p702 = base_axioms();
    p702.extend(block_to_infos(&polybox_block()));
    out.push(RuleFixturePair {
        rule_id: "KR-702",
        family: "elim",
        positive: single_ok(
            p702.clone(),
            Declaration::Defn(def_val(
                n("kr702_pos"),
                vec![],
                cst("A"),
                app4(
                    Expr::const_(nn("PolyBox", "rec"), vec![Level::one(), Level::zero()]),
                    cst("A"),
                    lam(
                        "_",
                        BinderInfo::Default,
                        app(Expr::const_(n("PolyBox"), vec![Level::zero()]), cst("A")),
                        cst("A"),
                    ),
                    lam("x", BinderInfo::Default, cst("A"), bv(0)),
                    app2(
                        Expr::const_(nn("PolyBox", "mk"), vec![Level::zero()]),
                        cst("A"),
                        cst("a"),
                    ),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p702,
            Declaration::Defn(def_val(
                n("kr702_neg"),
                vec![],
                cst("A"),
                // Missing the fresh elimination level parameter (arity 1 instead of 2)
                app4(
                    Expr::const_(nn("PolyBox", "rec"), vec![Level::zero()]),
                    cst("A"),
                    lam(
                        "_",
                        BinderInfo::Default,
                        app(Expr::const_(n("PolyBox"), vec![Level::zero()]), cst("A")),
                        cst("A"),
                    ),
                    lam("x", BinderInfo::Default, cst("A"), bv(0)),
                    app2(
                        Expr::const_(nn("PolyBox", "mk"), vec![Level::zero()]),
                        cst("A"),
                        cst("a"),
                    ),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-800: Motives and major premise (indexed Eq.rec motive matches index vs wrong motive)
    let p800 = std_prelude(true, false, false, false);
    let good_motive = lam(
        "x",
        BinderInfo::Default,
        cst("A"),
        lam(
            "_h",
            BinderInfo::Default,
            eq_app(Level::one(), cst("A"), cst("a"), bv(0)),
            cst("A"),
        ),
    );
    let bad_motive = lam("_x", BinderInfo::Default, cst("B"), cst("A"));
    out.push(RuleFixturePair {
        rule_id: "KR-800",
        family: "recursor",
        positive: single_ok(
            p800.clone(),
            Declaration::Defn(def_val(
                n("kr800_pos"),
                vec![],
                cst("A"),
                app6(
                    Expr::const_(nn("Eq", "rec"), vec![Level::one(), Level::one()]),
                    cst("A"),
                    cst("a"),
                    good_motive,
                    cst("a"),
                    cst("a"),
                    eq_refl_app(Level::one(), cst("A"), cst("a")),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p800,
            Declaration::Defn(def_val(
                n("kr800_neg"),
                vec![],
                cst("A"),
                app6(
                    Expr::const_(nn("Eq", "rec"), vec![Level::one(), Level::one()]),
                    cst("A"),
                    cst("a"),
                    bad_motive,
                    cst("a"),
                    cst("a"),
                    eq_refl_app(Level::one(), cst("A"), cst("a")),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-801: Minor premises with induction hypotheses (`Nat.rec` succ minor requires IH)
    let p801 = std_prelude(false, false, true, false);
    out.push(RuleFixturePair {
        rule_id: "KR-801",
        family: "recursor",
        positive: single_ok(
            p801.clone(),
            Declaration::Defn(def_val(
                n("kr801_pos"),
                vec![],
                cst("Nat"),
                app4(
                    Expr::const_(nn("Nat", "rec"), vec![Level::one()]),
                    lam("_", BinderInfo::Default, cst("Nat"), cst("Nat")),
                    nat_lit(0),
                    lam(
                        "n",
                        BinderInfo::Default,
                        cst("Nat"),
                        lam(
                            "ih",
                            BinderInfo::Default,
                            cst("Nat"),
                            app2(cst2("Nat", "add"), bv(1), bv(0)),
                        ),
                    ),
                    nat_lit(3),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p801,
            Declaration::Defn(def_val(
                n("kr801_neg"),
                vec![],
                cst("Nat"),
                app4(
                    Expr::const_(nn("Nat", "rec"), vec![Level::one()]),
                    lam("_", BinderInfo::Default, cst("Nat"), cst("Nat")),
                    nat_lit(0),
                    // Missing the induction-hypothesis binder!
                    lam("n", BinderInfo::Default, cst("Nat"), bv(0)),
                    nat_lit(3),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-802: The recursor type (exact Pair.rec vs tampered recursor type / arity)
    let p802 = pair_prelude(false);
    out.push(RuleFixturePair {
        rule_id: "KR-802",
        family: "recursor",
        positive: single_ok(
            p802.clone(),
            Declaration::Defn(def_val(
                n("kr802_pos"),
                vec![],
                cst("A"),
                app3(
                    Expr::const_(nn("Pair", "rec"), vec![Level::one()]),
                    lam("_", BinderInfo::Default, cst("Pair"), cst("A")),
                    lam(
                        "x",
                        BinderInfo::Default,
                        cst("A"),
                        lam("_y", BinderInfo::Default, cst("B"), bv(1)),
                    ),
                    cst("s"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p802,
            Declaration::Defn(def_val(
                n("kr802_neg"),
                vec![],
                cst("A"),
                // Swapped field order in minor premise violates Pair.rec's generated type
                app3(
                    Expr::const_(nn("Pair", "rec"), vec![Level::one()]),
                    lam("_", BinderInfo::Default, cst("Pair"), cst("A")),
                    lam(
                        "y",
                        BinderInfo::Default,
                        cst("B"),
                        lam("_x", BinderInfo::Default, cst("A"), bv(0)),
                    ),
                    cst("s"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-803: Iota right-hand sides (sum 0+1+2 = 3 via Nat.rec IH rule)
    let sum_3 = app4(
        Expr::const_(nn("Nat", "rec"), vec![Level::one()]),
        lam("_", BinderInfo::Default, cst("Nat"), cst("Nat")),
        nat_lit(0),
        lam(
            "n",
            BinderInfo::Default,
            cst("Nat"),
            lam(
                "ih",
                BinderInfo::Default,
                cst("Nat"),
                app2(cst2("Nat", "add"), bv(1), bv(0)),
            ),
        ),
        nat_lit(3),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-803",
        family: "recursor",
        positive: single_ok(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr803_pos"),
                vec![],
                eq_app(Level::one(), cst("Nat"), sum_3.clone(), nat_lit(3)),
                eq_refl_app(Level::one(), cst("Nat"), nat_lit(3)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            std_prelude(true, false, true, false),
            Declaration::Defn(def_val(
                n("kr803_neg"),
                vec![],
                eq_app(Level::one(), cst("Nat"), sum_3, nat_lit(99)),
                eq_refl_app(Level::one(), cst("Nat"), nat_lit(99)),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });
}

fn push_structure_and_quotient_rules(out: &mut Vec<RuleFixturePair>) {
    let one = Level::one();

    // KR-900: Projection typing with dependent fields (`PSigma.snd : Fam (s.0)`)
    let mut p900 = base_axioms();
    p900.extend(block_to_infos(&psigma_block()));
    p900.push(ax_info(n("ps"), vec![], cst("PSigma")));
    out.push(RuleFixturePair {
        rule_id: "KR-900",
        family: "structure",
        positive: single_ok(
            p900.clone(),
            Declaration::Defn(def_val(
                n("kr900_pos"),
                vec![],
                app(cst("Fam"), Expr::proj(n("PSigma"), 0, cst("ps"))),
                Expr::proj(n("PSigma"), 1, cst("ps")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            p900,
            Declaration::Defn(def_val(
                n("kr900_neg"),
                vec![],
                // `PSigma.mk a a` has `.1 : Fam a = A`, which disagrees with `Fam a2 = B`!
                app(cst("Fam"), cst("a2")),
                Expr::proj(
                    n("PSigma"),
                    1,
                    app2(cst2("PSigma", "mk"), cst("a"), cst("a")),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-901: No data escapes Prop through projections
    let mut p901 = base_axioms();
    p901.extend(block_to_infos(&simple_struct_block(
        "MyAnd",
        "intro",
        prop(),
        &[("left", cst("P")), ("right", cst("Q"))],
        // Both fields are Prop, so KR-701 grants large elimination (fresh u) to MyAnd.rec!
        false,
    )));
    p901.extend(block_to_infos(&simple_struct_block(
        "ExistsData",
        "intro",
        prop(),
        &[("val", cst("A"))],
        true,
    )));
    p901.push(ax_info(n("h_and"), vec![], cst("MyAnd")));
    p901.push(ax_info(n("h_ex"), vec![], cst("ExistsData")));
    out.push(RuleFixturePair {
        rule_id: "KR-901",
        family: "structure",
        positive: single_ok(
            p901.clone(),
            Declaration::Thm(thm_val(
                n("kr901_pos"),
                vec![],
                cst("P"),
                Expr::proj(n("MyAnd"), 0, cst("h_and")),
            )),
        ),
        negative: single_reject(
            p901,
            Declaration::Defn(def_val(
                n("kr901_neg"),
                vec![],
                cst("A"),
                // Illegal projection of data `A : Type` from `ExistsData : Prop`!
                Expr::proj(n("ExistsData"), 0, cst("h_ex")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-902: Projection computation `(Pair.mk a b).1 ⟶ b`
    out.push(RuleFixturePair {
        rule_id: "KR-902",
        family: "structure",
        positive: single_ok(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr902_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    Expr::proj(n("Pair"), 1, app2(cst2("Pair", "mk"), cst("a"), cst("b"))),
                    cst("b"),
                ),
                eq_refl_app(one.clone(), cst("B"), cst("b")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr902_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    Expr::proj(n("Pair"), 1, app2(cst2("Pair", "mk"), cst("a"), cst("b"))),
                    cst("b2"),
                ),
                eq_refl_app(one.clone(), cst("B"), cst("b2")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-903: Structure eta coherence (`s ≟ Pair.mk s.0 s.1`)
    let eta_mk = app2(
        cst2("Pair", "mk"),
        Expr::proj(n("Pair"), 0, cst("s")),
        Expr::proj(n("Pair"), 1, cst("s")),
    );
    let bad_eta_mk = app2(cst2("Pair", "mk"), cst("a"), cst("b2"));
    out.push(RuleFixturePair {
        rule_id: "KR-903",
        family: "structure",
        positive: single_ok(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr903_pos"),
                vec![],
                eq_app(one.clone(), cst("Pair"), cst("s"), eta_mk),
                eq_refl_app(one.clone(), cst("Pair"), cst("s")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            pair_prelude(true),
            Declaration::Defn(def_val(
                n("kr903_neg"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    Expr::proj(n("Pair"), 1, app2(cst2("Pair", "mk"), cst("a"), cst("b"))),
                    Expr::proj(n("Pair"), 1, bad_eta_mk),
                ),
                eq_refl_app(one.clone(), cst("B"), cst("b")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-950: Quotient initialization requires Eq
    out.push(RuleFixturePair {
        rule_id: "KR-950",
        family: "quotient",
        positive: FixtureSpec {
            expected: ExpectedOutcome::Accept,
            target: CheckTarget::Quotient {
                prelude: block_to_infos(&eq_block()),
                rows: exact_quotient_rows(),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Quotient {
                prelude: vec![], // Missing Eq!
                rows: exact_quotient_rows(),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
    });

    // KR-951: Quot type & usage
    let mut bad_q951 = exact_quotient_rows();
    bad_q951[0].base.type_ = sort1();
    out.push(RuleFixturePair {
        rule_id: "KR-951",
        family: "quotient",
        positive: single_ok(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr951_pos"),
                vec![],
                sort1(),
                app2(
                    Expr::const_(n("Quot"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr951_neg"),
                vec![],
                sort1(),
                // Wrong level arity for Quot (2 levels instead of 1)
                app2(
                    Expr::const_(n("Quot"), vec![one.clone(), one.clone()]),
                    cst("A"),
                    cst("R"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-952: Quot.mk
    out.push(RuleFixturePair {
        rule_id: "KR-952",
        family: "quotient",
        positive: single_ok(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr952_pos"),
                vec![],
                app2(
                    Expr::const_(n("Quot"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                ),
                app3(
                    Expr::const_(nn("Quot", "mk"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                    cst("a"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr952_neg"),
                vec![],
                app2(
                    Expr::const_(n("Quot"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                ),
                app3(
                    Expr::const_(nn("Quot", "mk"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                    cst("b"),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-953: Quot.lift (with soundness premise vs wrong proof)
    let qmk_a = app3(
        Expr::const_(nn("Quot", "mk"), vec![one.clone()]),
        cst("A"),
        cst("R"),
        cst("a"),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-953",
        family: "quotient",
        positive: single_ok(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr953_pos"),
                vec![],
                cst("B"),
                app6(
                    Expr::const_(nn("Quot", "lift"), vec![one.clone(), one.clone()]),
                    cst("A"),
                    cst("R"),
                    cst("B"),
                    cst("f"),
                    cst("h_resp"),
                    qmk_a.clone(),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr953_neg"),
                vec![],
                cst("B"),
                app6(
                    Expr::const_(nn("Quot", "lift"), vec![one.clone(), one.clone()]),
                    cst("A"),
                    cst("R"),
                    cst("B"),
                    cst("f"),
                    cst("a"), // Type A (inductive) vs expected Forall soundness proof!
                    qmk_a.clone(),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-954: Quot.ind (eliminates into Prop; attempting Type motive rejects)
    let quot_ar = app2(
        Expr::const_(n("Quot"), vec![one.clone()]),
        cst("A"),
        cst("R"),
    );
    out.push(RuleFixturePair {
        rule_id: "KR-954",
        family: "quotient",
        positive: single_ok(
            quot_full_prelude(),
            Declaration::Thm(thm_val(
                n("kr954_pos"),
                vec![],
                cst("P"),
                app5(
                    Expr::const_(nn("Quot", "ind"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                    lam("_", BinderInfo::Default, quot_ar.clone(), cst("P")),
                    lam("_", BinderInfo::Default, cst("A"), cst("p1")),
                    qmk_a.clone(),
                ),
            )),
        ),
        negative: single_reject(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr954_neg"),
                vec![],
                cst("A"),
                app5(
                    Expr::const_(nn("Quot", "ind"), vec![one.clone()]),
                    cst("A"),
                    cst("R"),
                    lam("_", BinderInfo::Default, quot_ar, cst("A")), // Type, not Prop!
                    lam("x", BinderInfo::Default, cst("A"), bv(0)),
                    qmk_a.clone(),
                ),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-955: Quot computation (`Quot.lift f h (Quot.mk r a) ⟶ f a`)
    let qlift_app = app6(
        Expr::const_(nn("Quot", "lift"), vec![one.clone(), one.clone()]),
        cst("A"),
        cst("R"),
        cst("B"),
        cst("f"),
        cst("h_resp"),
        qmk_a,
    );
    out.push(RuleFixturePair {
        rule_id: "KR-955",
        family: "quotient",
        positive: single_ok(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr955_pos"),
                vec![],
                eq_app(
                    one.clone(),
                    cst("B"),
                    qlift_app.clone(),
                    app(cst("f"), cst("a")),
                ),
                eq_refl_app(one.clone(), cst("B"), app(cst("f"), cst("a"))),
                1,
                DefinitionSafety::Safe,
            )),
        ),
        negative: single_reject(
            quot_full_prelude(),
            Declaration::Defn(def_val(
                n("kr955_neg"),
                vec![],
                eq_app(one.clone(), cst("B"), qlift_app, cst("b2")),
                eq_refl_app(one, cst("B"), cst("b2")),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });
}

fn push_admission_and_state_machine_rules(out: &mut Vec<RuleFixturePair>) {
    // KR-970: One name, one constant (fresh ok; redeclaring imported constant rejected)
    out.push(RuleFixturePair {
        rule_id: "KR-970",
        family: "admission",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("FreshName970"), vec![], sort1()),
                is_unsafe: false,
            }),
        ),
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::DuplicateImport {
                base_const: ax_info(n("DupConst970"), vec![], sort1()),
                dup_decl: Declaration::Axiom(AxiomVal {
                    // Incompatible redeclaration (Prop vs Type) forces refusal in
                    // K1, fln-checker, fln check-olean closed-module-set, AND Reference leanchecker!
                    base: cval(n("DupConst970"), vec![], prop()),
                    is_unsafe: false,
                }),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
    });

    // KR-971: Distinct level parameters
    let u = n("u");
    let v = n("v");
    out.push(RuleFixturePair {
        rule_id: "KR-971",
        family: "admission",
        positive: single_ok(
            vec![],
            Declaration::Axiom(AxiomVal {
                base: cval(
                    n("kr971_pos"),
                    vec![u.clone(), v.clone()],
                    Expr::sort(Level::max(Level::param(u.clone()), Level::param(v)).expect("max")),
                ),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            vec![],
            Declaration::Axiom(AxiomVal {
                base: cval(
                    n("kr971_neg"),
                    vec![u.clone(), u.clone()],
                    Expr::sort(Level::param(u)),
                ),
                is_unsafe: false,
            }),
        ),
    });

    // KR-972: Well-formed constant preamble (type must check to a Sort)
    out.push(RuleFixturePair {
        rule_id: "KR-972",
        family: "admission",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr972_pos"), vec![], sort1()),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr972_neg"), vec![], cst("a")),
                is_unsafe: false,
            }),
        ),
    });

    // KR-973: Axioms
    out.push(RuleFixturePair {
        rule_id: "KR-973",
        family: "admission",
        positive: single_ok(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr973_pos"), vec![], arrow(cst("A"), cst("B"))),
                is_unsafe: false,
            }),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Axiom(AxiomVal {
                base: cval(n("kr973_neg"), vec![], cst("NoSuchConstant973")),
                is_unsafe: false,
            }),
        ),
    });

    // KR-974: Definitions, theorems, opaques (theorem must be Prop)
    out.push(RuleFixturePair {
        rule_id: "KR-974",
        family: "admission",
        positive: single_ok(
            base_axioms(),
            Declaration::Thm(thm_val(n("kr974_pos"), vec![], cst("P"), cst("p1"))),
        ),
        negative: single_reject(
            base_axioms(),
            Declaration::Thm(thm_val(n("kr974_neg"), vec![], cst("A"), cst("a"))),
        ),
    });

    // KR-975: The unsafe quarantine (unsafe may reference unsafe; safe may NOT)
    let mut p975 = base_axioms();
    p975.push(unsafe_ax_info(n("UnsafeAx"), vec![], sort1()));
    out.push(RuleFixturePair {
        rule_id: "KR-975",
        family: "admission",
        positive: single_ok(
            p975.clone(),
            Declaration::Defn(def_val(
                n("kr975_pos"),
                vec![],
                sort1(),
                cst("UnsafeAx"),
                1,
                DefinitionSafety::Unsafe,
            )),
        ),
        negative: single_reject(
            p975,
            Declaration::Defn(def_val(
                n("kr975_neg"),
                vec![],
                sort1(),
                cst("UnsafeAx"),
                1,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-976: The partial quarantine (partial def cannot be referenced by safe def)
    let mut p976 = base_axioms();
    p976.push(ConstantInfo::Defn(def_val(
        n("PartialDef"),
        vec![],
        cst("A"),
        cst("a"),
        1,
        DefinitionSafety::Partial,
    )));
    out.push(RuleFixturePair {
        rule_id: "KR-976",
        family: "admission",
        positive: single_ok(
            p976.clone(),
            Declaration::Defn(def_val(
                n("kr976_pos"),
                vec![],
                cst("A"),
                cst("PartialDef"),
                2,
                DefinitionSafety::Unsafe,
            )),
        ),
        negative: single_reject(
            p976,
            Declaration::Defn(def_val(
                n("kr976_neg"),
                vec![],
                cst("A"),
                cst("PartialDef"),
                2,
                DefinitionSafety::Safe,
            )),
        ),
    });

    // KR-977: Mutual definitions are unsafe-only
    let mk_mut = |prefix: &str, safety: DefinitionSafety| -> Vec<DefinitionVal> {
        let m1 = n(&format!("{prefix}_1"));
        let m2 = n(&format!("{prefix}_2"));
        let all = vec![m1.clone(), m2.clone()];
        vec![
            DefinitionVal {
                base: cval(m1, vec![], cst("A")),
                value: Expr::const_(m2.clone(), vec![]),
                hints: ReducibilityHints::Regular(1),
                safety,
                all: all.clone(),
            },
            DefinitionVal {
                base: cval(m2, vec![], cst("A")),
                value: Expr::const_(n(&format!("{prefix}_1")), vec![]),
                hints: ReducibilityHints::Regular(1),
                safety,
                all,
            },
        ]
    };
    out.push(RuleFixturePair {
        rule_id: "KR-977",
        family: "admission",
        positive: FixtureSpec {
            expected: ExpectedOutcome::Accept,
            target: CheckTarget::Mutual {
                prelude: base_axioms(),
                defs: mk_mut("kr977_pos", DefinitionSafety::Unsafe),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
        negative: FixtureSpec {
            expected: ExpectedOutcome::Reject,
            target: CheckTarget::Mutual {
                prelude: base_axioms(),
                defs: mk_mut("kr977_neg", DefinitionSafety::Safe),
            },
            reference_lean_timeout_source: None,
            allow_checker_defer: false,
            allow_ref_skip_reason: None,
        },
    });

    // KR-978 & KR-980..KR-987: The Admission State Machine (§12, FL-INV-02 / FL-INV-07)
    let sm_ok_decl = |name: &str| {
        Declaration::Defn(def_val(
            n(name),
            vec![],
            cst("A"),
            cst("a"),
            1,
            DefinitionSafety::Safe,
        ))
    };
    let sm_bad_decl = |name: &str| {
        Declaration::Defn(def_val(
            n(name),
            vec![],
            cst("A"),
            cst("b"),
            1,
            DefinitionSafety::Safe,
        ))
    };

    for (rule_id, pos_scen, neg_scen, neg_expected, ref_skip, ref_timeout) in [
        (
            "KR-978",
            StateMachineScenario::AdmitAndPublish,
            StateMachineScenario::RejectYieldsNoCapability,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-980",
            StateMachineScenario::FullStateMachineTransition,
            StateMachineScenario::RejectYieldsNoCapability,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-981",
            StateMachineScenario::UntrustedOleanRoundTripAdmit,
            StateMachineScenario::UntrustedOleanRoundTripReject,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-982",
            StateMachineScenario::OneCheckTransition,
            StateMachineScenario::RejectYieldsNoCapability,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-983",
            StateMachineScenario::OpaqueCapabilitySealAndPublish,
            StateMachineScenario::RejectYieldsNoCapability,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-984",
            StateMachineScenario::UnanimousCouncilPublishes,
            StateMachineScenario::DissentingCouncilHaltsPublication,
            ExpectedOutcome::Reject,
            Some("fln_council_dissent_invariant_has_no_reference_council"),
            None,
        ),
        (
            "KR-985",
            StateMachineScenario::AuthorizedConsumerPublishes,
            StateMachineScenario::DissentingCouncilHaltsPublication,
            ExpectedOutcome::Reject,
            Some("fln_council_consumer_invariant_has_no_reference_council"),
            None,
        ),
        (
            "KR-986",
            StateMachineScenario::LaunderRefusalCorpusPresentAndAdmits,
            StateMachineScenario::RejectYieldsNoCapability,
            ExpectedOutcome::Reject,
            None,
            None,
        ),
        (
            "KR-987",
            StateMachineScenario::CalibratedBudgetAdmits,
            StateMachineScenario::StarvedBudgetMintsNoCapability,
            ExpectedOutcome::Inconclusive,
            None,
            Some(
                "set_option maxHeartbeats 1 in\ndef spin987 : Nat :=\n  let rec go : Nat -> Nat | 0 => 0 | n + 1 => go n + go n\n  go 16\n",
            ),
        ),
    ] {
        let lower = rule_id.to_ascii_lowercase().replace('-', "");
        let neg_decl = if matches!(
            neg_scen,
            StateMachineScenario::DissentingCouncilHaltsPublication
                | StateMachineScenario::StarvedBudgetMintsNoCapability
        ) {
            // For dissent/starvation, the term itself is well-typed (so dissent or
            // budget starvation is what stops publication!).
            Declaration::Defn(def_val(
                n(&format!("{lower}_neg")),
                vec![],
                cst("A"),
                if matches!(
                    neg_scen,
                    StateMachineScenario::StarvedBudgetMintsNoCapability
                ) {
                    deep_id_app(24)
                } else {
                    cst("a")
                },
                1,
                DefinitionSafety::Safe,
            ))
        } else {
            sm_bad_decl(&format!("{lower}_neg"))
        };
        out.push(RuleFixturePair {
            rule_id,
            family: "state_machine",
            positive: FixtureSpec {
                expected: ExpectedOutcome::Accept,
                target: CheckTarget::StateMachine {
                    prelude: base_axioms(),
                    decl: sm_ok_decl(&format!("{lower}_pos")),
                    scenario: pos_scen,
                },
                reference_lean_timeout_source: None,
                allow_checker_defer: false,
                allow_ref_skip_reason: None,
            },
            negative: FixtureSpec {
                expected: neg_expected,
                target: CheckTarget::StateMachine {
                    prelude: base_axioms(),
                    decl: neg_decl,
                    scenario: neg_scen,
                },
                reference_lean_timeout_source: ref_timeout,
                allow_checker_defer: false,
                allow_ref_skip_reason: ref_skip,
            },
        });
    }
}
