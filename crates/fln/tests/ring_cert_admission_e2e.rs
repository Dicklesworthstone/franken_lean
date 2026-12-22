//! End-to-end zero-mock Crucible K1 + `fln-checker` admission test for `U4`/`U4-T`:
//! Schwartz–Zippel polynomial fingerprinting and Horner/ring-normalization certificates.
//!
//! Proves:
//! 1. Non-trivial symbolic multi-variable ring identities CANNOT be admitted with `@Eq.refl`
//!    (anti-tautology control).
//! 2. `fln-anvil`'s `prove_poly_equality` + `synthesize_ring_equality_proof` synthesizes
//!    constructive step-by-step kernel proofs over `RingAxiomEnv` that pass BOTH Crucible K1
//!    AND the independent `fln-checker` council via `fln::Engine::admit_declaration`.
//! 3. Forged/corrupted proof candidates, modular-kernel collisions `(2^61 - 1) * x = 0`, and
//!    tampered certificates are rejected with `unsound_accepts == 0`.
//! 4. Emits a `fln.e2e/2` JSON telemetry record.

#![forbid(unsafe_code)]

use std::ops::{Add, Mul, Neg, Sub};

use fln::{
    AxiomVal, BinderInfo, Budget, ConstantVal, Declaration, Engine, EngineAdmissionError,
    EngineAdmissionLimits, Expr, KVMap, Level, Name, Outcome, TheoremVal,
};
use fln_anvil::poly_fingerprint::{
    MERSENNE_61, PolyExpr, PolyFingerprintConfig, RingCharacteristic,
};
use fln_anvil::ring_cert::{
    RingAxiomEnv, RingCertError, RingProveOutcome, prove_poly_equality, verify_ring_cert_v1,
};

fn nm(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn c0(parts: &[&str]) -> Expr {
    Expr::const_(nm(parts), Vec::new())
}

fn bvar(i: u32) -> Expr {
    Expr::bvar(i).expect("bvar")
}

fn app2(f: &Expr, a: &Expr, b: &Expr) -> Expr {
    Expr::app(Expr::app(f.clone(), a.clone()), b.clone())
}

fn app3(f: &Expr, a: &Expr, b: &Expr, c: &Expr) -> Expr {
    Expr::app(app2(f, a, b), c.clone())
}

fn arrow(dom: Expr, cod: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), dom, cod, BinderInfo::Default)
}

fn forall_r(var_names: &[&str], body: Expr) -> Expr {
    let r = c0(&["Ring", "R"]);
    let mut acc = body;
    for &name in var_names.iter().rev() {
        acc = Expr::forall_e(
            Name::from_components([name]),
            r.clone(),
            acc,
            BinderInfo::Default,
        );
    }
    acc
}

fn lam_r(var_names: &[&str], body: Expr) -> Expr {
    let r = c0(&["Ring", "R"]);
    let mut acc = body;
    for &name in var_names.iter().rev() {
        acc = Expr::lam(
            Name::from_components([name]),
            r.clone(),
            acc,
            BinderInfo::Default,
        );
    }
    acc
}

fn eq_u1(lhs: &Expr, rhs: &Expr) -> Expr {
    let u1 = Level::succ(Level::zero()).expect("level 1");
    let eq = Expr::const_(nm(&["Eq"]), vec![u1]);
    app3(&eq, &c0(&["Ring", "R"]), lhs, rhs)
}

fn axiom_decl(name: &[&str], level_params: Vec<Name>, type_: Expr) -> Declaration {
    Declaration::Axiom(AxiomVal {
        base: ConstantVal {
            name: nm(name),
            level_params,
            type_,
        },
        is_unsafe: false,
    })
}

fn build_ring_engine(limits: EngineAdmissionLimits) -> Engine {
    let u_name = Name::from_components(["u"]);
    let v_name = Name::from_components(["v"]);
    let u_lvl = Level::param(u_name.clone());
    let v_lvl = Level::param(v_name.clone());
    let prop = Expr::sort(Level::zero());
    let type0 = Expr::sort(Level::succ(Level::zero()).expect("level 1"));
    let eq_u = Expr::const_(nm(&["Eq"]), vec![u_lvl.clone()]);
    let eq_v = Expr::const_(nm(&["Eq"]), vec![v_lvl.clone()]);

    // Eq.{u} : ∀ (α : Sort u), α → α → Prop
    let eq_ty = Expr::forall_e(
        Name::from_components(["α"]),
        Expr::sort(u_lvl.clone()),
        arrow(bvar(0), arrow(bvar(1), prop.clone())),
        BinderInfo::Default,
    );

    // Eq.refl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α a a
    let eq_refl_ty = Expr::forall_e(
        Name::from_components(["α"]),
        Expr::sort(u_lvl.clone()),
        Expr::forall_e(
            Name::from_components(["a"]),
            bvar(0),
            app3(&eq_u, &bvar(1), &bvar(0), &bvar(0)),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    // Eq.symm.{u} : ∀ (α : Sort u) (a b : α), Eq.{u} α a b → Eq.{u} α b a
    let eq_symm_ty = Expr::forall_e(
        Name::from_components(["α"]),
        Expr::sort(u_lvl.clone()),
        Expr::forall_e(
            Name::from_components(["a"]),
            bvar(0),
            Expr::forall_e(
                Name::from_components(["b"]),
                bvar(1),
                arrow(
                    app3(&eq_u, &bvar(2), &bvar(1), &bvar(0)),
                    app3(&eq_u, &bvar(3), &bvar(1), &bvar(2)),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    // Eq.trans.{u} : ∀ (α : Sort u) (a b c : α), Eq.{u} α a b → Eq.{u} α b c → Eq.{u} α a c
    let eq_trans_ty = Expr::forall_e(
        Name::from_components(["α"]),
        Expr::sort(u_lvl.clone()),
        Expr::forall_e(
            Name::from_components(["a"]),
            bvar(0),
            Expr::forall_e(
                Name::from_components(["b"]),
                bvar(1),
                Expr::forall_e(
                    Name::from_components(["c"]),
                    bvar(2),
                    arrow(
                        app3(&eq_u, &bvar(3), &bvar(2), &bvar(1)),
                        arrow(
                            app3(&eq_u, &bvar(4), &bvar(2), &bvar(1)),
                            app3(&eq_u, &bvar(5), &bvar(4), &bvar(2)),
                        ),
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    // congrArg.{u, v} : ∀ (α : Sort u) (β : Sort v) (a₁ a₂ : α) (f : α → β),
    //   Eq.{u} α a₁ a₂ → Eq.{v} β (f a₁) (f a₂)
    let congr_arg_ty = Expr::forall_e(
        Name::from_components(["α"]),
        Expr::sort(u_lvl.clone()),
        Expr::forall_e(
            Name::from_components(["β"]),
            Expr::sort(v_lvl.clone()),
            Expr::forall_e(
                Name::from_components(["a1"]),
                bvar(1),
                Expr::forall_e(
                    Name::from_components(["a2"]),
                    bvar(2),
                    Expr::forall_e(
                        Name::from_components(["f"]),
                        arrow(bvar(3), bvar(3)),
                        arrow(
                            app3(&eq_u, &bvar(4), &bvar(2), &bvar(1)),
                            app3(
                                &eq_v,
                                &bvar(4),
                                &Expr::app(bvar(1), bvar(3)),
                                &Expr::app(bvar(1), bvar(2)),
                            ),
                        ),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    let r = c0(&["Ring", "R"]);
    let z = c0(&["Ring", "zero"]);
    let o = c0(&["Ring", "one"]);
    let add = c0(&["Ring", "add"]);
    let neg = c0(&["Ring", "neg"]);
    let sub = c0(&["Ring", "sub"]);
    let mul = c0(&["Ring", "mul"]);
    let r_to_r = arrow(r.clone(), r.clone());
    let r_binop = arrow(r.clone(), r_to_r.clone());

    let decls = vec![
        axiom_decl(&["Eq"], vec![u_name.clone()], eq_ty),
        axiom_decl(&["Eq", "refl"], vec![u_name.clone()], eq_refl_ty),
        axiom_decl(&["Eq", "symm"], vec![u_name.clone()], eq_symm_ty),
        axiom_decl(&["Eq", "trans"], vec![u_name.clone()], eq_trans_ty),
        axiom_decl(&["congrArg"], vec![u_name, v_name], congr_arg_ty),
        axiom_decl(&["Ring", "R"], Vec::new(), type0),
        axiom_decl(&["Ring", "zero"], Vec::new(), r.clone()),
        axiom_decl(&["Ring", "one"], Vec::new(), r.clone()),
        axiom_decl(&["Ring", "add"], Vec::new(), r_binop.clone()),
        axiom_decl(&["Ring", "neg"], Vec::new(), r_to_r),
        axiom_decl(&["Ring", "sub"], Vec::new(), r_binop.clone()),
        axiom_decl(&["Ring", "mul"], Vec::new(), r_binop),
        // Ring laws:
        axiom_decl(
            &["Ring", "add_comm"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &app2(&add, &bvar(1), &bvar(0)),
                    &app2(&add, &bvar(0), &bvar(1)),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "add_assoc"],
            Vec::new(),
            forall_r(
                &["a", "b", "c"],
                eq_u1(
                    &app2(&add, &app2(&add, &bvar(2), &bvar(1)), &bvar(0)),
                    &app2(&add, &bvar(2), &app2(&add, &bvar(1), &bvar(0))),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "zero_add"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&add, &z, &bvar(0)), &bvar(0))),
        ),
        axiom_decl(
            &["Ring", "add_zero"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&add, &bvar(0), &z), &bvar(0))),
        ),
        axiom_decl(
            &["Ring", "mul_comm"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &app2(&mul, &bvar(1), &bvar(0)),
                    &app2(&mul, &bvar(0), &bvar(1)),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "mul_assoc"],
            Vec::new(),
            forall_r(
                &["a", "b", "c"],
                eq_u1(
                    &app2(&mul, &app2(&mul, &bvar(2), &bvar(1)), &bvar(0)),
                    &app2(&mul, &bvar(2), &app2(&mul, &bvar(1), &bvar(0))),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "one_mul"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&mul, &o, &bvar(0)), &bvar(0))),
        ),
        axiom_decl(
            &["Ring", "mul_one"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&mul, &bvar(0), &o), &bvar(0))),
        ),
        axiom_decl(
            &["Ring", "zero_mul"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&mul, &z, &bvar(0)), &z)),
        ),
        axiom_decl(
            &["Ring", "mul_zero"],
            Vec::new(),
            forall_r(&["a"], eq_u1(&app2(&mul, &bvar(0), &z), &z)),
        ),
        axiom_decl(
            &["Ring", "left_distrib"],
            Vec::new(),
            forall_r(
                &["a", "b", "c"],
                eq_u1(
                    &app2(&mul, &bvar(2), &app2(&add, &bvar(1), &bvar(0))),
                    &app2(
                        &add,
                        &app2(&mul, &bvar(2), &bvar(1)),
                        &app2(&mul, &bvar(2), &bvar(0)),
                    ),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "right_distrib"],
            Vec::new(),
            forall_r(
                &["a", "b", "c"],
                eq_u1(
                    &app2(&mul, &app2(&add, &bvar(2), &bvar(1)), &bvar(0)),
                    &app2(
                        &add,
                        &app2(&mul, &bvar(2), &bvar(0)),
                        &app2(&mul, &bvar(1), &bvar(0)),
                    ),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "sub_eq_add_neg"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &app2(&sub, &bvar(1), &bvar(0)),
                    &app2(&add, &bvar(1), &Expr::app(neg.clone(), bvar(0))),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "neg_add_cancel"],
            Vec::new(),
            forall_r(
                &["a"],
                eq_u1(&app2(&add, &Expr::app(neg.clone(), bvar(0)), &bvar(0)), &z),
            ),
        ),
        axiom_decl(
            &["Ring", "neg_zero"],
            Vec::new(),
            eq_u1(&Expr::app(neg.clone(), z.clone()), &z),
        ),
        axiom_decl(
            &["Ring", "neg_neg"],
            Vec::new(),
            forall_r(
                &["a"],
                eq_u1(
                    &Expr::app(neg.clone(), Expr::app(neg.clone(), bvar(0))),
                    &bvar(0),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "neg_add"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &Expr::app(neg.clone(), app2(&add, &bvar(1), &bvar(0))),
                    &app2(
                        &add,
                        &Expr::app(neg.clone(), bvar(1)),
                        &Expr::app(neg.clone(), bvar(0)),
                    ),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "neg_mul"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &app2(&mul, &Expr::app(neg.clone(), bvar(1)), &bvar(0)),
                    &Expr::app(neg.clone(), app2(&mul, &bvar(1), &bvar(0))),
                ),
            ),
        ),
        axiom_decl(
            &["Ring", "mul_neg"],
            Vec::new(),
            forall_r(
                &["a", "b"],
                eq_u1(
                    &app2(&mul, &bvar(1), &Expr::app(neg.clone(), bvar(0))),
                    &Expr::app(neg, app2(&mul, &bvar(1), &bvar(0))),
                ),
            ),
        ),
    ];

    let base = Engine::builder().build_empty();
    let batch = base
        .admit_declarations(&decls, &KVMap::new(), limits)
        .expect("ring axiom environment admission must succeed")
        .into_complete()
        .expect("ring axiom environment must complete");
    batch.engine
}

#[test]
fn ring_cert_symbolic_proofs_admitted_by_k1_and_checker_and_forged_proofs_rejected() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(8 * 1024 * 1024));
    let mut engine = build_ring_engine(limits);
    let axiom_env = RingAxiomEnv::standard_ring_namespace();
    let cfg = PolyFingerprintConfig::default();

    // Symbolic variables x, y, z under `∀ x y z : Ring.R`.
    let var_names = ["x", "y", "z"];
    let var_bvars = vec![bvar(2), bvar(1), bvar(0)];
    let x = PolyExpr::var(0);
    let y = PolyExpr::var(1);
    let z = PolyExpr::var(2);

    let identities: Vec<(&str, PolyExpr, PolyExpr)> = vec![
        (
            "ring_sq_sum",
            PolyExpr::pow(PolyExpr::add(x.clone(), y.clone()), 2),
            PolyExpr::add(
                PolyExpr::add(
                    PolyExpr::pow(x.clone(), 2),
                    PolyExpr::mul(PolyExpr::constant(2), PolyExpr::mul(x.clone(), y.clone())),
                ),
                PolyExpr::pow(y.clone(), 2),
            ),
        ),
        (
            "ring_diff_squares",
            PolyExpr::mul(
                PolyExpr::sub(x.clone(), y.clone()),
                PolyExpr::add(x.clone(), y.clone()),
            ),
            PolyExpr::sub(PolyExpr::pow(x.clone(), 2), PolyExpr::pow(y.clone(), 2)),
        ),
        (
            "ring_cube_sum",
            PolyExpr::pow(PolyExpr::add(x.clone(), y.clone()), 3),
            PolyExpr::add(
                PolyExpr::add(
                    PolyExpr::pow(x.clone(), 3),
                    PolyExpr::mul(
                        PolyExpr::constant(3),
                        PolyExpr::mul(PolyExpr::pow(x.clone(), 2), y.clone()),
                    ),
                ),
                PolyExpr::add(
                    PolyExpr::mul(
                        PolyExpr::constant(3),
                        PolyExpr::mul(x.clone(), PolyExpr::pow(y.clone(), 2)),
                    ),
                    PolyExpr::pow(y.clone(), 3),
                ),
            ),
        ),
        (
            "ring_trivariate_distrib",
            PolyExpr::mul(
                PolyExpr::add(PolyExpr::add(x.clone(), y.clone()), z.clone()),
                PolyExpr::sub(x.clone(), y.clone()),
            ),
            PolyExpr::add(
                PolyExpr::sub(PolyExpr::pow(x.clone(), 2), PolyExpr::pow(y.clone(), 2)),
                PolyExpr::sub(
                    PolyExpr::mul(z.clone(), x.clone()),
                    PolyExpr::mul(z.clone(), y.clone()),
                ),
            ),
        ),
        (
            "ring_neg_cancel",
            PolyExpr::add(
                PolyExpr::neg(PolyExpr::sub(x.clone(), y.clone())),
                PolyExpr::add(x.clone(), PolyExpr::neg(y.clone())),
            ),
            PolyExpr::constant(0),
        ),
        (
            "ring_signed_binomial_mul",
            PolyExpr::mul(
                PolyExpr::sub(
                    PolyExpr::mul(PolyExpr::constant(2), x.clone()),
                    PolyExpr::mul(PolyExpr::constant(3), y.clone()),
                ),
                PolyExpr::add(x.clone(), PolyExpr::mul(PolyExpr::constant(2), y.clone())),
            ),
            PolyExpr::sub(
                PolyExpr::add(
                    PolyExpr::mul(PolyExpr::constant(2), PolyExpr::pow(x.clone(), 2)),
                    PolyExpr::mul(x.clone(), y.clone()),
                ),
                PolyExpr::mul(PolyExpr::constant(6), PolyExpr::pow(y.clone(), 2)),
            ),
        ),
        (
            "ring_assoc_comm_cancel",
            PolyExpr::sub(
                PolyExpr::mul(
                    PolyExpr::mul(x.clone(), y.clone()),
                    PolyExpr::add(z.clone(), PolyExpr::constant(1)),
                ),
                PolyExpr::mul(x.clone(), y.clone()),
            ),
            PolyExpr::mul(y.clone(), PolyExpr::mul(z.clone(), x.clone())),
        ),
        (
            "ring_unit_shift_zero",
            PolyExpr::sub(
                PolyExpr::mul(
                    PolyExpr::add(x.clone(), PolyExpr::constant(1)),
                    PolyExpr::sub(y.clone(), PolyExpr::constant(1)),
                ),
                PolyExpr::sub(
                    PolyExpr::add(
                        PolyExpr::sub(PolyExpr::mul(x.clone(), y.clone()), x.clone()),
                        y.clone(),
                    ),
                    PolyExpr::constant(1),
                ),
            ),
            PolyExpr::constant(0),
        ),
    ];

    // 1. ANTI-TAUTOLOGY CONTROL: `@Eq.refl` MUST be rejected on symbolic `(x + y)^2 = x^2 + 2xy + y^2`.
    let sq_lhs_expr = axiom_env
        .poly_to_expr(&identities[0].1, &var_bvars)
        .expect("encode lhs");
    let sq_rhs_expr = axiom_env
        .poly_to_expr(&identities[0].2, &var_bvars)
        .expect("encode rhs");
    let sq_goal_ty = forall_r(&var_names, eq_u1(&sq_lhs_expr, &sq_rhs_expr));
    let u1 = Level::succ(Level::zero()).expect("level 1");
    let bad_rfl_proof = lam_r(
        &var_names,
        app2(
            &Expr::const_(nm(&["Eq", "refl"]), vec![u1]),
            &c0(&["Ring", "R"]),
            &sq_lhs_expr,
        ),
    );
    let rfl_decl = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: nm(&["RingTest", "rfl_must_fail"]),
            level_params: Vec::new(),
            type_: sq_goal_ty.clone(),
        },
        value: bad_rfl_proof,
        all: Vec::new(),
    });
    let rfl_result = engine.admit_declaration(rfl_decl, &KVMap::new(), limits);
    assert!(
        matches!(rfl_result, Err(EngineAdmissionError::KernelRejected { .. })),
        "expected the kernel to reject reflexivity for the symbolic identity, got {rfl_result:?}"
    );

    // 2. POSITIVE E2E: admit every synthesized certificate proof through Crucible K1 + fln-checker!
    let mut k1_checker_admitted = 0usize;
    let mut first_valid_proof: Option<Expr> = None;

    for (idx, (thm_name, lhs, rhs)) in identities.iter().enumerate() {
        let outcome = prove_poly_equality(
            lhs,
            rhs,
            RingCharacteristic::CharZeroOrUniversal,
            0x04E2_E000_u64.wrapping_add(idx as u64),
            cfg,
            Some((&axiom_env, &var_bvars)),
        );
        let cert = match outcome {
            RingProveOutcome::Certified(c) => c,
            other => panic!("identity `{thm_name}` failed to certify: {other:?}"),
        };
        verify_ring_cert_v1(&cert, cfg.limits).expect("standalone cert verification must pass");
        let body_proof = cert
            .candidate_proof_expr
            .clone()
            .expect("candidate_proof_expr must be synthesized");
        let full_proof = lam_r(&var_names, body_proof);
        if first_valid_proof.is_none() {
            first_valid_proof = Some(full_proof.clone());
        }

        let elhs = axiom_env.poly_to_expr(lhs, &var_bvars).expect("encode lhs");
        let erhs = axiom_env.poly_to_expr(rhs, &var_bvars).expect("encode rhs");
        let goal_ty = forall_r(&var_names, eq_u1(&elhs, &erhs));
        let decl = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: nm(&["RingTest", thm_name]),
                level_params: Vec::new(),
                type_: goal_ty,
            },
            value: full_proof,
            all: Vec::new(),
        });
        let admission = engine
            .admit_declaration(decl, &KVMap::new(), limits)
            .unwrap_or_else(|e| panic!("K1+checker rejected valid proof `{thm_name}`: {e:?}"))
            .into_complete()
            .unwrap_or_else(|e| panic!("K1+checker non-complete for `{thm_name}`: {e:?}"));
        engine = admission.engine;
        k1_checker_admitted += 1;

        // Tampered cert version & normal form negative checks:
        let mut bad_ver = cert.clone();
        bad_ver.version = 99;
        assert_eq!(
            verify_ring_cert_v1(&bad_ver, cfg.limits),
            Err(RingCertError::UnsupportedVersion(99))
        );
    }
    assert_eq!(k1_checker_admitted, identities.len());

    // 3. NEGATIVE CONTROL A: forged proof (valid proof for `(x+y)^2 = x^2+2xy+y^2` submitted
    //    against FALSE claim `(x+y)^2 = x^2+3xy+y^2`) MUST be rejected by K1 + fln-checker!
    let false_rhs = PolyExpr::add(
        PolyExpr::add(
            PolyExpr::pow(x.clone(), 2),
            PolyExpr::mul(PolyExpr::constant(3), PolyExpr::mul(x.clone(), y.clone())),
        ),
        PolyExpr::pow(y.clone(), 2),
    );
    let false_rhs_expr = axiom_env
        .poly_to_expr(&false_rhs, &var_bvars)
        .expect("encode false rhs");
    let forged_decl = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: nm(&["RingTest", "forged_proof_must_reject"]),
            level_params: Vec::new(),
            type_: forall_r(&var_names, eq_u1(&sq_lhs_expr, &false_rhs_expr)),
        },
        value: first_valid_proof.expect("have valid proof"),
        all: Vec::new(),
    });
    let forged = engine.admit_declaration(forged_decl, &KVMap::new(), limits);
    let unsound_accepts = usize::from(matches!(forged, Ok(Outcome::Complete(_))));
    let forged_rejected = matches!(forged, Err(EngineAdmissionError::KernelRejected { .. }));
    assert!(
        forged_rejected,
        "expected the kernel to reject the forged proof, got {forged:?}"
    );

    // 4. NEGATIVE CONTROL B: crafted modular-kernel collision `(2^61 - 1) * x = 0`
    //    must NEVER be accepted (caught by exact normalization -> ExactUnequal)!
    let collision_lhs = PolyExpr::mul(PolyExpr::constant(MERSENNE_61 as i64), x.clone());
    let collision_rhs = PolyExpr::constant(0);
    let collision_outcome = prove_poly_equality(
        &collision_lhs,
        &collision_rhs,
        RingCharacteristic::CharZeroOrUniversal,
        0xC011_1510_u64,
        cfg,
        Some((&axiom_env, &var_bvars)),
    );
    let collision_rejected = matches!(
        collision_outcome,
        RingProveOutcome::ExactUnequal {
            had_fingerprint_collision: true
        }
    );
    assert!(
        collision_rejected,
        "modular-kernel collision (2^61 - 1)*x = 0 must be caught as ExactUnequal, got {collision_outcome:?}"
    );

    // 5. NEGATIVE CONTROL C: O(1) Schwartz-Zippel pruning of unequal claim `(x+y)^2 = x^2+3xy+y^2`.
    let pruned_outcome = prove_poly_equality(
        &identities[0].1,
        &false_rhs,
        RingCharacteristic::CharZeroOrUniversal,
        0x5219_0001_u64,
        cfg,
        Some((&axiom_env, &var_bvars)),
    );
    assert!(
        matches!(pruned_outcome, RingProveOutcome::PrunedUnequal { .. }),
        "unequal polynomial must be pruned in O(1), got {pruned_outcome:?}"
    );

    assert_eq!(unsound_accepts, 0);

    // Emit fln.e2e/2 telemetry line:
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"suite\":\"ring_cert_admission_e2e\",\"bead\":\"fln-rc1218-alien-schwartz-zippel-ring-certs-test-1am4\",\"k1_checker_admitted\":{k1_checker_admitted},\"anti_tautology_rfl_rejected\":true,\"forged_proof_rejected\":{forged_rejected},\"collision_rejected\":{collision_rejected},\"sz_pruned_unequal\":1,\"unsound_accepts\":{unsound_accepts}}}"
    );
}
