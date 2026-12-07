//! End-to-end no-mock verification of `fln-anvil::grind` (§12.6) and
//! `fln-anvil::portfolio` (§12.7) against pinned Lean `v4.32.0` through BOTH
//! Crucible K1 (`fln-kernel`) and the independent checker (`fln-checker`) via
//! `fln::Engine::admit_declaration`:
//!
//! 1. Multi-theory `grind` fusing `NormNumTheoryHook` (`2 * 3 + 1 = 7`),
//!    local equality hypothesis `h : f (a + 0) = b`, and `Nat.add_zero` under
//!    congruence closure (`∀ f a b, f (a + 0) = b → f a + (2 * 3 + 1) = b + 7`),
//!    plus FL-INV-06 forged-conclusion rejection (`KernelRejected`).
//! 2. Multi-sorted `grind` fusing `SimpEngine::from_loaded_index` (zero-recompile
//!    `FLNDTREE` CAS fast path), `NormNumTheoryHook`, and `egraph` AC rules over
//!    `List Nat → Nat`:
//!    `∀ xs ys, (([] ++ xs) ++ ys).length + (3 * 4) = 12 + (ys.length + xs.length)`.
//! 3. Ground decidable propositions (`2 * 3 + 1 < 10`, `¬(10 = 11)`) closed
//!    directly by `GrindEngine::grind`.
//! 4. Empty-`SimpContext` equality transitivity (`∀ a b c, a = b → b = c → a = c`).
//! 5. Speculative `portfolio::race_with_report` (`FirstSuccess` & `ShortestProof`,
//!    FL-INV-01 sequential-vs-parallel report identity) racing real `norm_num`,
//!    `simp`, and `grind` lanes with live K1 + `fln-checker` admission of winners.
//!
//! Honors `FLN_REQUIRE_REFERENCE` (fails closed when the pin is absent).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use fln::{Engine, EngineAdmissionError, EngineAdmissionLimits, KVMap};
use fln_anvil::egraph::TypedExpr;
use fln_anvil::grind::{GrindConfig, GrindEngine, GrindHypothesis, GrindOutcome, GrindRewriteRule};
use fln_anvil::norm_num::{NormNumEvalOutcome, NormNumLimits, NormNumValue, evaluate_with_cancel};
use fln_anvil::portfolio::{
    PortfolioConfig, PortfolioLaneOutcome, PortfolioLaneStatus, PortfolioOutcome, RacingPolicy,
    race_with_report,
};
use fln_anvil::simp::{SimpConfig, SimpContext, SimpEngine, SimpOutcome, SimpRule, SimpSet};
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::constants::{ConstantVal, TheoremVal};
use fln_env::environment::Environment;
use fln_kernel::Declaration;
use fln_kernel::verdict::Budget;
use fln_olean::decl::{ChainLimits, DeclDecoder, decode_chain_constants_from_parts};
use fln_olean::region::{OleanView, WalkBudget};

fn reference_lib() -> Option<PathBuf> {
    let tag = fln_olean::format::PIN_TAG;
    if let Some(dir) = std::env::var_os("FLN_REFERENCE_LIB") {
        let p = PathBuf::from(dir);
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Some(bin) = std::env::var_os("FLN_REFERENCE_LEAN") {
        let p = PathBuf::from(bin);
        if let Some(root) = p.parent().and_then(|parent| parent.parent()) {
            let candidate = root.join("lib/lean");
            if candidate.is_dir() {
                return Some(candidate);
            }
        }
    }
    if let Some(elan) = std::env::var_os("ELAN_HOME") {
        let p = PathBuf::from(elan)
            .join("toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("lib/lean");
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let p = PathBuf::from(home)
            .join(".elan/toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("lib/lean");
        if p.is_dir() {
            return Some(p);
        }
    }
    assert!(
        std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set, but pinned Reference stdlib ({tag}) was not found"
    );
    None
}

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn c(parts: &[&str]) -> Expr {
    Expr::const_(n(parts), Vec::new())
}

fn app(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}

fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    app(app(f, a), b)
}

fn app3(f: Expr, a: Expr, b: Expr, d: Expr) -> Expr {
    app(app2(f, a, b), d)
}

fn nat(v: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(v)))
}

fn mv(name: &str) -> Expr {
    Expr::mvar(MVarId(n(&[name])))
}

fn fv(name: &str) -> (FVarId, Expr) {
    let id = FVarId(n(&["_grind_fvar", name]));
    (id.clone(), Expr::fvar(id))
}

fn eq_expr(level: Level, ty: Expr, lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n(&["Eq"]), vec![level]), ty, lhs, rhs)
}

fn close_forall(binders: &[(FVarId, &str, Expr)], mut body: Expr) -> Expr {
    for (fvar, name, ty) in binders.iter().rev() {
        body = body.abstract_fvar(fvar, 0).expect("abstract fvar in type");
        body = Expr::forall_e(n(&[name]), ty.clone(), body, BinderInfo::Default);
    }
    body
}

fn close_lam(binders: &[(FVarId, &str, Expr)], mut body: Expr) -> Expr {
    for (fvar, name, ty) in binders.iter().rev() {
        body = body.abstract_fvar(fvar, 0).expect("abstract fvar in proof");
        body = Expr::lam(n(&[name]), ty.clone(), body, BinderInfo::Default);
    }
    body
}

fn load_pinned_closure(lib: &Path, roots: &[&str]) -> Environment {
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut stack: Vec<(String, bool)> = roots
        .iter()
        .map(|module| ((*module).to_owned(), false))
        .collect();

    while let Some((module, expanded)) = stack.pop() {
        if expanded {
            order.push(module);
            continue;
        }
        if !visited.insert(module.clone()) {
            continue;
        }
        let rel = module.replace('.', "/");
        let path = lib.join(format!("{rel}.olean"));
        let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let view =
            OleanView::parse(&bytes).unwrap_or_else(|e| panic!("parse {}: {e}", path.display()));
        let header = view
            .module_data(WalkBudget::default())
            .unwrap_or_else(|e| panic!("module_data {}: {e}", path.display()));
        let imports: Vec<String> = header
            .imports
            .iter()
            .map(|imp| imp.module.to_display_string())
            .collect();
        stack.push((module, true));
        for imp in imports {
            if !visited.contains(&imp) {
                stack.push((imp, false));
            }
        }
    }

    let mut env = Environment::new();
    for module in order {
        let rel = module.replace('.', "/");
        let pub_path = lib.join(format!("{rel}.olean"));
        let srv_path = lib.join(format!("{rel}.olean.server"));
        let prv_path = lib.join(format!("{rel}.olean.private"));
        let exported = std::fs::read(&pub_path).expect("read .olean");
        let infos = if srv_path.is_file() && prv_path.is_file() {
            let server = std::fs::read(&srv_path).expect("read .olean.server");
            let private = std::fs::read(&prv_path).expect("read .olean.private");
            let total = exported.len() + server.len() + private.len();
            decode_chain_constants_from_parts(&exported, &server, &private, ChainLimits::new(total))
                .unwrap_or_else(|e| panic!("decode chain {module}: {e}"))
                .constants
        } else {
            let view = OleanView::parse(&exported).expect("parse .olean");
            DeclDecoder::new(&view, WalkBudget::default())
                .decode_module_constants()
                .unwrap_or_else(|e| panic!("decode {module}: {e}"))
        };
        for info in infos {
            if !env.contains(info.name()) {
                env = env.add_decl(info).expect("add pinned constant");
            }
        }
    }
    env
}

fn admit_theorem(
    engine: &Engine,
    limits: EngineAdmissionLimits,
    thm_name: &str,
    ty: Expr,
    proof: Expr,
) -> Result<(), EngineAdmissionError> {
    let decl_name = n(&["NativeGrindPortfolioProof", thm_name]);
    let decl = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: decl_name.clone(),
            level_params: Vec::new(),
            type_: ty,
        },
        value: proof,
        all: vec![decl_name],
    });
    match engine.admit_declaration(decl, &KVMap::new(), limits) {
        Ok(Outcome::Complete(_)) => Ok(()),
        Err(err) => Err(err),
        other => panic!("unexpected admission outcome for {thm_name}: {other:?}"),
    }
}

#[test]
fn native_grind_and_portfolio_proofs_cross_k1_and_fln_checker_and_reject_forgeries() {
    let Some(lib) = reference_lib() else {
        eprintln!(
            "SKIP native_grind_and_portfolio_proofs_cross_k1_and_fln_checker_and_reject_forgeries: \
             pinned Reference stdlib ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let env = load_pinned_closure(&lib, &["Init.Data.List.Lemmas"]);
    let engine = Engine::from_environment(env);
    let admit_limits = EngineAdmissionLimits::new(Budget::DEFAULT);

    let nat_ty = c(&["Nat"]);
    let nat_to_nat = Expr::forall_e(
        n(&["_"]),
        nat_ty.clone(),
        nat_ty.clone(),
        BinderInfo::Default,
    );
    let list_nat_ty = app(
        Expr::const_(n(&["List"]), vec![Level::zero()]),
        nat_ty.clone(),
    );
    let list_nil = app(
        Expr::const_(n(&["List", "nil"]), vec![Level::zero()]),
        nat_ty.clone(),
    );
    let list_append = app(
        Expr::const_(n(&["List", "append"]), vec![Level::zero()]),
        nat_ty.clone(),
    );
    let list_length = app(
        Expr::const_(n(&["List", "length"]), vec![Level::zero()]),
        nat_ty.clone(),
    );
    let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
    let t_list = TypedExpr::new(list_nat_ty.clone(), Level::one());

    let grind = GrindEngine::with_default_hooks();

    // -----------------------------------------------------------------------
    // Case 1: Multi-theory `grind` (NormNumTheoryHook + egraph + hypothesis)
    //   ∀ (f : Nat → Nat) (a b : Nat), f (a + 0) = b → f a + (2 * 3 + 1) = b + 7
    // -----------------------------------------------------------------------
    let (fv_f, f_expr) = fv("f");
    let (fv_a, a_expr) = fv("a");
    let (fv_b, b_expr) = fv("b");
    let (fv_h, h_expr) = fv("h");

    let hyp_lhs = app(
        f_expr.clone(),
        app2(c(&["Nat", "add"]), a_expr.clone(), nat(0)),
    );
    let hyp_ty = eq_expr(
        Level::one(),
        nat_ty.clone(),
        hyp_lhs.clone(),
        b_expr.clone(),
    );

    let goal_lhs = app2(
        c(&["Nat", "add"]),
        app(f_expr.clone(), a_expr.clone()),
        app2(
            c(&["Nat", "add"]),
            app2(c(&["Nat", "mul"]), nat(2), nat(3)),
            nat(1),
        ),
    );
    let goal_rhs = app2(c(&["Nat", "add"]), b_expr.clone(), nat(7));
    let goal1 = eq_expr(
        Level::one(),
        nat_ty.clone(),
        goal_lhs.clone(),
        goal_rhs.clone(),
    );

    let mut ctx1 = SimpContext::new();
    ctx1.add_head(
        c(&["Nat", "add"]),
        vec![t_nat.clone(), t_nat.clone()],
        t_nat.clone(),
    );
    ctx1.add_head(
        c(&["Nat", "mul"]),
        vec![t_nat.clone(), t_nat.clone()],
        t_nat.clone(),
    );
    ctx1.add_head(f_expr.clone(), vec![t_nat.clone()], t_nat.clone());
    ctx1.add_atom(a_expr.clone(), nat_ty.clone(), Level::one());
    ctx1.add_atom(b_expr.clone(), nat_ty.clone(), Level::one());

    let hyps1 = vec![GrindHypothesis {
        name: n(&["h"]),
        lhs: hyp_lhs,
        rhs: b_expr.clone(),
        proof: h_expr,
    }];
    let rules1 = vec![GrindRewriteRule {
        name: n(&["Nat", "add_zero"]),
        lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
        rhs: mv("n"),
        proof_head: c(&["Nat", "add_zero"]),
        bidirectional: false,
    }];

    let GrindOutcome::Proved { proof: body1 } = grind.grind(
        &goal1,
        &ctx1,
        None,
        &hyps1,
        &rules1,
        &GrindConfig::default(),
        &mut || false,
    ) else {
        panic!("expected multi-theory grind to prove Case 1");
    };

    let binders1 = [
        (fv_f, "f", nat_to_nat),
        (fv_a, "a", nat_ty.clone()),
        (fv_b, "b", nat_ty.clone()),
        (fv_h, "h", hyp_ty),
    ];
    let thm_ty1 = close_forall(&binders1, goal1.clone());
    let thm_proof1 = close_lam(&binders1, body1.clone());
    admit_theorem(
        &engine,
        admit_limits,
        "multi_theory_norm_num_egraph",
        thm_ty1,
        thm_proof1.clone(),
    )
    .expect("Case 1 multi-theory grind proof must pass K1 + fln-checker");

    // FL-INV-06 forged-conclusion negative control: claim `= b + 8` with the same proof.
    let forged_goal = eq_expr(
        Level::one(),
        nat_ty.clone(),
        goal_lhs,
        app2(c(&["Nat", "add"]), b_expr, nat(8)),
    );
    let forged_ty = close_forall(&binders1, forged_goal);
    assert!(
        matches!(
            admit_theorem(
                &engine,
                admit_limits,
                "forged_grind_claim",
                forged_ty,
                thm_proof1
            ),
            Err(EngineAdmissionError::KernelRejected { .. })
        ),
        "FL-INV-06 violation: forged grind claim must be rejected by K1"
    );

    // -----------------------------------------------------------------------
    // Case 2: Multi-sorted `grind` (SimpEngine::from_loaded_index + NormNum + egraph AC)
    //   ∀ (xs ys : List Nat), (([] ++ xs) ++ ys).length + (3 * 4) = 12 + (ys.length + xs.length)
    // -----------------------------------------------------------------------
    let mut simp_set = SimpSet::new();
    simp_set.insert(SimpRule {
        name: n(&["List", "nil_append"]),
        level_params: Vec::new(),
        lhs: app2(list_append.clone(), list_nil.clone(), mv("as")),
        rhs: mv("as"),
        proof: app(
            Expr::const_(n(&["List", "nil_append"]), vec![Level::zero()]),
            nat_ty.clone(),
        ),
        priority: 1000,
    });
    simp_set.insert(SimpRule {
        name: n(&["Nat", "add_zero"]),
        level_params: Vec::new(),
        lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
        rhs: mv("n"),
        proof: c(&["Nat", "add_zero"]),
        priority: 1000,
    });
    // Exercise the zero-recompile `CompiledDTree` CAS fast path (`from_loaded_index`).
    let cas_artifact = simp_set.compile_index().expect("compile FLNDTREE CAS");
    let compiled = cas_artifact.load().expect("load CompiledDTree");
    let simp = SimpEngine::from_loaded_index(&simp_set, compiled, cas_artifact.source_hash)
        .expect("build SimpEngine from pre-decoded CompiledDTree");

    let (fv_xs, xs_expr) = fv("xs");
    let (fv_ys, ys_expr) = fv("ys");

    let mut ctx2 = SimpContext::new();
    ctx2.add_head(
        c(&["Nat", "add"]),
        vec![t_nat.clone(), t_nat.clone()],
        t_nat.clone(),
    );
    ctx2.add_head(
        c(&["Nat", "mul"]),
        vec![t_nat.clone(), t_nat.clone()],
        t_nat.clone(),
    );
    ctx2.add_head(
        list_append.clone(),
        vec![t_list.clone(), t_list.clone()],
        t_list.clone(),
    );
    ctx2.add_head(list_length.clone(), vec![t_list], t_nat.clone());
    ctx2.add_atom(list_nil.clone(), list_nat_ty.clone(), Level::one());
    ctx2.add_atom(xs_expr.clone(), list_nat_ty.clone(), Level::one());
    ctx2.add_atom(ys_expr.clone(), list_nat_ty.clone(), Level::one());

    let lhs2 = app2(
        c(&["Nat", "add"]),
        app(
            list_length.clone(),
            app2(
                list_append.clone(),
                app2(list_append.clone(), list_nil, xs_expr.clone()),
                ys_expr.clone(),
            ),
        ),
        app2(c(&["Nat", "mul"]), nat(3), nat(4)),
    );
    let rhs2 = app2(
        c(&["Nat", "add"]),
        nat(12),
        app2(
            c(&["Nat", "add"]),
            app(list_length.clone(), ys_expr.clone()),
            app(list_length.clone(), xs_expr.clone()),
        ),
    );
    let goal2 = eq_expr(Level::one(), nat_ty.clone(), lhs2, rhs2);
    let rules2 = vec![
        GrindRewriteRule {
            name: n(&["List", "length_append"]),
            lhs: app(list_length.clone(), app2(list_append, mv("as"), mv("bs"))),
            rhs: app2(
                c(&["Nat", "add"]),
                app(list_length.clone(), mv("as")),
                app(list_length, mv("bs")),
            ),
            proof_head: app(
                Expr::const_(n(&["List", "length_append"]), vec![Level::zero()]),
                nat_ty.clone(),
            ),
            bidirectional: false,
        },
        GrindRewriteRule {
            name: n(&["Nat", "add_comm"]),
            lhs: app2(c(&["Nat", "add"]), mv("x"), mv("y")),
            rhs: app2(c(&["Nat", "add"]), mv("y"), mv("x")),
            proof_head: c(&["Nat", "add_comm"]),
            bidirectional: true,
        },
    ];

    let GrindOutcome::Proved { proof: body2 } = grind.grind(
        &goal2,
        &ctx2,
        Some(&simp),
        &[],
        &rules2,
        &GrindConfig::default(),
        &mut || false,
    ) else {
        panic!("expected multi-sorted simp+norm_num+egraph grind to prove Case 2");
    };
    let binders2 = [
        (fv_xs, "xs", list_nat_ty.clone()),
        (fv_ys, "ys", list_nat_ty),
    ];
    admit_theorem(
        &engine,
        admit_limits,
        "multisorted_simp_norm_num_egraph",
        close_forall(&binders2, goal2),
        close_lam(&binders2, body2),
    )
    .expect("Case 2 multi-sorted grind proof must pass K1 + fln-checker");

    // -----------------------------------------------------------------------
    // Case 3: Ground decidable propositions closed directly by `grind`
    // -----------------------------------------------------------------------
    let prop_lt = app2(
        c(&["Nat", "lt"]),
        app2(
            c(&["Nat", "add"]),
            app2(c(&["Nat", "mul"]), nat(2), nat(3)),
            nat(1),
        ),
        nat(10),
    );
    let GrindOutcome::Proved { proof: proof_lt } = grind.grind(
        &prop_lt,
        &SimpContext::new(),
        None,
        &[],
        &[],
        &GrindConfig::default(),
        &mut || false,
    ) else {
        panic!("expected grind to prove `2 * 3 + 1 < 10`");
    };
    admit_theorem(&engine, admit_limits, "ground_nat_lt", prop_lt, proof_lt)
        .expect("Case 3a ground Nat.lt proof must pass K1 + fln-checker");

    let prop_ne = app(
        c(&["Not"]),
        eq_expr(Level::one(), nat_ty.clone(), nat(10), nat(11)),
    );
    let GrindOutcome::Proved { proof: proof_ne } = grind.grind(
        &prop_ne,
        &SimpContext::new(),
        None,
        &[],
        &[],
        &GrindConfig::default(),
        &mut || false,
    ) else {
        panic!("expected grind to prove `¬(10 = 11)`");
    };
    admit_theorem(
        &engine,
        admit_limits,
        "ground_nat_not_eq",
        prop_ne,
        proof_ne,
    )
    .expect("Case 3b ground ¬(10 = 11) proof must pass K1 + fln-checker");

    // -----------------------------------------------------------------------
    // Case 4: Empty-`SimpContext` equality transitivity
    //   ∀ (x y z : Nat), x = y → y = z → x = z
    // -----------------------------------------------------------------------
    {
        let (fv_x, x_expr) = fv("x");
        let (fv_y, y_expr) = fv("y");
        let (fv_z, z_expr) = fv("z");
        let (fv_h1, h1_expr) = fv("hxy");
        let (fv_h2, h2_expr) = fv("hyz");
        let h1_ty = eq_expr(Level::one(), nat_ty.clone(), x_expr.clone(), y_expr.clone());
        let h2_ty = eq_expr(Level::one(), nat_ty.clone(), y_expr.clone(), z_expr.clone());
        let goal4 = eq_expr(Level::one(), nat_ty.clone(), x_expr.clone(), z_expr.clone());
        let hyps4 = vec![
            GrindHypothesis {
                name: n(&["hxy"]),
                lhs: x_expr,
                rhs: y_expr.clone(),
                proof: h1_expr,
            },
            GrindHypothesis {
                name: n(&["hyz"]),
                lhs: y_expr,
                rhs: z_expr,
                proof: h2_expr,
            },
        ];
        let GrindOutcome::Proved { proof: body4 } = grind.grind(
            &goal4,
            &SimpContext::new(),
            None,
            &hyps4,
            &[],
            &GrindConfig::default(),
            &mut || false,
        ) else {
            panic!("expected empty-context grind to prove transitivity");
        };
        let binders4 = [
            (fv_x, "x", nat_ty.clone()),
            (fv_y, "y", nat_ty.clone()),
            (fv_z, "z", nat_ty.clone()),
            (fv_h1, "hxy", h1_ty),
            (fv_h2, "hyz", h2_ty),
        ];
        admit_theorem(
            &engine,
            admit_limits,
            "empty_context_transitivity",
            close_forall(&binders4, goal4),
            close_lam(&binders4, body4),
        )
        .expect("Case 4 empty-context transitivity must pass K1 + fln-checker");
    }

    // -----------------------------------------------------------------------
    // Case 5: Speculative `portfolio::race_with_report` racing real `norm_num`,
    //         `simp`, and `grind` lanes with FL-INV-01 seq/par parity + K1 check
    // -----------------------------------------------------------------------
    {
        let (fv_p, p_expr) = fv("p");
        let lhs5 = app2(
            c(&["Nat", "add"]),
            app2(c(&["Nat", "add"]), p_expr.clone(), nat(0)),
            nat(0),
        );
        let goal5 = eq_expr(Level::one(), nat_ty.clone(), lhs5.clone(), p_expr.clone());
        let mut ctx5 = SimpContext::new();
        ctx5.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat,
        );
        ctx5.add_atom(p_expr.clone(), nat_ty.clone(), Level::one());

        let lane_norm_num = |cancel: &dyn Fn() -> bool| -> PortfolioLaneOutcome {
            let mut c_fn = || cancel();
            match evaluate_with_cancel(&goal5, NormNumLimits::default(), &mut c_fn) {
                NormNumEvalOutcome::Normalized(rep) if rep.value == NormNumValue::Prop(true) => rep
                    .proof
                    .map_or(PortfolioLaneOutcome::Failed, PortfolioLaneOutcome::Proved),
                NormNumEvalOutcome::Inconclusive(_) => PortfolioLaneOutcome::Inconclusive,
                _ => PortfolioLaneOutcome::Failed,
            }
        };
        let lane_simp = |cancel: &dyn Fn() -> bool| -> PortfolioLaneOutcome {
            let mut c_fn = || cancel();
            match simp.simplify(&lhs5, &ctx5, &SimpConfig::default(), &mut c_fn) {
                SimpOutcome::Simplified { result, proof, .. } if result == p_expr => {
                    PortfolioLaneOutcome::Proved(proof)
                }
                SimpOutcome::Inconclusive { .. } => PortfolioLaneOutcome::Inconclusive,
                _ => PortfolioLaneOutcome::Failed,
            }
        };
        let lane_grind = |cancel: &dyn Fn() -> bool| -> PortfolioLaneOutcome {
            let mut c_fn = || cancel();
            match grind.grind(
                &goal5,
                &ctx5,
                Some(&simp),
                &[],
                &[],
                &GrindConfig::default(),
                &mut c_fn,
            ) {
                GrindOutcome::Proved { proof } => PortfolioLaneOutcome::Proved(proof),
                GrindOutcome::Inconclusive { .. } => PortfolioLaneOutcome::Inconclusive,
                _ => PortfolioLaneOutcome::Failed,
            }
        };

        type PortfolioLane<'a> = &'a (dyn Fn(&dyn Fn() -> bool) -> PortfolioLaneOutcome + Sync);
        let lanes: [PortfolioLane<'_>; 3] = [&lane_norm_num, &lane_simp, &lane_grind];
        let wrappers: Vec<_> = lanes
            .iter()
            .map(|lane| move |cancel: &dyn Fn() -> bool| lane(cancel))
            .collect();

        for policy in [RacingPolicy::FirstSuccess, RacingPolicy::ShortestProof] {
            let seq = race_with_report(
                &wrappers,
                PortfolioConfig {
                    policy,
                    parallel: false,
                },
                &|| false,
            );
            let par = race_with_report(
                &wrappers,
                PortfolioConfig {
                    policy,
                    parallel: true,
                },
                &|| false,
            );
            assert_eq!(
                par, seq,
                "FL-INV-01 violation: parallel portfolio report differed from sequential for {policy:?}"
            );
            let PortfolioOutcome::Winner { index, proof } = par.outcome else {
                panic!(
                    "expected portfolio winner for {policy:?}, got {:?}",
                    par.outcome
                );
            };
            assert_eq!(
                index, 1,
                "lane 1 (`simp`) must win deterministically for {policy:?}"
            );
            if policy == RacingPolicy::FirstSuccess {
                assert_eq!(par.lane_statuses[0], PortfolioLaneStatus::Failed);
                assert_eq!(par.lane_statuses[2], PortfolioLaneStatus::Superseded);
            }
            let binders5 = [(fv_p.clone(), "p", nat_ty.clone())];
            let thm_name = match policy {
                RacingPolicy::FirstSuccess => "portfolio_first_success_winner",
                RacingPolicy::ShortestProof => "portfolio_shortest_proof_winner",
            };
            admit_theorem(
                &engine,
                admit_limits,
                thm_name,
                close_forall(&binders5, goal5.clone()),
                close_lam(&binders5, proof),
            )
            .expect("portfolio winner proof must pass K1 + fln-checker");
        }
    }
}
