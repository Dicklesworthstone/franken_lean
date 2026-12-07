//! End-to-end no-mock verification of `fln-anvil::simp` (§12.1 + §12.2, FL-INV-06):
//!
//! 1. Compiles a real Lean `v4.32.0` `SimpSet` into a canonical `FLNDTREE` V1
//!    CAS `DiscriminationTree`, reloads it via `SimpEngine::from_cached_index`,
//!    and simplifies multi-step `Nat` and multi-sorted `List Nat` → `Nat` terms.
//! 2. Every synthesized pure-`Init.Prelude` proof term (`Eq.trans`, `congrArg`,
//!    `congr`, `Eq.refl`, and rule proof instantiations) crosses BOTH Crucible K1
//!    and the independent checker (`fln-checker`) via `fln::Engine::admit_declaration`.
//! 3. Verifies `simp only` filtering live through the council and verifies
//!    FL-INV-06 forged-conclusion rejection (`KernelRejected`).
//!
//! Honors `FLN_REQUIRE_REFERENCE` (fails closed when the pin is absent).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use fln::{Engine, EngineAdmissionError, EngineAdmissionLimits, KVMap};
use fln_anvil::egraph::TypedExpr;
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
    let id = FVarId(n(&["_simp_fvar", name]));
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
    let decl_name = n(&["NativeSimpProof", thm_name]);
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
fn native_simp_cas_indexed_proofs_cross_k1_and_fln_checker_and_reject_forgeries() {
    let Some(lib) = reference_lib() else {
        eprintln!(
            "SKIP native_simp_cas_indexed_proofs_cross_k1_and_fln_checker_and_reject_forgeries: \
             pinned Reference stdlib ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let env = load_pinned_closure(&lib, &["Init.Data.List.Lemmas"]);
    let engine = Engine::from_environment(env);
    let admit_limits = EngineAdmissionLimits::new(Budget::DEFAULT);

    let nat_ty = c(&["Nat"]);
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

    // Build unified Nat + List Nat SimpSet, compile to FLNDTREE V1 CAS artifact,
    // and load via `SimpEngine::from_cached_index`.
    let mut set = SimpSet::new();
    set.insert(SimpRule {
        name: n(&["Nat", "add_zero"]),
        level_params: Vec::new(),
        lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
        rhs: mv("n"),
        proof: c(&["Nat", "add_zero"]),
        priority: 1000,
    });
    set.insert(SimpRule {
        name: n(&["Nat", "zero_add"]),
        level_params: Vec::new(),
        lhs: app2(c(&["Nat", "add"]), nat(0), mv("n")),
        rhs: mv("n"),
        proof: c(&["Nat", "zero_add"]),
        priority: 1000,
    });
    set.insert(SimpRule {
        name: n(&["Nat", "mul_one"]),
        level_params: Vec::new(),
        lhs: app2(c(&["Nat", "mul"]), mv("n"), nat(1)),
        rhs: mv("n"),
        proof: c(&["Nat", "mul_one"]),
        priority: 1000,
    });
    set.insert(SimpRule {
        name: n(&["Nat", "mul_zero"]),
        level_params: Vec::new(),
        lhs: app2(c(&["Nat", "mul"]), mv("n"), nat(0)),
        rhs: nat(0),
        proof: c(&["Nat", "mul_zero"]),
        priority: 1000,
    });
    set.insert(SimpRule {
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
    set.insert(SimpRule {
        name: n(&["List", "append_nil"]),
        level_params: Vec::new(),
        lhs: app2(list_append.clone(), mv("as"), list_nil.clone()),
        rhs: mv("as"),
        proof: app(
            Expr::const_(n(&["List", "append_nil"]), vec![Level::zero()]),
            nat_ty.clone(),
        ),
        priority: 1000,
    });
    set.insert(SimpRule {
        name: n(&["List", "length_append"]),
        level_params: Vec::new(),
        lhs: app(
            list_length.clone(),
            app2(list_append.clone(), mv("as"), mv("bs")),
        ),
        rhs: app2(
            c(&["Nat", "add"]),
            app(list_length.clone(), mv("as")),
            app(list_length.clone(), mv("bs")),
        ),
        proof: app(
            Expr::const_(n(&["List", "length_append"]), vec![Level::zero()]),
            nat_ty.clone(),
        ),
        priority: 1000,
    });
    set.insert(SimpRule {
        name: n(&["List", "length_nil"]),
        level_params: Vec::new(),
        lhs: app(list_length.clone(), list_nil.clone()),
        rhs: nat(0),
        proof: app(
            Expr::const_(n(&["List", "length_nil"]), vec![Level::zero()]),
            nat_ty.clone(),
        ),
        priority: 1000,
    });

    let cas_artifact = set.compile_index().expect("compile FLNDTREE CAS artifact");
    let simp =
        SimpEngine::from_cached_index(&set, &cas_artifact).expect("load SimpEngine from CAS");
    assert_eq!(simp.index_hash(), cas_artifact.source_hash);

    let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
    let t_list = TypedExpr::new(list_nat_ty.clone(), Level::one());

    // -----------------------------------------------------------------------
    // Case 1: Deep Nat algebraic simplification + forged-claim negative control
    //   ∀ (a b c : Nat), ((a + 0) * 1 + (0 + b)) + (c * 0) = a + b
    // -----------------------------------------------------------------------
    {
        let (fv_a, a_expr) = fv("a");
        let (fv_b, b_expr) = fv("b");
        let (fv_c, c_expr) = fv("c");
        let binders = vec![
            (fv_a, "a", nat_ty.clone()),
            (fv_b, "b", nat_ty.clone()),
            (fv_c, "c", nat_ty.clone()),
        ];

        let mut ctx = SimpContext::new();
        ctx.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(
            c(&["Nat", "mul"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_atom(a_expr.clone(), nat_ty.clone(), Level::one());
        ctx.add_atom(b_expr.clone(), nat_ty.clone(), Level::one());
        ctx.add_atom(c_expr.clone(), nat_ty.clone(), Level::one());

        let lhs = app2(
            c(&["Nat", "add"]),
            app2(
                c(&["Nat", "add"]),
                app2(
                    c(&["Nat", "mul"]),
                    app2(c(&["Nat", "add"]), a_expr.clone(), nat(0)),
                    nat(1),
                ),
                app2(c(&["Nat", "add"]), nat(0), b_expr.clone()),
            ),
            app2(c(&["Nat", "mul"]), c_expr.clone(), nat(0)),
        );
        let expected_rhs = app2(c(&["Nat", "add"]), a_expr.clone(), b_expr.clone());

        let SimpOutcome::Simplified {
            result,
            proof,
            steps,
        } = simp.simplify(&lhs, &ctx, &SimpConfig::default(), &mut || false)
        else {
            panic!("nat_deep_simp: expected Simplified");
        };
        assert_eq!(result, expected_rhs);
        assert_eq!(steps, 5);

        let prop = eq_expr(Level::one(), nat_ty.clone(), lhs.clone(), result);
        let thm_ty = close_forall(&binders, prop);
        let thm_val = close_lam(&binders, proof.clone());
        admit_theorem(&engine, admit_limits, "nat_deep_simp", thm_ty, thm_val)
            .unwrap_or_else(|err| panic!("nat_deep_simp rejected by K1/fln-checker: {err:?}"));

        // FL-INV-06 forged-conclusion negative control: claim `= a + c` with the valid proof.
        let forged_rhs = app2(c(&["Nat", "add"]), a_expr, c_expr);
        let forged_prop = eq_expr(Level::one(), nat_ty.clone(), lhs, forged_rhs);
        let forged_ty = close_forall(&binders, forged_prop);
        let forged_val = close_lam(&binders, proof);
        assert!(
            matches!(
                admit_theorem(
                    &engine,
                    admit_limits,
                    "forged_nat_simp",
                    forged_ty,
                    forged_val
                ),
                Err(EngineAdmissionError::KernelRejected { .. })
            ),
            "FL-INV-06 VIOLATION: forged simp conclusion was NOT rejected by the kernel council!"
        );
    }

    // -----------------------------------------------------------------------
    // Case 2: Multi-sorted List Nat -> Nat cross-sort congruence simplification
    //   ∀ (xs ys : List Nat),
    //     (([] ++ xs) ++ (ys ++ [])).length + (0 + ([] : List Nat).length)
    //       = xs.length + ys.length
    // -----------------------------------------------------------------------
    {
        let (fv_xs, xs_expr) = fv("xs");
        let (fv_ys, ys_expr) = fv("ys");
        let binders = vec![
            (fv_xs, "xs", list_nat_ty.clone()),
            (fv_ys, "ys", list_nat_ty.clone()),
        ];

        let mut ctx = SimpContext::new();
        ctx.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(
            list_append.clone(),
            vec![t_list.clone(), t_list.clone()],
            t_list.clone(),
        );
        ctx.add_head(list_length.clone(), vec![t_list], t_nat);
        ctx.add_atom(xs_expr.clone(), list_nat_ty.clone(), Level::one());
        ctx.add_atom(ys_expr.clone(), list_nat_ty.clone(), Level::one());
        ctx.add_atom(list_nil.clone(), list_nat_ty, Level::one());

        let lhs = app2(
            c(&["Nat", "add"]),
            app(
                list_length.clone(),
                app2(
                    list_append.clone(),
                    app2(list_append.clone(), list_nil.clone(), xs_expr.clone()),
                    app2(list_append.clone(), ys_expr.clone(), list_nil.clone()),
                ),
            ),
            app2(
                c(&["Nat", "add"]),
                nat(0),
                app(list_length.clone(), list_nil.clone()),
            ),
        );
        let expected_rhs = app2(
            c(&["Nat", "add"]),
            app(list_length.clone(), xs_expr.clone()),
            app(list_length.clone(), ys_expr),
        );

        let SimpOutcome::Simplified {
            result,
            proof,
            steps,
        } = simp.simplify(&lhs, &ctx, &SimpConfig::default(), &mut || false)
        else {
            panic!("list_nat_cross_sort_simp: expected Simplified");
        };
        assert_eq!(result, expected_rhs);
        assert_eq!(steps, 6);

        let prop = eq_expr(Level::one(), nat_ty.clone(), lhs, result);
        let thm_ty = close_forall(&binders, prop);
        let thm_val = close_lam(&binders, proof);
        admit_theorem(
            &engine,
            admit_limits,
            "list_nat_cross_sort_simp",
            thm_ty,
            thm_val,
        )
        .unwrap_or_else(|err| {
            panic!("list_nat_cross_sort_simp rejected by K1/fln-checker: {err:?}")
        });

        // Case 3: `simp only [List.nil_append]` simplifies ONLY `[] ++ xs` inside `([] ++ xs).length + 0`.
        let only_lhs = app2(
            c(&["Nat", "add"]),
            app(
                list_length.clone(),
                app2(list_append, list_nil, xs_expr.clone()),
            ),
            nat(0),
        );
        let only_expected = app2(c(&["Nat", "add"]), app(list_length, xs_expr), nat(0));
        let only_rules = BTreeSet::from([n(&["List", "nil_append"])]);
        let only_cfg = SimpConfig {
            only: true,
            ..SimpConfig::default()
        };
        let SimpOutcome::Simplified {
            result: only_res,
            proof: only_proof,
            steps: only_steps,
        } = simp.simplify_only(&only_lhs, &ctx, &only_cfg, &only_rules, &mut || false)
        else {
            panic!("simp_only_subset: expected Simplified");
        };
        assert_eq!(only_res, only_expected);
        assert_eq!(only_steps, 1);

        let only_prop = eq_expr(Level::one(), nat_ty, only_lhs, only_res);
        let only_ty = close_forall(&binders, only_prop);
        let only_val = close_lam(&binders, only_proof);
        admit_theorem(&engine, admit_limits, "simp_only_subset", only_ty, only_val)
            .unwrap_or_else(|err| panic!("simp_only_subset rejected by K1/fln-checker: {err:?}"));
    }
}
