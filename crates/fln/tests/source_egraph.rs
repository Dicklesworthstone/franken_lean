//! End-to-end no-mock verification of `fln-anvil::egraph` (§12.3, FL-INV-06):
//!
//! 1. Synthesized pure-`Init.Prelude` Lean `Expr` proof terms from
//!    `fln_anvil::egraph` (equality saturation -> `EGraphCertificate` ->
//!    `FLNEGRPH` encode/decode -> `check_certificate` -> `synthesize_proof`)
//!    cross BOTH Crucible K1 and the independent checker (`fln-checker`) via
//!    `fln::Engine::admit_declaration` against the real pinned Lean v4.32.0
//!    `Init` environment:
//!    - Pure polymorphic congruence closure with local equality hypotheses
//!      (`∀ (A : Type) (f : A → A) (g : A → A → A) (a b c d : A), a = b → f a = c → g c b = d → g (f b) a = d`,
//!      plus reverse direction requiring proof-forest rerooting & `Eq.symm`).
//!    - `Nat` algebraic equality saturation (`Nat.add_comm`, `Nat.add_assoc`,
//!      `Nat.add_zero`, `Nat.mul_add`, `Nat.mul_comm`) under congruence.
//!    - Multi-sorted cross-type congruence over `List Nat` and `Nat`
//!      (`List.nil_append`, `List.length_append`, `Nat.add_comm`).
//! 2. Negative controls (FL-INV-06): forged conclusion claims using a valid
//!    synthesized proof are rejected by BOTH K1 and `fln-checker`; tampered or
//!    version-drifted certificates are rejected before proof synthesis.
//!
//! Honors `FLN_REQUIRE_REFERENCE` (fails closed when the pin is absent).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use fln::{Engine, EngineAdmissionError, EngineAdmissionLimits, KVMap};
use fln_anvil::egraph::{
    EGRAPH_CERTIFICATE_VERSION, EGraphCertificateError, EGraphLimits, EGraphProofError,
    EGraphProveOutcome, EGraphRule, GroundTerm, Pattern, SymbolSignature, TypedExpr,
    check_certificate, decode_certificate, encode_certificate, prove_equality, synthesize_proof,
};
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, NatLit};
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

fn arrow(dom: Expr, cod: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), dom, cod, BinderInfo::Default)
}

fn eq_expr(level: Level, ty: Expr, lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n(&["Eq"]), vec![level]), ty, lhs, rhs)
}

fn fv(name: &str) -> (FVarId, Expr) {
    let id = FVarId(n(&["_egraph_fvar", name]));
    (id.clone(), Expr::fvar(id))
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

fn atom(name: &str) -> GroundTerm {
    GroundTerm::atom(n(&[name]))
}

fn gapp(head: &str, args: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::app(n(&[head]), args)
}

fn pvar(v: u32) -> Pattern {
    Pattern::Var(v)
}

fn pconst(name: &str) -> Pattern {
    Pattern::constant(n(&[name]))
}

fn papp(head: &str, args: Vec<Pattern>) -> Pattern {
    Pattern::app(n(&[head]), args)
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
    let decl_name = n(&["EGraphProof", thm_name]);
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
fn egraph_synthesized_proofs_cross_both_k1_and_independent_checker_and_reject_forgeries() {
    let Some(lib) = reference_lib() else {
        eprintln!(
            "SKIP egraph_synthesized_proofs_cross_both_k1_and_independent_checker_and_reject_forgeries: \
             pinned Reference stdlib ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let env = load_pinned_closure(&lib, &["Init.Data.List.Lemmas"]);
    let engine = Engine::from_environment(env);
    let admit_limits = EngineAdmissionLimits::new(Budget::DEFAULT);
    let eg_limits = EGraphLimits::default();

    // -----------------------------------------------------------------------
    // Family 1: Pure polymorphic congruence closure with local hypotheses
    //   ∀ (A : Type) (f : A → A) (g : A → A → A) (a b c d : A),
    //     a = b → f a = c → g c b = d → g (f b) a = d
    //   (and reverse direction `d = g (f b) a`).
    // -----------------------------------------------------------------------
    {
        let (fv_ty, ty_a) = fv("A");
        let (fv_f, f_expr) = fv("f");
        let (fv_g, g_expr) = fv("g");
        let (fv_a, a_expr) = fv("a");
        let (fv_b, b_expr) = fv("b");
        let (fv_c, c_expr) = fv("c");
        let (fv_d, d_expr) = fv("d");
        let (fv_h1, h1_expr) = fv("h1");
        let (fv_h2, h2_expr) = fv("h2");
        let (fv_h3, h3_expr) = fv("h3");

        let binders = vec![
            (fv_ty, "A", Expr::sort(Level::one())),
            (fv_f, "f", arrow(ty_a.clone(), ty_a.clone())),
            (
                fv_g,
                "g",
                arrow(ty_a.clone(), arrow(ty_a.clone(), ty_a.clone())),
            ),
            (fv_a, "a", ty_a.clone()),
            (fv_b, "b", ty_a.clone()),
            (fv_c, "c", ty_a.clone()),
            (fv_d, "d", ty_a.clone()),
            (
                fv_h1,
                "h1",
                eq_expr(Level::one(), ty_a.clone(), a_expr.clone(), b_expr.clone()),
            ),
            (
                fv_h2,
                "h2",
                eq_expr(
                    Level::one(),
                    ty_a.clone(),
                    app(f_expr.clone(), a_expr.clone()),
                    c_expr.clone(),
                ),
            ),
            (
                fv_h3,
                "h3",
                eq_expr(
                    Level::one(),
                    ty_a.clone(),
                    app2(g_expr.clone(), c_expr.clone(), b_expr.clone()),
                    d_expr.clone(),
                ),
            ),
        ];

        let rules = vec![
            EGraphRule::ground(n(&["h1"]), atom("a"), atom("b"), Some(h1_expr)),
            EGraphRule::ground(
                n(&["h2"]),
                gapp("f", vec![atom("a")]),
                atom("c"),
                Some(h2_expr),
            ),
            EGraphRule::ground(
                n(&["h3"]),
                gapp("g", vec![atom("c"), atom("b")]),
                atom("d"),
                Some(h3_expr),
            ),
        ];

        let ta = TypedExpr::new(ty_a.clone(), Level::one());
        let mut sigs = BTreeMap::new();
        sigs.insert(
            n(&["a"]),
            SymbolSignature::atom(a_expr, ty_a.clone(), Level::one()),
        );
        sigs.insert(
            n(&["b"]),
            SymbolSignature::atom(b_expr, ty_a.clone(), Level::one()),
        );
        sigs.insert(
            n(&["c"]),
            SymbolSignature::atom(c_expr, ty_a.clone(), Level::one()),
        );
        sigs.insert(
            n(&["d"]),
            SymbolSignature::atom(d_expr, ty_a.clone(), Level::one()),
        );
        sigs.insert(
            n(&["f"]),
            SymbolSignature::function(f_expr, vec![ta.clone()], ta.clone()),
        );
        sigs.insert(
            n(&["g"]),
            SymbolSignature::function(g_expr, vec![ta.clone(), ta.clone()], ta),
        );

        let lhs = gapp("g", vec![gapp("f", vec![atom("b")]), atom("a")]);
        let rhs = atom("d");

        for (label, gl, gr) in [
            ("poly_congr_fwd", &lhs, &rhs),
            ("poly_congr_rev", &rhs, &lhs),
        ] {
            let EGraphProveOutcome::Proved { certificate, .. } = prove_equality(&rules, gl, gr)
            else {
                panic!("{label}: expected Proved");
            };
            let bytes = encode_certificate(&certificate).expect("encode cert");
            let decoded = decode_certificate(&bytes).expect("decode cert");
            check_certificate(&rules, gl, gr, &decoded).expect("replay cert");
            let synth = synthesize_proof(&rules, &sigs, gl, gr, &decoded, eg_limits, &mut || false)
                .expect("synthesize proof");

            let thm_ty = close_forall(&binders, synth.eq_prop);
            let thm_val = close_lam(&binders, synth.proof);
            admit_theorem(&engine, admit_limits, label, thm_ty, thm_val)
                .unwrap_or_else(|err| panic!("{label} rejected by K1/fln-checker: {err:?}"));
        }
    }

    // -----------------------------------------------------------------------
    // Family 2: Nat AC + identity + distributivity equality saturation
    //   1. f ((a + 0) + (b + c)) = f (c + (b + a))
    //   2. f (a * (b + c) + 0)   = f (c * a + a * b)
    // -----------------------------------------------------------------------
    {
        let nat_ty = c(&["Nat"]);
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let (fv_f, f_expr) = fv("f");
        let (fv_a, a_expr) = fv("a");
        let (fv_b, b_expr) = fv("b");
        let (fv_c, c_expr) = fv("c");

        let binders = vec![
            (fv_f, "f", arrow(nat_ty.clone(), nat_ty.clone())),
            (fv_a, "a", nat_ty.clone()),
            (fv_b, "b", nat_ty.clone()),
            (fv_c, "c", nat_ty.clone()),
        ];

        let rules = vec![
            EGraphRule {
                name: n(&["Nat", "add_comm"]),
                var_count: 2,
                lhs: papp("add", vec![pvar(0), pvar(1)]),
                rhs: papp("add", vec![pvar(1), pvar(0)]),
                proof_head: Some(c(&["Nat", "add_comm"])),
                bidirectional: false,
            },
            EGraphRule {
                name: n(&["Nat", "add_assoc"]),
                var_count: 3,
                lhs: papp("add", vec![papp("add", vec![pvar(0), pvar(1)]), pvar(2)]),
                rhs: papp("add", vec![pvar(0), papp("add", vec![pvar(1), pvar(2)])]),
                proof_head: Some(c(&["Nat", "add_assoc"])),
                bidirectional: true,
            },
            EGraphRule {
                name: n(&["Nat", "add_zero"]),
                var_count: 1,
                lhs: papp("add", vec![pvar(0), pconst("zero")]),
                rhs: pvar(0),
                proof_head: Some(c(&["Nat", "add_zero"])),
                bidirectional: false,
            },
            EGraphRule {
                name: n(&["Nat", "mul_add"]),
                var_count: 3,
                lhs: papp("mul", vec![pvar(0), papp("add", vec![pvar(1), pvar(2)])]),
                rhs: papp(
                    "add",
                    vec![
                        papp("mul", vec![pvar(0), pvar(1)]),
                        papp("mul", vec![pvar(0), pvar(2)]),
                    ],
                ),
                proof_head: Some(c(&["Nat", "mul_add"])),
                bidirectional: false,
            },
            EGraphRule {
                name: n(&["Nat", "mul_comm"]),
                var_count: 2,
                lhs: papp("mul", vec![pvar(0), pvar(1)]),
                rhs: papp("mul", vec![pvar(1), pvar(0)]),
                proof_head: Some(c(&["Nat", "mul_comm"])),
                bidirectional: false,
            },
        ];

        let mut sigs = BTreeMap::new();
        sigs.insert(
            n(&["zero"]),
            SymbolSignature::atom(
                Expr::lit(Literal::Nat(NatLit::from_u64(0))),
                nat_ty.clone(),
                Level::one(),
            ),
        );
        sigs.insert(
            n(&["a"]),
            SymbolSignature::atom(a_expr.clone(), nat_ty.clone(), Level::one()),
        );
        sigs.insert(
            n(&["b"]),
            SymbolSignature::atom(b_expr.clone(), nat_ty.clone(), Level::one()),
        );
        sigs.insert(
            n(&["c"]),
            SymbolSignature::atom(c_expr.clone(), nat_ty.clone(), Level::one()),
        );
        sigs.insert(
            n(&["f"]),
            SymbolSignature::function(f_expr.clone(), vec![t_nat.clone()], t_nat.clone()),
        );
        sigs.insert(
            n(&["add"]),
            SymbolSignature::function(
                c(&["Nat", "add"]),
                vec![t_nat.clone(), t_nat.clone()],
                t_nat.clone(),
            ),
        );
        sigs.insert(
            n(&["mul"]),
            SymbolSignature::function(
                c(&["Nat", "mul"]),
                vec![t_nat.clone(), t_nat.clone()],
                t_nat.clone(),
            ),
        );

        let ac_lhs = gapp(
            "f",
            vec![gapp(
                "add",
                vec![
                    gapp("add", vec![atom("a"), atom("zero")]),
                    gapp("add", vec![atom("b"), atom("c")]),
                ],
            )],
        );
        let ac_rhs = gapp(
            "f",
            vec![gapp(
                "add",
                vec![atom("c"), gapp("add", vec![atom("b"), atom("a")])],
            )],
        );

        let dist_lhs = gapp(
            "f",
            vec![gapp(
                "add",
                vec![
                    gapp(
                        "mul",
                        vec![atom("a"), gapp("add", vec![atom("b"), atom("c")])],
                    ),
                    atom("zero"),
                ],
            )],
        );
        let dist_rhs = gapp(
            "f",
            vec![gapp(
                "add",
                vec![
                    gapp("mul", vec![atom("c"), atom("a")]),
                    gapp("mul", vec![atom("a"), atom("b")]),
                ],
            )],
        );

        let mut ac_saved_proof: Option<(Expr, Expr, fln_anvil::egraph::EGraphCertificate)> = None;
        for (label, gl, gr) in [
            ("nat_ac_congr", &ac_lhs, &ac_rhs),
            ("nat_dist_congr", &dist_lhs, &dist_rhs),
        ] {
            let EGraphProveOutcome::Proved { certificate, .. } = prove_equality(&rules, gl, gr)
            else {
                panic!("{label}: expected Proved");
            };
            let bytes = encode_certificate(&certificate).expect("encode cert");
            let decoded = decode_certificate(&bytes).expect("decode cert");
            check_certificate(&rules, gl, gr, &decoded).expect("replay cert");
            let synth = synthesize_proof(&rules, &sigs, gl, gr, &decoded, eg_limits, &mut || false)
                .expect("synthesize proof");

            let thm_ty = close_forall(&binders, synth.eq_prop.clone());
            let thm_val = close_lam(&binders, synth.proof.clone());
            admit_theorem(&engine, admit_limits, label, thm_ty, thm_val)
                .unwrap_or_else(|err| panic!("{label} rejected by K1/fln-checker: {err:?}"));

            if label == "nat_ac_congr" {
                ac_saved_proof = Some((synth.lhs, synth.proof, decoded));
            }
        }

        // Negative control 1 (FL-INV-06): submit the valid AC proof against a FORGED
        // statement `f ((a + 0) + (b + c)) = f (c + (a + a))` — K1 & fln-checker MUST reject!
        let (valid_lhs, valid_proof, valid_cert) = ac_saved_proof.expect("saved AC proof");
        let forged_rhs = app(
            f_expr,
            app2(
                c(&["Nat", "add"]),
                c_expr,
                app2(c(&["Nat", "add"]), a_expr.clone(), a_expr),
            ),
        );
        let forged_prop = eq_expr(Level::one(), nat_ty, valid_lhs, forged_rhs);
        let forged_ty = close_forall(&binders, forged_prop);
        let forged_val = close_lam(&binders, valid_proof);
        assert!(
            matches!(
                admit_theorem(
                    &engine,
                    admit_limits,
                    "forged_nat_ac",
                    forged_ty,
                    forged_val
                ),
                Err(EngineAdmissionError::KernelRejected { .. })
            ),
            "FL-INV-06 VIOLATION: forged e-graph conclusion was NOT rejected by the kernel council!"
        );

        // Negative control 2: drifted certificate version is refused by synthesize_proof.
        let mut drifted = valid_cert;
        drifted.version = EGRAPH_CERTIFICATE_VERSION + 1;
        assert_eq!(
            synthesize_proof(
                &rules,
                &sigs,
                &ac_lhs,
                &ac_rhs,
                &drifted,
                eg_limits,
                &mut || false,
            ),
            Err(EGraphProofError::Certificate(
                EGraphCertificateError::UnsupportedVersion(EGRAPH_CERTIFICATE_VERSION + 1)
            ))
        );
    }

    // -----------------------------------------------------------------------
    // Family 3: Multi-sorted cross-type congruence (`List Nat` -> `Nat`)
    //   ∀ (xs ys : List Nat),
    //     List.length (List.append xs (List.append List.nil ys))
    //       = Nat.add (List.length ys) (List.length xs)
    // -----------------------------------------------------------------------
    {
        let nat_ty = c(&["Nat"]);
        let list_nat_ty = app(
            Expr::const_(n(&["List"]), vec![Level::zero()]),
            nat_ty.clone(),
        );
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let t_list = TypedExpr::new(list_nat_ty.clone(), Level::one());

        let (fv_xs, xs_expr) = fv("xs");
        let (fv_ys, ys_expr) = fv("ys");
        let binders = vec![
            (fv_xs, "xs", list_nat_ty.clone()),
            (fv_ys, "ys", list_nat_ty.clone()),
        ];

        let rules = vec![
            EGraphRule {
                name: n(&["List", "nil_append"]),
                var_count: 1,
                lhs: papp("append", vec![pconst("nil"), pvar(0)]),
                rhs: pvar(0),
                proof_head: Some(app(
                    Expr::const_(n(&["List", "nil_append"]), vec![Level::zero()]),
                    nat_ty.clone(),
                )),
                bidirectional: false,
            },
            EGraphRule {
                name: n(&["List", "length_append"]),
                var_count: 2,
                lhs: papp("length", vec![papp("append", vec![pvar(0), pvar(1)])]),
                rhs: papp(
                    "add",
                    vec![papp("length", vec![pvar(0)]), papp("length", vec![pvar(1)])],
                ),
                proof_head: Some(app(
                    Expr::const_(n(&["List", "length_append"]), vec![Level::zero()]),
                    nat_ty.clone(),
                )),
                bidirectional: false,
            },
            EGraphRule {
                name: n(&["Nat", "add_comm"]),
                var_count: 2,
                lhs: papp("add", vec![pvar(0), pvar(1)]),
                rhs: papp("add", vec![pvar(1), pvar(0)]),
                proof_head: Some(c(&["Nat", "add_comm"])),
                bidirectional: false,
            },
        ];

        let mut sigs = BTreeMap::new();
        sigs.insert(
            n(&["xs"]),
            SymbolSignature::atom(xs_expr, list_nat_ty.clone(), Level::one()),
        );
        sigs.insert(
            n(&["ys"]),
            SymbolSignature::atom(ys_expr, list_nat_ty.clone(), Level::one()),
        );
        sigs.insert(
            n(&["nil"]),
            SymbolSignature::atom(
                app(
                    Expr::const_(n(&["List", "nil"]), vec![Level::zero()]),
                    nat_ty.clone(),
                ),
                list_nat_ty,
                Level::one(),
            ),
        );
        sigs.insert(
            n(&["append"]),
            SymbolSignature::function(
                app(
                    Expr::const_(n(&["List", "append"]), vec![Level::zero()]),
                    nat_ty.clone(),
                ),
                vec![t_list.clone(), t_list.clone()],
                t_list.clone(),
            ),
        );
        sigs.insert(
            n(&["length"]),
            SymbolSignature::function(
                app(
                    Expr::const_(n(&["List", "length"]), vec![Level::zero()]),
                    nat_ty,
                ),
                vec![t_list],
                t_nat.clone(),
            ),
        );
        sigs.insert(
            n(&["add"]),
            SymbolSignature::function(
                c(&["Nat", "add"]),
                vec![t_nat.clone(), t_nat.clone()],
                t_nat,
            ),
        );

        let lhs = gapp(
            "length",
            vec![gapp(
                "append",
                vec![atom("xs"), gapp("append", vec![atom("nil"), atom("ys")])],
            )],
        );
        let rhs = gapp(
            "add",
            vec![
                gapp("length", vec![atom("ys")]),
                gapp("length", vec![atom("xs")]),
            ],
        );

        let EGraphProveOutcome::Proved { certificate, .. } = prove_equality(&rules, &lhs, &rhs)
        else {
            panic!("multi_sorted_list_length: expected Proved");
        };
        let bytes = encode_certificate(&certificate).expect("encode cert");
        let decoded = decode_certificate(&bytes).expect("decode cert");
        check_certificate(&rules, &lhs, &rhs, &decoded).expect("replay cert");
        let synth = synthesize_proof(&rules, &sigs, &lhs, &rhs, &decoded, eg_limits, &mut || {
            false
        })
        .expect("synthesize multi-sorted proof");

        let thm_ty = close_forall(&binders, synth.eq_prop);
        let thm_val = close_lam(&binders, synth.proof);
        admit_theorem(
            &engine,
            admit_limits,
            "multi_sorted_list_length",
            thm_ty,
            thm_val,
        )
        .unwrap_or_else(|err| {
            panic!("multi_sorted_list_length rejected by K1/fln-checker: {err:?}")
        });
    }
}
