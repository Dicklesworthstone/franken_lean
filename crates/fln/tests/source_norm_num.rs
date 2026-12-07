//! End-to-end no-mock verification of `fln-anvil::norm_num` (bead `fln-7kv`):
//!
//! 1. Synthesized Lean `Init.Prelude` proof terms from `fln_anvil::norm_num`
//!    cross BOTH Crucible K1 and the independent checker (`fln-checker`) via
//!    `fln::Engine::admit_declaration`, while forged/tampered result claims
//!    are rejected (FL-INV-06).
//! 2. Exact `Nat`, `Int` (`ediv`/`emod`/`tdiv`/`tmod`/`fdiv`/`fmod`/`gcd`/`pow`),
//!    and canonical reduced `Rat` normalization results match live `#eval` from
//!    the pinned Reference `lean` v4.32.0 binary (D8 oracle-only).
//!
//! Honors `FLN_REQUIRE_REFERENCE` (fails closed when the pin is absent).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use fln::{Engine, EngineAdmissionError, EngineAdmissionLimits, KVMap};
use fln_anvil::norm_num::{
    NormNumEvalOutcome, NormNumLimits, NormNumValue, check_certificate, decode_certificate,
    encode_certificate, evaluate,
};
use fln_core::expr::{Expr, Literal, NatLit};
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

fn reference_lean() -> Option<PathBuf> {
    let tag = fln_olean::format::PIN_TAG;
    for var in ["FLN_REFERENCE_LEAN", "FLN_REFERENCE_BIN"] {
        if let Some(path) = std::env::var_os(var) {
            let p = PathBuf::from(path);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    if let Some(lib) = std::env::var_os("FLN_REFERENCE_LIB") {
        let p = PathBuf::from(lib);
        if let Some(root) = p.parent().and_then(|parent| parent.parent()) {
            let bin = root.join("bin/lean");
            if bin.is_file() {
                return Some(bin);
            }
        }
    }
    if let Some(elan) = std::env::var_os("ELAN_HOME") {
        let bin = PathBuf::from(elan)
            .join("toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("bin/lean");
        if bin.is_file() {
            return Some(bin);
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let bin = PathBuf::from(home)
            .join(".elan/toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("bin/lean");
        if bin.is_file() {
            return Some(bin);
        }
    }
    assert!(
        std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set, but pinned Reference lean binary ({tag}) was not found"
    );
    None
}

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn c(parts: &[&str]) -> Expr {
    Expr::const_(n(parts), Vec::new())
}

fn l1() -> Level {
    Level::succ(Level::zero()).expect("level 1")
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

fn int_pos(v: u64) -> Expr {
    app(c(&["Int", "ofNat"]), nat(v))
}

fn int_neg(mag: u64) -> Expr {
    assert!(mag > 0);
    app(c(&["Int", "negSucc"]), nat(mag - 1))
}

fn eq_prop(ty: &[&str], lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n(&["Eq"]), vec![l1()]), c(ty), lhs, rhs)
}

fn ne_prop(ty: &[&str], lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n(&["Ne"]), vec![l1()]), c(ty), lhs, rhs)
}

fn of_nat_expr(ty: &[&str], v: u64) -> Expr {
    let inst_head = match ty {
        ["Nat"] => c(&["instOfNatNat"]),
        ["Int"] => c(&["instOfNat"]),
        other => panic!("unsupported domain for of_nat_expr: {other:?}"),
    };
    app3(
        Expr::const_(n(&["OfNat", "ofNat"]), vec![Level::zero()]),
        c(ty),
        nat(v),
        app(inst_head, nat(v)),
    )
}

fn bool_beq(a: Expr, b: Expr) -> Expr {
    let inst = app2(
        Expr::const_(n(&["instBEqOfDecidableEq"]), vec![Level::zero()]),
        c(&["Bool"]),
        c(&["instDecidableEqBool"]),
    );
    app(
        app(
            app2(
                Expr::const_(n(&["BEq", "beq"]), vec![Level::zero()]),
                c(&["Bool"]),
                inst,
            ),
            a,
        ),
        b,
    )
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

#[test]
fn norm_num_synthesized_proofs_cross_both_k1_and_independent_checker_and_reject_forgeries() {
    let Some(lib) = reference_lib() else {
        eprintln!(
            "SKIP norm_num_synthesized_proofs_cross_both_k1_and_independent_checker_and_reject_forgeries: \
             pinned Reference stdlib ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let env = load_pinned_closure(&lib, &["Init.Data.Nat.Gcd", "Init.Data.Int.Basic"]);

    let engine = Engine::from_environment(env);
    let limits = EngineAdmissionLimits::new(Budget::DEFAULT);
    let nn_limits = NormNumLimits::default();

    let value_cases: Vec<(&str, &[&str], Expr, Expr)> = vec![
        (
            "nat_mul_add",
            &["Nat"],
            app2(
                c(&["Nat", "add"]),
                app2(c(&["Nat", "mul"]), nat(6), nat(7)),
                nat(1),
            ),
            nat(44),
        ),
        (
            "nat_trunc_sub",
            &["Nat"],
            app2(c(&["Nat", "sub"]), nat(3), nat(100)),
            nat(1),
        ),
        (
            "nat_div_zero",
            &["Nat"],
            app2(c(&["Nat", "div"]), nat(5), nat(0)),
            nat(5),
        ),
        (
            "nat_mod_zero",
            &["Nat"],
            app2(c(&["Nat", "mod"]), nat(5), nat(0)),
            nat(0),
        ),
        (
            "nat_gcd",
            &["Nat"],
            app2(c(&["Nat", "gcd"]), nat(48), nat(18)),
            nat(12),
        ),
        (
            "nat_pow_big",
            &["Nat"],
            app2(
                c(&["Nat", "add"]),
                app2(c(&["Nat", "pow"]), nat(2), nat(100)),
                app2(c(&["Nat", "pow"]), nat(2), nat(100)),
            ),
            app2(c(&["Nat", "pow"]), nat(2), nat(102)),
        ),
        (
            "int_add_signed",
            &["Int"],
            app2(c(&["Int", "add"]), int_neg(7), int_pos(10)),
            int_pos(4),
        ),
        (
            "int_mul_neg_neg",
            &["Int"],
            app2(c(&["Int", "mul"]), int_neg(12), int_neg(13)),
            int_neg(156),
        ),
        (
            "hadd_nat_canonical_typeclass",
            &["Nat"],
            app(
                app(
                    app(
                        app(
                            app(
                                app(
                                    Expr::const_(
                                        n(&["HAdd", "hAdd"]),
                                        vec![Level::zero(), Level::zero(), Level::zero()],
                                    ),
                                    c(&["Nat"]),
                                ),
                                c(&["Nat"]),
                            ),
                            c(&["Nat"]),
                        ),
                        app2(
                            Expr::const_(n(&["instHAdd"]), vec![Level::zero()]),
                            c(&["Nat"]),
                            c(&["instAddNat"]),
                        ),
                    ),
                    of_nat_expr(&["Nat"], 19),
                ),
                of_nat_expr(&["Nat"], 23),
            ),
            nat(41),
        ),
        (
            "neg_of_nat_int_canonical_typeclass",
            &["Int"],
            app3(
                Expr::const_(n(&["Neg", "neg"]), vec![Level::zero()]),
                c(&["Int"]),
                c(&["Int", "instNegInt"]),
                of_nat_expr(&["Int"], 9),
            ),
            int_pos(9),
        ),
        (
            "bool_beq_canonical_typeclass",
            &["Bool"],
            bool_beq(c(&["Bool", "true"]), c(&["Bool", "false"])),
            c(&["Bool", "true"]),
        ),
    ];

    for (idx, (label, ty, expr, forged_rhs)) in value_cases.into_iter().enumerate() {
        let NormNumEvalOutcome::Normalized(report) = evaluate(&expr, nn_limits) else {
            panic!("{label}: expected Normalized");
        };
        let encoded = encode_certificate(&report.certificate, nn_limits).expect("encode cert");
        let decoded = decode_certificate(&encoded, nn_limits).expect("decode cert");
        assert_eq!(
            check_certificate(&report.input, &decoded, nn_limits),
            Ok(report.value.clone()),
            "{label}: certificate round-trip replay"
        );
        let proof = report.proof.expect("synthesized Init.Prelude proof");
        let thm_type = eq_prop(ty, expr.clone(), report.result_expr.clone());
        let decl_name = n(&["NormNumTest", &format!("val_{idx}_{label}")]);
        let decl = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: decl_name.clone(),
                level_params: Vec::new(),
                type_: thm_type,
            },
            value: proof.clone(),
            all: vec![decl_name],
        });
        match engine.admit_declaration(decl, &KVMap::new(), limits) {
            Ok(Outcome::Complete(admitted)) => {
                assert!(
                    !admitted.checker.schema.is_empty(),
                    "{label}: expected recorded independent-checker agreement"
                );
            }
            other => panic!("{label}: council failed to admit valid norm_num theorem: {other:?}"),
        }

        // Forged claim with wrong RHS MUST be rejected by the council!
        let forged_name = n(&["NormNumTest", &format!("forged_val_{idx}_{label}")]);
        let forged_decl = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: forged_name.clone(),
                level_params: Vec::new(),
                type_: eq_prop(ty, expr, forged_rhs),
            },
            value: proof,
            all: vec![forged_name],
        });
        match engine.admit_declaration(forged_decl, &KVMap::new(), limits) {
            Err(EngineAdmissionError::KernelRejected { .. }) => {}
            other => panic!("{label}: forged theorem was NOT rejected by kernel: {other:?}"),
        }
    }

    let prop_cases: Vec<(&str, Expr, Expr)> = vec![
        (
            "nat_le",
            app2(c(&["Nat", "le"]), nat(12), nat(43)),
            app2(c(&["Nat", "le"]), nat(43), nat(12)),
        ),
        (
            "nat_lt",
            app2(c(&["Nat", "lt"]), nat(12), nat(43)),
            app2(c(&["Nat", "lt"]), nat(43), nat(43)),
        ),
        (
            "int_le",
            app2(c(&["Int", "le"]), int_neg(7), int_pos(3)),
            app2(c(&["Int", "le"]), int_pos(3), int_neg(7)),
        ),
        (
            "int_lt",
            app2(c(&["Int", "lt"]), int_neg(7), int_pos(3)),
            app2(c(&["Int", "lt"]), int_neg(7), int_neg(7)),
        ),
        (
            "nat_ne",
            ne_prop(&["Nat"], nat(7), nat(8)),
            ne_prop(&["Nat"], nat(7), nat(7)),
        ),
        (
            "int_ne",
            ne_prop(&["Int"], int_neg(7), int_pos(3)),
            ne_prop(&["Int"], int_neg(7), int_neg(7)),
        ),
        (
            "not_nat_eq",
            app(c(&["Not"]), eq_prop(&["Nat"], nat(2), nat(3))),
            app(c(&["Not"]), eq_prop(&["Nat"], nat(2), nat(2))),
        ),
        (
            "ge_nat_canonical_typeclass",
            app(
                app(
                    app2(
                        Expr::const_(n(&["GE", "ge"]), vec![Level::zero()]),
                        c(&["Nat"]),
                        c(&["instLENat"]),
                    ),
                    nat(10),
                ),
                nat(3),
            ),
            app(
                app(
                    app2(
                        Expr::const_(n(&["GE", "ge"]), vec![Level::zero()]),
                        c(&["Nat"]),
                        c(&["instLENat"]),
                    ),
                    nat(3),
                ),
                nat(10),
            ),
        ),
        (
            "gt_int_canonical_typeclass",
            app(
                app(
                    app2(
                        Expr::const_(n(&["GT", "gt"]), vec![Level::zero()]),
                        c(&["Int"]),
                        c(&["Int", "instLTInt"]),
                    ),
                    int_pos(3),
                ),
                int_neg(7),
            ),
            app(
                app(
                    app2(
                        Expr::const_(n(&["GT", "gt"]), vec![Level::zero()]),
                        c(&["Int"]),
                        c(&["Int", "instLTInt"]),
                    ),
                    int_neg(7),
                ),
                int_pos(3),
            ),
        ),
        (
            "double_not_nat_eq",
            app(
                c(&["Not"]),
                app(c(&["Not"]), eq_prop(&["Nat"], nat(2), nat(2))),
            ),
            app(
                c(&["Not"]),
                app(c(&["Not"]), eq_prop(&["Nat"], nat(2), nat(3))),
            ),
        ),
        (
            "not_nat_ne",
            app(c(&["Not"]), ne_prop(&["Nat"], nat(7), nat(7))),
            app(c(&["Not"]), ne_prop(&["Nat"], nat(7), nat(8))),
        ),
        (
            "not_ge_nat_canonical_typeclass",
            app(
                c(&["Not"]),
                app(
                    app(
                        app2(
                            Expr::const_(n(&["GE", "ge"]), vec![Level::zero()]),
                            c(&["Nat"]),
                            c(&["instLENat"]),
                        ),
                        nat(3),
                    ),
                    nat(10),
                ),
            ),
            app(
                c(&["Not"]),
                app(
                    app(
                        app2(
                            Expr::const_(n(&["GE", "ge"]), vec![Level::zero()]),
                            c(&["Nat"]),
                            c(&["instLENat"]),
                        ),
                        nat(10),
                    ),
                    nat(3),
                ),
            ),
        ),
    ];

    for (idx, (label, prop, forged_prop)) in prop_cases.into_iter().enumerate() {
        let NormNumEvalOutcome::Normalized(report) = evaluate(&prop, nn_limits) else {
            panic!("{label}: expected Normalized");
        };
        assert_eq!(report.value, NormNumValue::Prop(true));
        let proof = report.proof.expect("synthesized Init.Prelude prop proof");
        let decl_name = n(&["NormNumTest", &format!("prop_{idx}_{label}")]);
        let decl = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: decl_name.clone(),
                level_params: Vec::new(),
                type_: prop,
            },
            value: proof.clone(),
            all: vec![decl_name],
        });
        match engine.admit_declaration(decl, &KVMap::new(), limits) {
            Ok(Outcome::Complete(_)) => {}
            other => panic!("{label}: council failed to admit valid prop theorem: {other:?}"),
        }

        let forged_name = n(&["NormNumTest", &format!("forged_prop_{idx}_{label}")]);
        let forged_decl = Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: forged_name.clone(),
                level_params: Vec::new(),
                type_: forged_prop,
            },
            value: proof,
            all: vec![forged_name],
        });
        match engine.admit_declaration(forged_decl, &KVMap::new(), limits) {
            Err(EngineAdmissionError::KernelRejected { .. }) => {}
            other => panic!("{label}: forged prop theorem was NOT rejected: {other:?}"),
        }
    }
}

fn format_as_lean_eval(value: &NormNumValue) -> String {
    match value {
        NormNumValue::Nat(n) => n.to_decimal(),
        NormNumValue::Int(i) => i.to_decimal(),
        NormNumValue::Rat(r) => {
            if r.den().to_u64() == Some(1) {
                r.num().to_decimal()
            } else {
                format!("({} : Rat)/{}", r.num().to_decimal(), r.den().to_decimal())
            }
        }
        NormNumValue::Bool(b) => b.to_string(),
        NormNumValue::Prop(p) => p.to_string(),
    }
}

#[test]
fn norm_num_matches_live_pinned_reference_eval_across_nat_int_and_rat() {
    let Some(lean) = reference_lean() else {
        eprintln!(
            "SKIP norm_num_matches_live_pinned_reference_eval_across_nat_int_and_rat: \
             pinned Reference lean binary ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let cases: Vec<(&str, &str, Expr)> = vec![
        (
            "nat_arith",
            "(6 : Nat) * 7 + 1",
            app2(
                c(&["Nat", "add"]),
                app2(c(&["Nat", "mul"]), nat(6), nat(7)),
                nat(1),
            ),
        ),
        (
            "nat_sub_trunc",
            "(3 : Nat) - 100",
            app2(c(&["Nat", "sub"]), nat(3), nat(100)),
        ),
        (
            "nat_div0",
            "(5 : Nat) / 0",
            app2(c(&["Nat", "div"]), nat(5), nat(0)),
        ),
        (
            "nat_mod0",
            "(5 : Nat) % 0",
            app2(c(&["Nat", "mod"]), nat(5), nat(0)),
        ),
        (
            "nat_pow00",
            "(0 : Nat) ^ 0",
            app2(c(&["Nat", "pow"]), nat(0), nat(0)),
        ),
        (
            "nat_pow100",
            "(2 : Nat) ^ 100",
            app2(c(&["Nat", "pow"]), nat(2), nat(100)),
        ),
        (
            "nat_gcd",
            "Nat.gcd 1071 462",
            app2(c(&["Nat", "gcd"]), nat(1071), nat(462)),
        ),
        (
            "int_ediv_np",
            "Int.ediv (-7) 3",
            app2(c(&["Int", "ediv"]), int_neg(7), int_pos(3)),
        ),
        (
            "int_emod_np",
            "Int.emod (-7) 3",
            app2(c(&["Int", "emod"]), int_neg(7), int_pos(3)),
        ),
        (
            "int_ediv_pn",
            "Int.ediv 7 (-3)",
            app2(c(&["Int", "ediv"]), int_pos(7), int_neg(3)),
        ),
        (
            "int_emod_pn",
            "Int.emod 7 (-3)",
            app2(c(&["Int", "emod"]), int_pos(7), int_neg(3)),
        ),
        (
            "int_ediv_nn",
            "Int.ediv (-7) (-3)",
            app2(c(&["Int", "ediv"]), int_neg(7), int_neg(3)),
        ),
        (
            "int_emod_nn",
            "Int.emod (-7) (-3)",
            app2(c(&["Int", "emod"]), int_neg(7), int_neg(3)),
        ),
        (
            "int_tdiv_np",
            "Int.tdiv (-7) 3",
            app2(c(&["Int", "tdiv"]), int_neg(7), int_pos(3)),
        ),
        (
            "int_tmod_np",
            "Int.tmod (-7) 3",
            app2(c(&["Int", "tmod"]), int_neg(7), int_pos(3)),
        ),
        (
            "int_fdiv_pn",
            "Int.fdiv 7 (-3)",
            app2(c(&["Int", "fdiv"]), int_pos(7), int_neg(3)),
        ),
        (
            "int_fmod_pn",
            "Int.fmod 7 (-3)",
            app2(c(&["Int", "fmod"]), int_pos(7), int_neg(3)),
        ),
        (
            "int_fdiv_nn",
            "Int.fdiv (-7) (-3)",
            app2(c(&["Int", "fdiv"]), int_neg(7), int_neg(3)),
        ),
        (
            "int_fmod_nn",
            "Int.fmod (-7) (-3)",
            app2(c(&["Int", "fmod"]), int_neg(7), int_neg(3)),
        ),
        (
            "int_gcd",
            "Int.gcd (-12) 18",
            app2(c(&["Int", "gcd"]), int_neg(12), int_pos(18)),
        ),
        (
            "rat_divint_neg",
            "Rat.divInt (-6) (-9)",
            app2(c(&["Rat", "divInt"]), int_neg(6), int_neg(9)),
        ),
        (
            "rat_divint_zero",
            "Rat.divInt 5 0",
            app2(c(&["Rat", "divInt"]), int_pos(5), int_pos(0)),
        ),
        (
            "rat_add",
            "(1 : Rat) / 2 + (1 : Rat) / 3",
            app2(
                c(&["Rat", "add"]),
                app2(c(&["Rat", "divInt"]), int_pos(1), int_pos(2)),
                app2(c(&["Rat", "divInt"]), int_pos(1), int_pos(3)),
            ),
        ),
        (
            "rat_zpow_neg_odd",
            "((-2 : Rat) / (3 : Rat)) ^ (-3 : Int)",
            app2(
                c(&["Rat", "zpow"]),
                app2(c(&["Rat", "divInt"]), int_neg(2), int_pos(3)),
                int_neg(3),
            ),
        ),
        (
            "rat_zpow_zero_neg",
            "(0 : Rat) ^ (-2 : Int)",
            app2(
                c(&["Rat", "zpow"]),
                app(c(&["Rat", "ofInt"]), int_pos(0)),
                int_neg(2),
            ),
        ),
    ];

    let mut script = String::from("import Init.Data.Rat.Basic\n");
    for (_, lean_expr, _) in &cases {
        script.push_str(&format!("#eval {lean_expr}\n"));
    }

    let mut child = Command::new(&lean)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pinned lean");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(script.as_bytes())
        .expect("write lean stdin");
    let output = child.wait_with_output().expect("wait lean");
    assert!(
        output.status.success(),
        "pinned lean --stdin failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let oracle_lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        oracle_lines.len(),
        cases.len(),
        "expected {} #eval lines, got {}: {oracle_lines:?}",
        cases.len(),
        oracle_lines.len()
    );

    let nn_limits = NormNumLimits::default();
    for ((label, lean_expr, expr), oracle_line) in cases.iter().zip(oracle_lines.iter()) {
        let NormNumEvalOutcome::Normalized(report) = evaluate(expr, nn_limits) else {
            panic!("{label} ({lean_expr}): expected Normalized");
        };
        assert_eq!(
            check_certificate(&report.input, &report.certificate, nn_limits),
            Ok(report.value.clone()),
            "{label}: certificate check failed"
        );
        let rendered = format_as_lean_eval(&report.value);
        assert_eq!(
            rendered, *oracle_line,
            "divergence vs pinned Lean v4.32.0 on {label} (`{lean_expr}`): fln={rendered} pin={oracle_line}"
        );
    }
}
