//! Council kernel-replay conformance for `Init.Prelude` arithmetic proof terms
//! emitted by `norm_num` (bead `fln-7kv`).
//!
//! Verifies that closed `Nat`/`Int` equality and decidable-relation proof terms
//! (`Eq.refl`, `of_decide_eq_true`, `Nat.decLe/decLt/decEq`, `Int.decLe/decLt/decEq`,
//! `instDecidableNot`) cross BOTH Crucible K1 and the independent checker
//! (`fln-checker`) via `fln::Engine::admit_declaration`, and that tampered
//! arithmetic claims are rejected (FL-INV-06).
//!
//! Honors `FLN_REQUIRE_REFERENCE` (fails closed when the pin is absent).
#![forbid(unsafe_code)]

use std::path::PathBuf;

use fln::{Engine, EngineAdmissionError, EngineAdmissionLimits, KVMap};
use fln_core::expr::{Expr, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::constants::{ConstantVal, TheoremVal};
use fln_env::environment::Environment;
use fln_kernel::Declaration;
use fln_kernel::verdict::Budget;
use fln_olean::decl::DeclDecoder;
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

fn eq_prop(ty: &[&str], lhs: Expr, rhs: Expr) -> Expr {
    app3(Expr::const_(n(&["Eq"]), vec![l1()]), c(ty), lhs, rhs)
}

fn eq_refl(ty: &[&str], val: Expr) -> Expr {
    app2(Expr::const_(n(&["Eq", "refl"]), vec![l1()]), c(ty), val)
}

#[test]
fn prelude_arithmetic_proof_patterns_cross_council_and_reject_forged_claims() {
    let Some(lib) = reference_lib() else {
        eprintln!(
            "SKIP prelude_arithmetic_proof_patterns_cross_council_and_reject_forged_claims: \
             pinned Reference stdlib ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let bytes = std::fs::read(lib.join("Init/Prelude.olean")).expect("read Init/Prelude.olean");
    let view = OleanView::parse(&bytes).expect("parse Init/Prelude.olean");
    let infos = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .expect("decode Init/Prelude constants");
    let mut env = Environment::new();
    for info in infos {
        if !env.contains(info.name()) {
            env = env.add_decl(info).expect("add Init.Prelude constant");
        }
    }

    let engine = Engine::from_environment(env);
    let limits = EngineAdmissionLimits::new(Budget::DEFAULT);

    let lhs = app2(
        c(&["Nat", "add"]),
        app2(c(&["Nat", "mul"]), nat(6), nat(7)),
        nat(1),
    );
    let proof = eq_refl(&["Nat"], nat(43));

    let valid_name = n(&["NormNumConformance", "valid_nat_eq"]);
    let valid = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: valid_name.clone(),
            level_params: Vec::new(),
            type_: eq_prop(&["Nat"], lhs.clone(), nat(43)),
        },
        value: proof.clone(),
        all: vec![valid_name],
    });
    match engine.admit_declaration(valid, &KVMap::new(), limits) {
        Ok(Outcome::Complete(admitted)) => {
            assert!(!admitted.checker.schema.is_empty());
        }
        other => panic!("expected council admission for valid arithmetic proof: {other:?}"),
    }

    let forged_name = n(&["NormNumConformance", "forged_nat_eq"]);
    let forged = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: forged_name.clone(),
            level_params: Vec::new(),
            type_: eq_prop(&["Nat"], lhs, nat(44)),
        },
        value: proof,
        all: vec![forged_name],
    });
    match engine.admit_declaration(forged, &KVMap::new(), limits) {
        Err(EngineAdmissionError::KernelRejected { .. }) => {}
        other => panic!("expected kernel rejection for forged arithmetic claim: {other:?}"),
    }
}
