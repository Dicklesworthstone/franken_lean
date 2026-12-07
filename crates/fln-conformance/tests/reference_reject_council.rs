//! Two-seat council (`K1` + `fln-checker`) reject-side & accept-side
//! differential against the pinned Reference kernel (`leanprover/lean4`
//! v4.32.0), closing the rule-shape council gap tracked in bead
//! `fln-kernel-reject-side-at-scale-bemc`.
//!
//! `crates/fln-kernel/tests/reference_differential.rs` runs rule-shape cases
//! against the pinned Reference and Crucible K1 only (`fln-kernel` cannot
//! depend on `fln-checker`). This suite judges every generated accept- and
//! reject-direction case through ALL THREE engines independently:
//!
//! 1. Pinned Reference `lean` binary (D8 oracle-only; honors
//!    `FLN_REQUIRE_REFERENCE` so pin-bearing CI fails closed if absent).
//! 2. Crucible K1 (`fln_kernel::check`).
//! 3. Independent checker (`fln_checker::admit::admit`).
//!
//! D23 stop-ship: accepting a Reference-rejected declaration on EITHER seat is
//! fatal and uncarveoutable. Moreover, every reject-direction rule-shape case
//! here must be actively REJECTED (not deferred) by both K1 and `fln-checker`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use fln_checker::admit::{AdmissionBudget, Verdict as CheckerVerdict, admit};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety,
    DefinitionBody as CheckerDefinitionBody, DefinitionSafety as CheckerDefinitionSafety,
    EnvironmentBudget, EnvironmentOutcome, ReducibilityHint as CheckerReducibilityHint,
};
use fln_checker::wire::{
    DecodeBudget, DecodeOutcome, WireExpr, WireName, decode_expr, decode_name,
};
use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_core::scratch::{REFDIFF_PREFIX, ScratchRoot};
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    TheoremVal,
};
use fln_env::environment::Environment;
use fln_hash::canon::Canonical;
use fln_kernel::verdict::{Budget, Verdict as K1Verdict};
use fln_kernel::{Declaration, check};

fn pinned_lean() -> Option<PathBuf> {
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
        "FLN_REQUIRE_REFERENCE is set, but pinned Reference lean ({tag}) was not found"
    );
    None
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum OracleVerdict {
    Accepted,
    Rejected(String),
    NotAVerdict(String),
}

fn ask_reference(lean: &PathBuf, case_id: &str, source: &str) -> OracleVerdict {
    let dir = ScratchRoot::create(REFDIFF_PREFIX, "reference-reject-council", case_id)
        .expect("create oracle workspace");
    let file = dir.join("Case.lean");
    std::fs::write(&file, source).expect("write oracle source");

    let out = Command::new(lean)
        .arg(&file)
        .output()
        .expect("pinned Reference lean must be executable");
    let merged = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    const NON_VERDICT_TAGS: &[&str] = &["lean.dependsOnNoncomputable"];
    if let Some(line) = merged
        .lines()
        .find(|l| NON_VERDICT_TAGS.iter().any(|t| l.contains(t)))
    {
        return OracleVerdict::NotAVerdict(line.trim().to_string());
    }
    match merged
        .lines()
        .find(|l| l.contains("error:") || l.contains("error("))
    {
        Some(line) => OracleVerdict::Rejected(line.trim().to_string()),
        None if out.status.success() => OracleVerdict::Accepted,
        None => OracleVerdict::NotAVerdict(format!(
            "non-zero exit with no diagnostic: {:?}",
            out.status
        )),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SeatVerdict {
    Accepted,
    Rejected(String),
    Deferred(String),
    NonAuthoritative(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CouncilCell {
    Agree,
    UnsoundFalseAccept { seat: &'static str, oracle: String },
    DeferredOnReject { seat: &'static str, detail: String },
    UnexpectedReject { seat: &'static str, detail: String },
    NonComparable { seat: &'static str, detail: String },
}

fn classify_seat(seat: &'static str, oracle: &OracleVerdict, got: &SeatVerdict) -> CouncilCell {
    match (oracle, got) {
        (OracleVerdict::Accepted, SeatVerdict::Accepted)
        | (OracleVerdict::Rejected(_), SeatVerdict::Rejected(_)) => CouncilCell::Agree,
        (OracleVerdict::Rejected(msg), SeatVerdict::Accepted) => CouncilCell::UnsoundFalseAccept {
            seat,
            oracle: msg.clone(),
        },
        (OracleVerdict::Rejected(_), SeatVerdict::Deferred(detail)) => {
            CouncilCell::DeferredOnReject {
                seat,
                detail: detail.clone(),
            }
        }
        (OracleVerdict::Accepted, SeatVerdict::Rejected(detail)) => CouncilCell::UnexpectedReject {
            seat,
            detail: detail.clone(),
        },
        (OracleVerdict::Accepted, SeatVerdict::Deferred(detail)) => CouncilCell::NonComparable {
            seat,
            detail: format!("deferred on pin-accept: {detail}"),
        },
        (_, SeatVerdict::NonAuthoritative(detail)) => CouncilCell::NonComparable {
            seat,
            detail: detail.clone(),
        },
        (OracleVerdict::NotAVerdict(detail), _) => CouncilCell::NonComparable {
            seat,
            detail: format!("oracle non-verdict: {detail}"),
        },
    }
}

fn n(s: &str) -> Name {
    Name::str(Name::anonymous(), s)
}

fn wire_name(name: &Name) -> WireName {
    match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(w)) => w,
        other => panic!("canonical name failed wire decode: {other:?}"),
    }
}

fn wire_expr(expr: &Expr) -> WireExpr {
    match decode_expr(&expr.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(w)) => w,
        other => panic!("canonical expr failed wire decode: {other:?}"),
    }
}

fn prop() -> Expr {
    Expr::sort(Level::zero())
}

fn sort1() -> Expr {
    Expr::sort(Level::one())
}

fn sort2() -> Expr {
    Expr::sort(Level::succ(Level::one()).expect("Sort 2"))
}

fn cst(s: &str) -> Expr {
    Expr::const_(n(s), vec![])
}

#[derive(Clone)]
struct Ty {
    lean: String,
    expr: Expr,
}

fn t_prop() -> Ty {
    Ty {
        lean: "Prop".into(),
        expr: prop(),
    }
}

fn t_type() -> Ty {
    Ty {
        lean: "Type".into(),
        expr: sort1(),
    }
}

fn t_type1() -> Ty {
    Ty {
        lean: "Type 1".into(),
        expr: sort2(),
    }
}

fn t_named(name: &str) -> Ty {
    Ty {
        lean: name.to_string(),
        expr: cst(name),
    }
}

fn t_arrow(a: &Ty, b: &Ty) -> Ty {
    Ty {
        lean: format!("({} -> {})", a.lean, b.lean),
        expr: Expr::forall_e(n("x"), a.expr.clone(), b.expr.clone(), BinderInfo::Default),
    }
}

fn t_poly_type(binder: &str, body_fn: impl FnOnce(&str, Expr) -> Ty) -> Ty {
    let inner = body_fn(binder, Expr::bvar(0).expect("bvar 0"));
    Ty {
        lean: format!("∀ ({binder} : Type), {}", inner.lean),
        expr: Expr::forall_e(n(binder), sort1(), inner.expr, BinderInfo::Default),
    }
}

#[derive(Clone)]
struct Tm {
    lean: String,
    expr: Expr,
}

fn m_const(name: &str) -> Tm {
    Tm {
        lean: name.to_string(),
        expr: cst(name),
    }
}

fn m_sort(ty: &Ty) -> Tm {
    Tm {
        lean: ty.lean.clone(),
        expr: ty.expr.clone(),
    }
}

fn m_lambda(ty: &Ty, body: &Tm) -> Tm {
    Tm {
        lean: format!("(fun (_ : {}) => {})", ty.lean, body.lean),
        expr: Expr::lam(
            n("x"),
            ty.expr.clone(),
            body.expr.clone(),
            BinderInfo::Default,
        ),
    }
}

fn m_lambda_id(ty: &Ty) -> Tm {
    Tm {
        lean: format!("(fun (x : {}) => x)", ty.lean),
        expr: Expr::lam(
            n("x"),
            ty.expr.clone(),
            Expr::bvar(0).expect("bvar 0"),
            BinderInfo::Default,
        ),
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Axiom,
    Def,
    Theorem,
}

struct Case {
    id: String,
    rule: &'static str,
    premises: Vec<(String, Ty)>,
    kind: Kind,
    name: String,
    ty: Ty,
    body: Option<Tm>,
}

impl Case {
    fn source(&self) -> String {
        let mut out = String::new();
        for (name, ty) in &self.premises {
            out.push_str(&format!("axiom {name} : {}\n", ty.lean));
        }
        match self.kind {
            Kind::Axiom => out.push_str(&format!("axiom {} : {}\n", self.name, self.ty.lean)),
            Kind::Def => {
                let body = self.body.as_ref().expect("def carries body");
                out.push_str(&format!(
                    "noncomputable def {} : {} := {}\n",
                    self.name, self.ty.lean, body.lean
                ));
            }
            Kind::Theorem => {
                let body = self.body.as_ref().expect("theorem carries body");
                out.push_str(&format!(
                    "theorem {} : {} := {}\n",
                    self.name, self.ty.lean, body.lean
                ));
            }
        }
        out
    }

    fn build_k1(&self) -> (Environment, Declaration) {
        let mut env = Environment::new();
        for (name, ty) in &self.premises {
            env = env
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n(name),
                        level_params: Vec::new(),
                        type_: ty.expr.clone(),
                    },
                    is_unsafe: false,
                }))
                .expect("premise axiom adds to K1 env");
        }
        let base = ConstantVal {
            name: n(&self.name),
            level_params: Vec::new(),
            type_: self.ty.expr.clone(),
        };
        let decl = match self.kind {
            Kind::Axiom => Declaration::Axiom(AxiomVal {
                base,
                is_unsafe: false,
            }),
            Kind::Def => Declaration::Defn(DefinitionVal {
                base,
                value: self.body.as_ref().expect("def body").expr.clone(),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![n(&self.name)],
            }),
            Kind::Theorem => Declaration::Thm(TheoremVal {
                base,
                value: self.body.as_ref().expect("thm body").expr.clone(),
                all: vec![n(&self.name)],
            }),
        };
        (env, decl)
    }

    fn build_checker(&self) -> (ConstantEnvironment, ConstantEntry) {
        let mut entries = Vec::with_capacity(self.premises.len());
        for (name, ty) in &self.premises {
            entries.push(ConstantEntry::new(
                wire_name(&n(name)),
                ConstantDeclaration::header(
                    Vec::new(),
                    wire_expr(&ty.expr),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            ));
        }
        let env = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("{}: checker premise env failed: {other:?}", self.id),
        };
        let subject_name = wire_name(&n(&self.name));
        let subject_decl = match self.kind {
            Kind::Axiom => ConstantDeclaration::header(
                Vec::new(),
                wire_expr(&self.ty.expr),
                ConstantKind::Axiom,
                ConstantSafety::Safe,
            ),
            Kind::Def => ConstantDeclaration::definition(
                Vec::new(),
                wire_expr(&self.ty.expr),
                ConstantSafety::Safe,
                CheckerDefinitionBody::new(
                    wire_expr(&self.body.as_ref().expect("def body").expr),
                    CheckerReducibilityHint::Regular(1),
                    CheckerDefinitionSafety::Safe,
                    vec![subject_name.clone()],
                ),
            ),
            Kind::Theorem => ConstantDeclaration::theorem(
                Vec::new(),
                wire_expr(&self.ty.expr),
                wire_expr(&self.body.as_ref().expect("thm body").expr),
                vec![subject_name.clone()],
            ),
        };
        let entry = ConstantEntry::new(subject_name, subject_decl);
        (env, entry)
    }
}

fn ask_k1(env: &Environment, decl: &Declaration) -> SeatVerdict {
    match check(env, decl, Budget::DEFAULT) {
        Outcome::Complete(K1Verdict::Accepted { .. }) => SeatVerdict::Accepted,
        Outcome::Complete(K1Verdict::Rejected { class, message, .. }) => {
            SeatVerdict::Rejected(format!("{class:?}: {message}"))
        }
        Outcome::Inconclusive(i) => SeatVerdict::NonAuthoritative(format!("inconclusive: {i:?}")),
        Outcome::InternalFault(f) => SeatVerdict::NonAuthoritative(format!("fault: {f:?}")),
    }
}

fn ask_checker(env: &ConstantEnvironment, entry: &ConstantEntry) -> SeatVerdict {
    match admit(env, entry, AdmissionBudget::unlimited()) {
        CheckerVerdict::Admitted(_) => SeatVerdict::Accepted,
        CheckerVerdict::Rejected(r) => SeatVerdict::Rejected(format!("{r:?}")),
        CheckerVerdict::Deferred(d) => SeatVerdict::Deferred(format!("{d:?}")),
        CheckerVerdict::Inconclusive(i) => {
            SeatVerdict::NonAuthoritative(format!("inconclusive: {i:?}"))
        }
        CheckerVerdict::InternalFault(f) => SeatVerdict::NonAuthoritative(format!("fault: {f:?}")),
    }
}

fn council_corpus() -> Vec<Case> {
    let mut cases = Vec::new();
    type SortAxis = (&'static str, fn() -> Ty);
    let sorts: [SortAxis; 3] = [("prop", t_prop), ("type", t_type), ("type1", t_type1)];

    // 1. KR-972: declaration type is a sort (accept) vs term whose type is not a sort (reject).
    for (tag, mk) in sorts {
        cases.push(Case {
            id: format!("COUNCIL-ACC-sort-{tag}"),
            rule: "KR-972 declaration type is a sort",
            premises: vec![],
            kind: Kind::Axiom,
            name: format!("A_{tag}"),
            ty: mk(),
            body: None,
        });
        cases.push(Case {
            id: format!("COUNCIL-REJ-nonsort-{tag}"),
            rule: "KR-972 declaration type is not a sort",
            premises: vec![("D".into(), mk()), ("d".into(), t_named("D"))],
            kind: Kind::Axiom,
            name: format!("bad_{tag}"),
            ty: t_named("d"),
            body: None,
        });
    }

    // 2. KR-974: theorem type must be Prop (accept for Prop, reject for Type / Type 1).
    for (tag, mk) in sorts {
        let accept = tag == "prop";
        cases.push(Case {
            id: format!("COUNCIL-{}-thm-{tag}", if accept { "ACC" } else { "REJ" }),
            rule: "KR-974 theorem type must be Prop",
            premises: vec![("P".into(), mk()), ("hp".into(), t_named("P"))],
            kind: Kind::Theorem,
            name: format!("t_{tag}"),
            ty: t_named("P"),
            body: Some(m_const("hp")),
        });
    }

    // 3. KR-974: definition body matches declared type (accept) vs sort-level mismatch (reject).
    for (tag, mk) in sorts {
        cases.push(Case {
            id: format!("COUNCIL-ACC-def-match-{tag}"),
            rule: "KR-974 def body matches declared type",
            premises: vec![("A".into(), mk()), ("a".into(), t_named("A"))],
            kind: Kind::Def,
            name: format!("f_{tag}"),
            ty: t_named("A"),
            body: Some(m_const("a")),
        });
    }
    cases.push(Case {
        id: "COUNCIL-REJ-sort-level-mismatch".into(),
        rule: "KR-301 sort universe level mismatch",
        premises: vec![],
        kind: Kind::Def,
        name: "bad_sort_level".into(),
        ty: t_type(),
        body: Some(m_sort(&t_type())),
    });
    cases.push(Case {
        id: "COUNCIL-REJ-sort-vs-forall".into(),
        rule: "KR-302 sort vs forall head mismatch",
        premises: vec![],
        kind: Kind::Def,
        name: "bad_sort_forall".into(),
        ty: t_arrow(&t_prop(), &t_prop()),
        body: Some(m_sort(&t_prop())),
    });

    // 4. KR-105: unknown constant in body.
    cases.push(Case {
        id: "COUNCIL-REJ-unknown-const".into(),
        rule: "KR-105 unknown constant",
        premises: vec![("A".into(), t_type())],
        kind: Kind::Def,
        name: "h".into(),
        ty: t_named("A"),
        body: Some(m_const("nope")),
    });

    // 5. KR-107: binder domain is a term, not a type.
    cases.push(Case {
        id: "COUNCIL-REJ-binder-domain".into(),
        rule: "KR-107 binder domain not a type",
        premises: vec![("A".into(), t_type()), ("a".into(), t_named("A"))],
        kind: Kind::Axiom,
        name: "k".into(),
        ty: t_arrow(&t_named("a"), &t_named("A")),
        body: None,
    });

    // 6. KR-107 / KR-302: arrow lambda accept + RigidTypeVar mismatch (`∀ (T : Type), T` vs `∀ (T : Type), Prop`).
    for (tag, mk) in sorts {
        cases.push(Case {
            id: format!("COUNCIL-ACC-arrow-{tag}"),
            rule: "KR-107/KR-974 lambda inhabits arrow",
            premises: vec![("A".into(), mk()), ("a".into(), t_named("A"))],
            kind: Kind::Def,
            name: format!("fn_{tag}"),
            ty: t_arrow(&t_named("A"), &t_named("A")),
            body: Some(m_lambda(&t_named("A"), &m_const("a"))),
        });
    }
    cases.push(Case {
        id: "COUNCIL-REJ-rigid-var-vs-sort".into(),
        rule: "KR-302 rigid local variable vs sort mismatch",
        premises: vec![],
        kind: Kind::Def,
        name: "bad_rigid_var_sort".into(),
        ty: t_poly_type("T", |name, bvar| Ty {
            lean: name.to_string(),
            expr: bvar,
        }),
        body: Some(m_lambda(&t_type(), &m_sort(&t_prop()))),
    });
    cases.push(Case {
        id: "COUNCIL-REJ-rigid-var-vs-forall".into(),
        rule: "KR-302 rigid local variable vs forall mismatch",
        premises: vec![],
        kind: Kind::Def,
        name: "bad_rigid_var_forall".into(),
        ty: t_poly_type("T", |name, bvar| Ty {
            lean: name.to_string(),
            expr: bvar,
        }),
        body: Some(m_lambda(&t_type(), &m_lambda_id(&t_prop()))),
    });
    cases.push(Case {
        id: "COUNCIL-REJ-app-not-function".into(),
        rule: "KR-201 application of non-function term",
        premises: vec![("A".into(), t_type()), ("a".into(), t_named("A"))],
        kind: Kind::Def,
        name: "bad_app_nonfn".into(),
        ty: t_named("A"),
        body: Some(Tm {
            lean: "(a a)".into(),
            expr: Expr::app(cst("a"), cst("a")),
        }),
    });

    cases
}

#[test]
fn both_council_seats_agree_with_pinned_reference_on_accept_and_reject_rule_shapes() {
    let Some(lean) = pinned_lean() else {
        eprintln!(
            "SKIP reference_reject_council: pinned Reference ({}) absent",
            fln_olean::format::PIN_TAG
        );
        return;
    };

    let cases = council_corpus();
    let mut findings = Vec::new();
    let mut pin_accepts = 0usize;
    let mut pin_rejects = 0usize;
    let mut rules = BTreeSet::new();

    for case in &cases {
        rules.insert(case.rule);
        let oracle = ask_reference(&lean, &case.id, &case.source());
        match &oracle {
            OracleVerdict::Accepted => {
                assert!(
                    case.id.starts_with("COUNCIL-ACC-"),
                    "{}: case named as reject was accepted by pinned Reference!",
                    case.id
                );
                pin_accepts += 1;
            }
            OracleVerdict::Rejected(_) => {
                assert!(
                    case.id.starts_with("COUNCIL-REJ-"),
                    "{}: case named as accept was rejected by pinned Reference!",
                    case.id
                );
                pin_rejects += 1;
            }
            OracleVerdict::NotAVerdict(_) => {}
        }

        let (k1_env, k1_decl) = case.build_k1();
        let k1 = ask_k1(&k1_env, &k1_decl);

        let (chk_env, chk_entry) = case.build_checker();
        let chk = ask_checker(&chk_env, &chk_entry);

        let k1_cell = classify_seat("K1", &oracle, &k1);
        let chk_cell = classify_seat("fln-checker", &oracle, &chk);
        println!(
            "council-refdiff id={} rule=\"{}\" oracle={:?} k1={:?} checker={:?}",
            case.id, case.rule, oracle, k1_cell, chk_cell
        );
        if k1_cell != CouncilCell::Agree {
            findings.push(format!("{}: K1 -> {k1_cell:?} (raw: {k1:?})", case.id));
        }
        if chk_cell != CouncilCell::Agree {
            findings.push(format!(
                "{}: fln-checker -> {chk_cell:?} (raw: {chk:?})",
                case.id
            ));
        }
    }

    println!(
        "council-refdiff SUMMARY: total={} pin_accept={} pin_reject={} rules={} findings={}",
        cases.len(),
        pin_accepts,
        pin_rejects,
        rules.len(),
        findings.len()
    );

    assert!(
        findings.is_empty(),
        "two-seat council diverged from pinned Reference on {} item(s):\n  {}",
        findings.len(),
        findings.join("\n  ")
    );
    assert!(pin_accepts >= 10, "expected >=10 pin-accept cases");
    assert!(pin_rejects >= 11, "expected >=11 pin-reject cases");
    assert!(rules.len() >= 8, "expected >=8 distinct rule shapes");
}

#[test]
fn council_comparator_flags_false_accepts_and_deferrals_on_both_seats() {
    let oracle_rej = OracleVerdict::Rejected("type mismatch".into());
    for seat in ["K1", "fln-checker"] {
        assert!(matches!(
            classify_seat(seat, &oracle_rej, &SeatVerdict::Accepted),
            CouncilCell::UnsoundFalseAccept { seat: s, .. } if s == seat
        ));
        assert!(matches!(
            classify_seat(seat, &oracle_rej, &SeatVerdict::Deferred("opaque".into())),
            CouncilCell::DeferredOnReject { seat: s, .. } if s == seat
        ));
    }
}
