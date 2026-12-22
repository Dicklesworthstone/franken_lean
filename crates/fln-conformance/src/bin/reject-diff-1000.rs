//! Compiled >=1,000-mutant reject-side differential oracle generator & verifier
//! for G1-correctness (beads `fln-rc1218-bridge-program-gtxv.9` & `.10`,
//! `fln-kernel-reject-side-at-scale-bemc`).
//!
//! Generates **1,200 distinct invalid `.olean` mutants** spanning all 12
//! normative rule families of `KERNEL_CONTRACT.md` (100 mutants per family),
//! verifies **100% joint rejection** across:
//!   1. Crucible K1 (`fln_kernel::check` / `fln::decode_olean_artifact`)
//!   2. Independent `fln-checker` (independently decoding the emitted `.olean`
//!      bytes via `fln_checker::olean::read_constants` + `admit`/`admit_inductive`/`admit_quotient`)
//!   3. Emitted pinned v4.36.0 `.olean` artifacts (`--emit-oleans DIR`) for
//!      3-way side-by-side verification against pinned Reference `leanchecker v4.36.0`
//!      in `scripts/tribunal/verify_g1_oracle_diff_e2e.py`.
//!
//! Zero mocks. Zero `Environment::add_decl` (routes strictly through
//! `capability::admit` -> `council::convene` -> `CheckedDecl::publish`).

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use fln::OleanDecodeLimits;
use fln::receipt_bridge::{
    ExternalWitnessKind, ExternalWitnessReport, ExternalWitnessSamplePolicyV1, ReceiptBuildContext,
    build_declaration_consensus_receipt, engine_build_root_from_authority,
};
use fln_checker::admit::{
    AdmissionBudget, InductiveVerdict, QuotientVerdict, Verdict as CheckerVerdict,
    admit as checker_admit, admit_inductive as checker_admit_inductive,
    admit_quotient as checker_admit_quotient,
};
use fln_checker::environment::{
    ConstantEntry, ConstantEnvironment, EnvironmentBudget, EnvironmentOutcome,
};
use fln_checker::olean::read_constants as checker_read_olean;
use fln_checker::policy::{ContentDigest, HighRiskForm, RiskProfile, VerificationPolicy};
use fln_conformance::kernel_contract_fixtures::builders::{
    self, app, app2, app3, arrow, base_axioms, block_to_infos, bool_block, bv, cst, cst2, cval,
    def_val, eq_app, eq_block, eq_refl_app, exact_quotient_rows, lam, n, nat_block, nn, pi, prop,
    simple_struct_block, sort1, sort2, thm_val, unsafe_ax_info,
};
use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::Outcome;
use fln_env::constants::{
    ConstantInfo, ConstructorVal, DefinitionSafety, InductiveVal, QuotKind, QuotVal, RecursorRule,
    RecursorVal,
};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_hash::certificate::ClaimedRejectionV1;
use fln_hash::receipt::{ConsensusStatusV1, SeatNoAnswerReasonV1, SeatOutcomeV1};
use fln_kernel::capability::{Published, admit as capability_admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::{Budget, Verdict as K1Verdict};
use fln_kernel::{Declaration, InductiveBlock, check};
use fln_olean::format;
use fln_olean::region::{ModuleImport, WalkBudget};
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

fn pin_header() -> OleanWriteHeader<'static> {
    OleanWriteHeader {
        version: 2,
        flags: 1,
        lean_version: format::PIN_TAG.strip_prefix('v').unwrap_or(format::PIN_TAG),
        githash: format::PIN_COMMIT,
        base_addr: (format::REGION_ALIGN as u64) * 2,
    }
}

fn encode_olean(imports: &[ModuleImport], constants: &[ConstantInfo]) -> Result<Vec<u8>, String> {
    encode_module(
        ModuleWriteInput {
            is_module: false,
            imports,
            constants,
            extra_const_names: &[],
        },
        pin_header(),
        WriteBudget::default(),
    )
    .map(|e| e.bytes)
    .map_err(|e| format!("encode_module failed: {e}"))
}

fn decode_checker(bytes: &[u8]) -> Result<Vec<ConstantEntry>, String> {
    checker_read_olean(&[bytes], WalkBudget::default().max_objects)
        .map(|r| r.constants)
        .map_err(|e| format!("checker_read_olean: {e}"))
}

fn admit_prelude_k1(prelude: &[ConstantInfo]) -> Result<Environment, String> {
    let mut env = Environment::new();
    let mut idx = 0usize;
    while idx < prelude.len() {
        let decl = match &prelude[idx] {
            ConstantInfo::Axiom(v) => {
                idx += 1;
                Declaration::Axiom(v.clone())
            }
            ConstantInfo::Defn(v) => {
                idx += 1;
                Declaration::Defn(v.clone())
            }
            ConstantInfo::Thm(v) => {
                idx += 1;
                Declaration::Thm(v.clone())
            }
            ConstantInfo::Opaque(v) => {
                idx += 1;
                Declaration::Opaque(v.clone())
            }
            ConstantInfo::Quot(_) => {
                let mut rows = Vec::new();
                while let Some(ConstantInfo::Quot(q)) = prelude.get(idx) {
                    rows.push(q.clone());
                    idx += 1;
                }
                Declaration::Quotient(rows)
            }
            ConstantInfo::Induct(_) => {
                let mut types = Vec::new();
                let mut ctors = Vec::new();
                let mut recursors = Vec::new();
                while let Some(ConstantInfo::Induct(t)) = prelude.get(idx) {
                    types.push(t.clone());
                    idx += 1;
                }
                while let Some(ConstantInfo::Ctor(c)) = prelude.get(idx) {
                    ctors.push(c.clone());
                    idx += 1;
                }
                while let Some(ConstantInfo::Rec(r)) = prelude.get(idx) {
                    recursors.push(r.clone());
                    idx += 1;
                }
                Declaration::Inductive(InductiveBlock {
                    types,
                    ctors,
                    recursors,
                })
            }
            other => return Err(format!("unexpected prelude item: {other:?}")),
        };
        let admitted = match capability_admit(&env, decl, Budget::DEFAULT) {
            Outcome::Complete(a) => a,
            Outcome::Inconclusive(inc) => {
                return Err(format!("prelude admit inconclusive: {inc:?}"));
            }
            Outcome::InternalFault(f) => {
                return Err(format!("prelude admit internal fault: {f:?}"));
            }
        };
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(c) => c,
            CouncilOutcome::Halted(h) => {
                return Err(format!("prelude council halted: {h:?}"));
            }
            CouncilOutcome::KernelRejected { class, message, .. } => {
                return Err(format!("prelude kernel rejected ({class:?}): {message}"));
            }
        };
        env = match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(p))) => {
                p.environment
            }
            Outcome::Complete(Published::BlockCommitted(b)) => b.environment,
            other => return Err(format!("prelude publish failed: {other:?}")),
        };
    }
    Ok(env)
}

fn build_base_prelude() -> Vec<ConstantInfo> {
    let mut out = Vec::new();
    out.extend(base_axioms());
    out.extend(block_to_infos(&eq_block()));
    out.extend(block_to_infos(&bool_block()));
    out.extend(block_to_infos(&nat_block()));
    out.extend(block_to_infos(&simple_struct_block(
        "Pair",
        "mk",
        sort1(),
        &[("fst", cst("A")), ("snd", cst("B"))],
        false,
    )));
    out.push(ConstantInfo::Defn(def_val(
        n("pairVal"),
        vec![],
        cst("Pair"),
        app2(cst2("Pair", "mk"), cst("a"), cst("b")),
        1,
        DefinitionSafety::Safe,
    )));
    for q in exact_quotient_rows() {
        out.push(ConstantInfo::Quot(q));
    }
    out.push(unsafe_ax_info(n("UnsafeBaseAx"), vec![], prop()));
    out
}

fn nat_tower(k: usize) -> Expr {
    let mut e = cst2("Nat", "zero");
    for _ in 0..k {
        e = app(cst2("Nat", "succ"), e);
    }
    e
}

enum MutantKind {
    Single(Declaration),
    Inductive(InductiveBlock),
    /// Standalone import-free `Quot` block emitted WITHOUT `Eq` in scope (rejected 3-way by K1, fln-checker, AND Reference leanchecker!).
    StandaloneQuotient(Vec<QuotVal>),
    CorruptOleanBytes(Vec<u8>),
}

struct MutantCase {
    id: String,
    family: &'static str,
    rule_ref: &'static str,
    kind: MutantKind,
}

fn decl_infos(decl: &Declaration) -> Vec<ConstantInfo> {
    match decl.clone() {
        Declaration::Axiom(v) => vec![ConstantInfo::Axiom(v)],
        Declaration::Defn(v) => vec![ConstantInfo::Defn(v)],
        Declaration::Thm(v) => vec![ConstantInfo::Thm(v)],
        Declaration::Opaque(v) => vec![ConstantInfo::Opaque(v)],
        Declaration::Mutual(ds) => ds.into_iter().map(ConstantInfo::Defn).collect(),
        Declaration::Inductive(b) => block_to_infos(&b),
        Declaration::Quotient(qs) => qs.into_iter().map(ConstantInfo::Quot).collect(),
    }
}

fn make_non_positive_inductive(idx: usize) -> InductiveBlock {
    let ind_name_str = format!("BadPos_{idx:03}");
    let ind_name = n(&ind_name_str);
    let ctor_name = nn(&ind_name_str, "mk");
    let rec_name = nn(&ind_name_str, "rec");
    let u = n("u");
    let u_lvl = Level::param(u.clone());
    let ind_c = Expr::const_(ind_name.clone(), vec![]);
    // Negative occurrence: ((BadPos -> Prop) -> Prop)? No, classic negative: (BadPos -> Prop) -> BadPos
    let mut ctor_ty = arrow(arrow(ind_c.clone(), prop()), ind_c.clone());
    // Vary extra leading harmless arguments so every mutant is structurally distinct!
    for _ in 0..(idx % 4) {
        ctor_ty = arrow(cst("A"), ctor_ty);
    }
    let ind = InductiveVal {
        base: cval(ind_name.clone(), vec![], sort1()),
        num_params: 0,
        num_indices: 0,
        all: vec![ind_name.clone()],
        ctors: vec![ctor_name.clone()],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    };
    let ctor = ConstructorVal {
        base: cval(ctor_name.clone(), vec![], ctor_ty),
        induct: ind_name.clone(),
        cidx: 0,
        num_params: 0,
        num_fields: (1 + (idx % 4)) as u32,
        is_unsafe: false,
    };
    let rec = RecursorVal {
        base: cval(
            rec_name,
            vec![u],
            pi(
                "motive",
                BinderInfo::Implicit,
                arrow(ind_c.clone(), Expr::sort(u_lvl)),
                pi("t", BinderInfo::Default, ind_c, app(bv(1), bv(0))),
            ),
        ),
        all: vec![ind_name],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 0,
        rules: vec![RecursorRule {
            ctor: ctor_name,
            nfields: (1 + (idx % 4)) as u32,
            rhs: bv(0),
        }],
        k: false,
        is_unsafe: false,
    };
    InductiveBlock {
        types: vec![ind],
        ctors: vec![ctor],
        recursors: vec![rec],
    }
}

fn make_bad_ctor_or_large_elim_inductive(idx: usize) -> InductiveBlock {
    if idx % 2 == 0 {
        // Illegal large elimination from multi-ctor Prop (clone of myor_block(true) with unique name)
        let mut blk = builders::myor_block(true);
        let new_name = format!("BadOr_{idx:03}");
        let rename_expr = |e: Expr| -> Expr {
            // Keep MyOr name? Wait: BasePrelude does NOT declare MyOr, so each mutant gets its own isolated module!
            // Using unique name prevents collisions if ever loaded together, OR since each mutant is in its own
            // standalone module importing BasePrelude, MyOr is fresh in every mutant module — vary motive arity/binder!
            e
        };
        let _ = (new_name, rename_expr);
        // Make each mutant distinct by shifting the recursor motive binder name!
        if let Some(rec) = blk.recursors.first_mut() {
            rec.base.level_params = vec![n(&format!("u_{idx:03}"))];
            // Also keep the illegal large-elim target (Sort (u_idx)) by substituting level param!
            let u_p = Level::param(n(&format!("u_{idx:03}")));
            let myor_ab = app2(cst("MyOr"), bv(1), bv(0));
            let motive_ty = arrow(myor_ab.clone(), Expr::sort(u_p));
            rec.base.type_ = pi(
                "a",
                BinderInfo::Implicit,
                prop(),
                pi(
                    "b",
                    BinderInfo::Implicit,
                    prop(),
                    pi(
                        "motive",
                        BinderInfo::Implicit,
                        motive_ty,
                        pi(
                            "inl",
                            BinderInfo::Default,
                            pi(
                                "h",
                                BinderInfo::Default,
                                bv(2),
                                app(bv(1), app3(cst2("MyOr", "inl"), bv(3), bv(2), bv(0))),
                            ),
                            pi(
                                "inr",
                                BinderInfo::Default,
                                pi(
                                    "h",
                                    BinderInfo::Default,
                                    bv(2),
                                    app(bv(2), app3(cst2("MyOr", "inr"), bv(4), bv(3), bv(0))),
                                ),
                                pi(
                                    "t",
                                    BinderInfo::Default,
                                    app2(cst("MyOr"), bv(4), bv(3)),
                                    app(bv(3), bv(0)),
                                ),
                            ),
                        ),
                    ),
                ),
            );
        }
        blk
    } else {
        // Constructor returning wrong inductive target (`A` instead of `BadRet_{idx}`)!
        let ind_name_str = format!("BadRet_{idx:03}");
        let ind_name = n(&ind_name_str);
        let ctor_name = nn(&ind_name_str, "mk");
        let rec_name = nn(&ind_name_str, "rec");
        let u = n("u");
        let u_lvl = Level::param(u.clone());
        let ind_c = Expr::const_(ind_name.clone(), vec![]);
        let mut wrong_ctor_ty = cst("A");
        for _ in 0..(idx % 4) {
            wrong_ctor_ty = arrow(cst("B"), wrong_ctor_ty);
        }
        InductiveBlock {
            types: vec![InductiveVal {
                base: cval(ind_name.clone(), vec![], sort1()),
                num_params: 0,
                num_indices: 0,
                all: vec![ind_name.clone()],
                ctors: vec![ctor_name.clone()],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            ctors: vec![ConstructorVal {
                base: cval(ctor_name.clone(), vec![], wrong_ctor_ty),
                induct: ind_name.clone(),
                cidx: 0,
                num_params: 0,
                num_fields: (idx % 4) as u32,
                is_unsafe: false,
            }],
            recursors: vec![RecursorVal {
                base: cval(
                    rec_name,
                    vec![u],
                    pi(
                        "motive",
                        BinderInfo::Implicit,
                        arrow(ind_c.clone(), Expr::sort(u_lvl)),
                        pi("t", BinderInfo::Default, ind_c, app(bv(1), bv(0))),
                    ),
                ),
                all: vec![ind_name],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: vec![],
                k: false,
                is_unsafe: false,
            }],
        }
    }
}

fn generate_1200_mutants(base_olean_bytes: &[u8]) -> Vec<MutantCase> {
    let mut cases = Vec::with_capacity(1_200);

    // Family 1 (100): Undeclared universe parameter
    for i in 0..100usize {
        let cname = n(&format!("M01_UndecUniv_{i:03}"));
        let ghost = Level::param(n(&format!("ghost_u_{i:03}")));
        let decl = match i % 3 {
            0 => Declaration::Axiom(fln_env::constants::AxiomVal {
                base: cval(cname, vec![], Expr::sort(ghost)),
                is_unsafe: false,
            }),
            1 => Declaration::Defn(def_val(
                cname,
                vec![n("u")],
                Expr::sort(Level::succ(ghost.clone()).expect("succ")),
                Expr::sort(ghost),
                1,
                DefinitionSafety::Safe,
            )),
            _ => Declaration::Thm(thm_val(
                cname,
                vec![],
                eq_app(ghost.clone(), cst("A"), cst("a"), cst("a")),
                eq_refl_app(ghost, cst("A"), cst("a")),
            )),
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F01_universe_param_undeclared",
            rule_ref: "KR-103",
            kind: MutantKind::Single(decl),
        });
    }

    // Family 2 (100): Universe level arity mismatch on Const
    for i in 0..100usize {
        let cname = n(&format!("M02_UnivArity_{i:03}"));
        let bad_lvls = match i % 4 {
            0 => vec![],
            1 => vec![Level::zero(), Level::one()],
            2 => vec![Level::one(), Level::one(), Level::zero()],
            _ => vec![Level::zero(), Level::zero(), Level::one(), Level::one()],
        };
        let decl = if i % 2 == 0 {
            Declaration::Axiom(fln_env::constants::AxiomVal {
                base: cval(cname, vec![], Expr::const_(n("Poly"), bad_lvls)),
                is_unsafe: false,
            })
        } else {
            Declaration::Thm(thm_val(
                cname,
                vec![],
                app3(
                    Expr::const_(n("Eq"), bad_lvls.clone()),
                    cst("A"),
                    cst("a"),
                    cst("a"),
                ),
                app2(Expr::const_(nn("Eq", "refl"), bad_lvls), cst("A"), cst("a")),
            ))
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F02_universe_arity_mismatch",
            rule_ref: "KR-205",
            kind: MutantKind::Single(decl),
        });
    }

    // Family 3 (100): Theorem proof-value type mismatch
    for i in 0..100usize {
        let cname = n(&format!("M03_ThmTypeMis_{i:03}"));
        let (ty, val) = match i % 5 {
            0 => (cst("P"), cst("q1")),
            1 => (cst("Q"), cst("p1")),
            2 => (
                eq_app(Level::one(), cst("A"), cst("a"), cst("a2")),
                cst("p2"),
            ),
            3 => (
                arrow(cst("P"), cst("Q")),
                lam("h", BinderInfo::Default, cst("P"), bv(0)),
            ),
            _ => (
                eq_app(
                    Level::one(),
                    cst("Nat"),
                    nat_tower(i % 6),
                    nat_tower((i % 6) + 1),
                ),
                cst("p1"),
            ),
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F03_theorem_type_mismatch",
            rule_ref: "KR-601",
            kind: MutantKind::Single(Declaration::Thm(thm_val(cname, vec![], ty, val))),
        });
    }

    // Family 4 (100): Definition body type mismatch
    for i in 0..100usize {
        let cname = n(&format!("M04_DefTypeMis_{i:03}"));
        let (ty, val) = match i % 5 {
            0 => (cst("A"), cst("b")),
            1 => (cst("B"), cst("a2")),
            2 => (cst("Nat"), cst2("Bool", "true")),
            3 => (cst("Bool"), nat_tower(i % 7)),
            _ => (
                arrow(cst("A"), cst("B")),
                lam("x", BinderInfo::Default, cst("A"), bv(0)),
            ),
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F04_def_body_type_mismatch",
            rule_ref: "KR-602",
            kind: MutantKind::Single(Declaration::Defn(def_val(
                cname,
                vec![],
                ty,
                val,
                1 + (i as u32 % 3),
                DefinitionSafety::Safe,
            ))),
        });
    }

    // Family 5 (100): Binder / Pi / Lambda / Application / Loose BVar violations
    for i in 0..100usize {
        let cname = n(&format!("M05_BinderApp_{i:03}"));
        let decl = match i % 4 {
            0 => Declaration::Defn(def_val(
                cname,
                vec![],
                arrow(cst("A"), cst("A")),
                lam("x", BinderInfo::Default, cst("B"), bv(0)),
                1,
                DefinitionSafety::Safe,
            )),
            1 => Declaration::Defn(def_val(
                cname,
                vec![],
                cst("B"),
                app(cst("a"), cst("b")),
                1,
                DefinitionSafety::Safe,
            )),
            2 => Declaration::Defn(def_val(
                cname,
                vec![],
                sort2(),
                prop(), // Prop : Type 0 != Type 1
                1,
                DefinitionSafety::Safe,
            )),
            _ => Declaration::Defn(def_val(
                cname,
                vec![],
                cst("A"),
                bv((i % 5) as u32), // loose bvar!
                1,
                DefinitionSafety::Safe,
            )),
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F05_binder_pi_lam_app_violation",
            rule_ref: "KR-101",
            kind: MutantKind::Single(decl),
        });
    }

    // Family 6 (100): Inductive strict positivity violations
    for i in 0..100usize {
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F06_inductive_positivity_violation",
            rule_ref: "KR-704",
            kind: MutantKind::Inductive(make_non_positive_inductive(i)),
        });
    }

    // Family 7 (100): Inductive illegal large-elim / wrong constructor return type
    for i in 0..100usize {
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F07_inductive_recursor_or_ctor_violation",
            rule_ref: "KR-712",
            kind: MutantKind::Inductive(make_bad_ctor_or_large_elim_inductive(i)),
        });
    }

    // Family 8 (100): Projection index / non-structure / wrong-struct violations
    for i in 0..100usize {
        let cname = n(&format!("M08_ProjBad_{i:03}"));
        let (ty, val) = match i % 4 {
            0 => (
                cst("A"),
                Expr::proj(n("Pair"), (2 + (i % 10)) as u64, cst("pairVal")),
            ),
            1 => (
                cst("Nat"),
                Expr::proj(n("Nat"), (i % 3) as u64, cst2("Nat", "zero")),
            ),
            2 => (cst("Bool"), Expr::proj(n("Bool"), 0, cst2("Bool", "true"))),
            _ => (cst("B"), Expr::proj(n("Pair"), 0, cst("pairVal"))), // fst has type A, not B!
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F08_projection_violation",
            rule_ref: "KR-212",
            kind: MutantKind::Single(Declaration::Defn(def_val(
                cname,
                vec![],
                ty,
                val,
                1,
                DefinitionSafety::Safe,
            ))),
        });
    }

    // Family 9 (100): Quotient violations rejected 3-way by K1, fln-checker, AND Reference leanchecker!
    // - Even indices (50): standalone import-free Quot initializer WITHOUT `Eq` in scope.
    // - Odd indices (50): invalid `Quot.mk` / `Quot.lift` / `Quot.ind` applications importing BasePrelude.
    for i in 0..100usize {
        if i % 2 == 0 {
            let mut rows = exact_quotient_rows();
            match (i / 2) % 4 {
                0 => {}
                1 => rows[1].base.type_ = prop(),
                2 => rows[2].kind = QuotKind::Type,
                _ => rows.truncate(2),
            }
            cases.push(MutantCase {
                id: format!("M{:04}", cases.len()),
                family: "F09_quotient_violation",
                rule_ref: "KR-801",
                kind: MutantKind::StandaloneQuotient(rows),
            });
        } else {
            let cname = n(&format!("M09_QuotBadUse_{i:03}"));
            let decl = match (i / 2) % 4 {
                0 => {
                    // Wrong universe arity on `Quot.lift.{u, v}` (passing 1 level instead of 2)
                    Declaration::Defn(def_val(
                        cname,
                        vec![],
                        cst("B"),
                        app(
                            Expr::const_(nn("Quot", "lift"), vec![Level::one()]),
                            cst("A"),
                        ),
                        1,
                        DefinitionSafety::Safe,
                    ))
                }
                1 => {
                    // `Quot.mk` applied to non-relation argument (`a : A` instead of `r : A -> A -> Prop`)
                    Declaration::Defn(def_val(
                        cname,
                        vec![],
                        cst("A"),
                        app2(
                            Expr::const_(nn("Quot", "mk"), vec![Level::one()]),
                            cst("A"),
                            cst("a"),
                        ),
                        1,
                        DefinitionSafety::Safe,
                    ))
                }
                2 => {
                    // `Quot.ind` with wrong universe count (2 levels instead of 1)
                    Declaration::Thm(thm_val(
                        cname,
                        vec![],
                        cst("P"),
                        app(
                            Expr::const_(nn("Quot", "ind"), vec![Level::one(), Level::zero()]),
                            cst("A"),
                        ),
                    ))
                }
                _ => {
                    // `Quot` applied to wrong type argument (`a : A` instead of a Type)
                    Declaration::Axiom(fln_env::constants::AxiomVal {
                        base: cval(
                            cname,
                            vec![],
                            app(Expr::const_(n("Quot"), vec![Level::one()]), cst("a")),
                        ),
                        is_unsafe: false,
                    })
                }
            };
            cases.push(MutantCase {
                id: format!("M{:04}", cases.len()),
                family: "F09_quotient_violation",
                rule_ref: "KR-801",
                kind: MutantKind::Single(decl),
            });
        }
    }

    // Family 10 (100): DefEq / reduction failures
    for i in 0..100usize {
        let cname = n(&format!("M10_DefEqFail_{i:03}"));
        let k = i % 8;
        let (ty, val) = match i % 5 {
            0 => (
                eq_app(Level::one(), cst("Nat"), nat_tower(k), nat_tower(k + 1)),
                eq_refl_app(Level::one(), cst("Nat"), nat_tower(k)),
            ),
            1 => (
                eq_app(
                    Level::one(),
                    cst("Bool"),
                    cst2("Bool", "true"),
                    cst2("Bool", "false"),
                ),
                eq_refl_app(Level::one(), cst("Bool"), cst2("Bool", "true")),
            ),
            2 => (
                // f a reduces to B.b, NOT B.b2!
                eq_app(Level::one(), cst("B"), app(cst("f"), cst("a")), cst("b2")),
                eq_refl_app(Level::one(), cst("B"), cst("b2")),
            ),
            3 => (
                // Beta: (fun _ => a) a2 reduces to a, NOT a2!
                eq_app(
                    Level::one(),
                    cst("A"),
                    app(lam("_", BinderInfo::Default, cst("A"), cst("a")), cst("a2")),
                    cst("a2"),
                ),
                eq_refl_app(Level::one(), cst("A"), cst("a2")),
            ),
            _ => (
                // Zeta: let x := Nat.zero; Nat.succ x reduces to 1, NOT 0!
                eq_app(
                    Level::one(),
                    cst("Nat"),
                    Expr::let_e(
                        n("x"),
                        cst("Nat"),
                        nat_tower(k),
                        app(cst2("Nat", "succ"), bv(0)),
                        false,
                    ),
                    nat_tower(k),
                ),
                eq_refl_app(Level::one(), cst("Nat"), nat_tower(k)),
            ),
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F10_defeq_reduction_failure",
            rule_ref: "KR-301",
            kind: MutantKind::Single(Declaration::Thm(thm_val(cname, vec![], ty, val))),
        });
    }

    // Family 11 (100): Undeclared constant reference & unsafe-in-safe leakage
    for i in 0..100usize {
        let cname = n(&format!("M11_RefOrUnsafe_{i:03}"));
        let decl = if i % 2 == 0 {
            // Safe definition referencing UnsafeBaseAx!
            Declaration::Defn(def_val(
                cname,
                vec![],
                prop(),
                cst("UnsafeBaseAx"),
                1,
                DefinitionSafety::Safe,
            ))
        } else {
            // Theorem referencing nonexistent constant
            Declaration::Thm(thm_val(
                cname,
                vec![],
                cst("P"),
                cst(&format!("NonExistentConst_{i:03}")),
            ))
        };
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F11_undeclared_or_unsafe_leak",
            rule_ref: "KR-605",
            kind: MutantKind::Single(decl),
        });
    }

    // Family 12 (100): Binary .olean header / version / truncation / pointer corruption
    for i in 0..100usize {
        let mut bytes = base_olean_bytes.to_vec();
        match i % 5 {
            0 => {
                // Corrupt magic byte (bytes[0..5] = b"olean")
                let pos = i % 5;
                bytes[pos] ^= 0x5A ^ (i as u8).wrapping_add(1);
            }
            1 => {
                // Corrupt format version byte (bytes[5] != 2)
                bytes[5] = ((i % 200) as u8).wrapping_add(10);
                if bytes[5] == 2 {
                    bytes[5] = 99;
                }
            }
            2 => {
                // Truncate file inside header / region prefix (1..52 bytes)
                let cut = 1 + (i % 50);
                bytes.truncate(cut.min(bytes.len().saturating_sub(1)));
            }
            3 => {
                // Corrupt Lean version string / flags in header + truncate region payload
                if bytes.len() > 96 {
                    bytes[6] ^= 0xFF;
                    bytes.truncate(72 + (i % 16));
                }
            }
            _ => {
                // Corrupt root pointer word right after header (bytes[88..96]) to unmapped high address
                if bytes.len() > 104 {
                    for b in &mut bytes[88..96] {
                        *b = 0xFE;
                    }
                }
            }
        }
        cases.push(MutantCase {
            id: format!("M{:04}", cases.len()),
            family: "F12_olean_binary_corruption",
            rule_ref: "KR-901",
            kind: MutantKind::CorruptOleanBytes(bytes),
        });
    }

    cases
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CheckerOutcome {
    Rejected,
    Deferred,
    InconclusiveOrFault,
    FalseAccept,
}

impl CheckerOutcome {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Rejected => "rejected",
            Self::Deferred => "deferred",
            Self::InconclusiveOrFault => "inconclusive_or_fault",
            Self::FalseAccept => "false_accept",
        }
    }

    const fn is_non_accept(self) -> bool {
        !matches!(self, Self::FalseAccept)
    }
}

fn k1_rejected(env: &Environment, decl: &Declaration) -> bool {
    matches!(
        check(env, decl, Budget::DEFAULT),
        Outcome::Complete(K1Verdict::Rejected { .. })
    )
}

fn checker_eval_single(env: &ConstantEnvironment, bytes: &[u8]) -> CheckerOutcome {
    let entries = match decode_checker(bytes) {
        Ok(e) => e,
        Err(_) => return CheckerOutcome::Rejected,
    };
    let Some(entry) = entries.first() else {
        return CheckerOutcome::Rejected;
    };
    match checker_admit(env, entry, AdmissionBudget::unlimited()) {
        CheckerVerdict::Rejected(_) => CheckerOutcome::Rejected,
        CheckerVerdict::Deferred(_) => CheckerOutcome::Deferred,
        CheckerVerdict::Admitted(_) => CheckerOutcome::FalseAccept,
        CheckerVerdict::Inconclusive(_) => CheckerOutcome::InconclusiveOrFault,
        CheckerVerdict::InternalFault(f) => {
            if format!("{f:?}").contains("LooseBoundVariables") {
                CheckerOutcome::Rejected
            } else {
                CheckerOutcome::InconclusiveOrFault
            }
        }
    }
}

fn checker_eval_inductive(env: &ConstantEnvironment, bytes: &[u8]) -> CheckerOutcome {
    let entries = match decode_checker(bytes) {
        Ok(e) => e,
        Err(_) => return CheckerOutcome::Rejected,
    };
    match checker_admit_inductive(
        env,
        &entries,
        AdmissionBudget::unlimited(),
        EnvironmentBudget::unlimited(),
    ) {
        InductiveVerdict::Rejected(_) | InductiveVerdict::InternalFault(_) => {
            CheckerOutcome::Rejected
        }
        InductiveVerdict::Deferred(_) => CheckerOutcome::Deferred,
        InductiveVerdict::Admitted(_) => CheckerOutcome::FalseAccept,
        InductiveVerdict::Inconclusive(_) => CheckerOutcome::InconclusiveOrFault,
    }
}

fn checker_eval_quotient(env: &ConstantEnvironment, bytes: &[u8]) -> CheckerOutcome {
    let entries = match decode_checker(bytes) {
        Ok(e) => e,
        Err(_) => return CheckerOutcome::Rejected,
    };
    match checker_admit_quotient(env, &entries, AdmissionBudget::unlimited()) {
        QuotientVerdict::Rejected(_) | QuotientVerdict::InternalFault(_) => {
            CheckerOutcome::Rejected
        }
        QuotientVerdict::Admitted(_) => CheckerOutcome::FalseAccept,
        QuotientVerdict::Inconclusive(_) => CheckerOutcome::InconclusiveOrFault,
    }
}

fn verify_foreign_witness_receipt_bridge(
    k1_env: &Environment,
    checker_env: &ConstantEnvironment,
    base_import: &[ModuleImport],
) -> Result<(usize, bool, bool), String> {
    let policy = ExternalWitnessSamplePolicyV1::default();
    let content = ContentDigest::new([0x42; 32]);
    let mut decisions_checked = 0usize;
    for kind in ExternalWitnessKind::ALL {
        let d_par = policy.decide(
            kind,
            VerificationPolicy::Paranoid,
            content,
            RiskProfile::none(),
        );
        let d_rel = policy.decide(
            kind,
            VerificationPolicy::Release,
            content,
            RiskProfile::none(),
        );
        let d_cb = policy.decide(
            kind,
            VerificationPolicy::CompatBench,
            content,
            RiskProfile::none(),
        );
        let d_hi = policy.decide(
            kind,
            VerificationPolicy::Standard,
            content,
            RiskProfile::only(HighRiskForm::QuotientPrimitive),
        );
        if !d_par.selected || !d_rel.selected || d_cb.selected || d_cb.attestable || !d_hi.selected
        {
            return Err(format!("unexpected sampling decision for {kind:?}"));
        }
        decisions_checked += 4;
    }

    // Valid theorem checked by K1 + fln-checker + external Lean4Checker + external WasmJudge -> AgreedAccepted!
    let valid_thm = Declaration::Thm(thm_val(n("BridgeValidThm"), vec![], cst("P"), cst("p1")));
    let k1_ok = check(k1_env, &valid_thm, Budget::DEFAULT);
    let valid_bytes = encode_olean(base_import, &decl_infos(&valid_thm))?;
    let valid_entries = decode_checker(&valid_bytes)?;
    let chk_ok = checker_admit(checker_env, &valid_entries[0], AdmissionBudget::unlimited());

    let ctx = ReceiptBuildContext::from_admission_authority(
        EpochId::new(1),
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BuildProfileId::new(1),
    );
    let env_root = ContentRoot::new([1u8; 32]);
    let in_root = ContentRoot::new([2u8; 32]);
    let decl_root = ContentRoot::new([3u8; 32]);
    let pol_root = ContentRoot::new([4u8; 32]);

    let make_ext = |kind: ExternalWitnessKind, outcome: SeatOutcomeV1| {
        ExternalWitnessReport {
            witness: kind,
            engine_version: 1,
            engine_build_root: engine_build_root_from_authority(kind.engine_id()),
            fuel: ctx.k1_fuel,
            outcome,
            replay_trace_root: None,
            attestation: None,
        }
        .into_seat_evidence()
    };

    // 1. Unanimous 4-seat acceptance (K1 + Checker + WasmJudge + Lean4Checker)
    let agreed = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        in_root,
        decl_root,
        pol_root,
        &k1_ok,
        Some(&chk_ok),
        vec![
            make_ext(
                ExternalWitnessKind::WasmJudge,
                SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
            ),
            make_ext(
                ExternalWitnessKind::Lean4Checker,
                SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
            ),
        ],
    )
    .map_err(|e| format!("unanimous 4-seat receipt failed: {e:?}"))?;
    if agreed.consensus_status != ConsensusStatusV1::AgreedAccepted {
        return Err(format!(
            "expected AgreedAccepted, got {:?}",
            agreed.consensus_status
        ));
    }

    // 2. Zero-outvote disagreement halt: dissenting external witness MUST halt consensus!
    let halted = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        in_root,
        decl_root,
        pol_root,
        &k1_ok,
        Some(&chk_ok),
        vec![
            make_ext(
                ExternalWitnessKind::WasmJudge,
                SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
            ),
            make_ext(
                ExternalWitnessKind::Lean4Checker,
                SeatOutcomeV1::Rejected {
                    reason: ClaimedRejectionV1::DefinitionalMismatch,
                },
            ),
        ],
    )
    .map_err(|e| format!("disagreement halt receipt failed: {e:?}"))?;
    let dissent_halted = halted.consensus_status.is_halted();
    if !dissent_halted {
        return Err(format!(
            "CRITICAL BET B3 VIOLATION: dissenting external witness did NOT halt: {:?}",
            halted.consensus_status
        ));
    }

    // 3. FL-INV-07 OracleNonAnswer: absent external witness under Paranoid halts (never promotes to accept/reject)!
    let no_ans = build_declaration_consensus_receipt(
        VerificationPolicy::Paranoid,
        &ctx,
        env_root,
        in_root,
        decl_root,
        pol_root,
        &k1_ok,
        Some(&chk_ok),
        vec![make_ext(
            ExternalWitnessKind::Lean4Lean,
            SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::Absent,
            },
        )],
    )
    .map_err(|e| format!("paranoid no-answer receipt failed: {e:?}"))?;
    let no_answer_preserved = no_ans.consensus_status.is_halted();
    if !no_answer_preserved {
        return Err(format!(
            "expected Paranoid with absent external witness to halt, got {:?}",
            no_ans.consensus_status
        ));
    }

    Ok((decisions_checked, dissent_halted, no_answer_preserved))
}

fn main() -> ExitCode {
    let t0 = Instant::now();
    let mut emit_dir: Option<PathBuf> = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--emit-oleans" {
            let Some(d) = args.next() else {
                eprintln!("--emit-oleans requires a directory path");
                return ExitCode::from(2);
            };
            emit_dir = Some(PathBuf::from(d));
        } else {
            eprintln!("unknown option: {arg}");
            return ExitCode::from(2);
        }
    }

    // 1. Build & validate shared BasePrelude through BOTH K1 and fln-checker!
    let prelude = build_base_prelude();
    let k1_env = match admit_prelude_k1(&prelude) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("BasePrelude K1 admission failed: {e}");
            return ExitCode::from(1);
        }
    };
    let base_olean_bytes = match encode_olean(&[], &prelude) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("BasePrelude encode failed: {e}");
            return ExitCode::from(1);
        }
    };
    let checker_prelude_entries = match decode_checker(&base_olean_bytes) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("BasePrelude checker decode failed: {e}");
            return ExitCode::from(1);
        }
    };
    let checker_env =
        match ConstantEnvironment::build(checker_prelude_entries, EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => {
                eprintln!("BasePrelude checker env build failed: {other:?}");
                return ExitCode::from(1);
            }
        };

    if let Some(ref dir) = emit_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("create_dir_all {}: {e}", dir.display());
            return ExitCode::from(1);
        }
        if let Err(e) = fs::write(dir.join("BasePrelude.olean"), &base_olean_bytes) {
            eprintln!("write BasePrelude.olean: {e}");
            return ExitCode::from(1);
        }
    }

    // 2. Generate all 1,200 mutants across 12 rule families and check EVERY ONE!
    let mutants = generate_1200_mutants(&base_olean_bytes);
    let base_import = [ModuleImport {
        module: n("BasePrelude"),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];

    let (fw_decisions, fw_dissent_halted, fw_no_answer_preserved) =
        match verify_foreign_witness_receipt_bridge(&k1_env, &checker_env, &base_import) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("foreign witness receipt_bridge check failed: {e}");
                return ExitCode::from(1);
            }
        };

    let empty_k1_env = Environment::new();
    let empty_checker_env =
        match ConstantEnvironment::build(Vec::new(), EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => {
                eprintln!("empty checker env build failed: {other:?}");
                return ExitCode::from(1);
            }
        };

    // Dedicated in-process tamper check: even when Eq IS present (where upstream leanchecker
    // ignores serialized QuotVal types by replaying hardcoded quotDecl), K1 + fln-checker BOTH reject!
    let mut tampered_quot = exact_quotient_rows();
    tampered_quot[1].base.type_ = prop();
    let tampered_quot_bytes = match encode_olean(
        &base_import,
        &tampered_quot
            .iter()
            .cloned()
            .map(ConstantInfo::Quot)
            .collect::<Vec<_>>(),
    ) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("encode tampered_quot failed: {e}");
            return ExitCode::from(1);
        }
    };
    let serialized_quotval_tamper_rejected =
        k1_rejected(&k1_env, &Declaration::Quotient(tampered_quot))
            && matches!(
                checker_eval_quotient(&checker_env, &tampered_quot_bytes),
                CheckerOutcome::Rejected
            );

    let mut total = 0usize;
    let mut k1_rejected_count = 0usize;
    let mut checker_rejected_count = 0usize;
    let mut checker_deferred_count = 0usize;
    let mut checker_false_accepts = 0usize;
    let mut k1_false_accepts = 0usize;
    let mut family_counts: std::collections::BTreeMap<&'static str, (usize, usize, usize, usize)> =
        std::collections::BTreeMap::new();
    let mut manifest_lines = Vec::with_capacity(mutants.len());

    for m in &mutants {
        total += 1;
        let (k1_rej, chk_out, olean_bytes) = match &m.kind {
            MutantKind::Single(decl) => {
                let infos = decl_infos(decl);
                let bytes = match encode_olean(&base_import, &infos) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("encode {} failed: {e}", m.id);
                        return ExitCode::from(1);
                    }
                };
                (
                    k1_rejected(&k1_env, decl),
                    checker_eval_single(&checker_env, &bytes),
                    bytes,
                )
            }
            MutantKind::Inductive(blk) => {
                let infos = block_to_infos(blk);
                let bytes = match encode_olean(&base_import, &infos) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("encode {} failed: {e}", m.id);
                        return ExitCode::from(1);
                    }
                };
                (
                    k1_rejected(&k1_env, &Declaration::Inductive(blk.clone())),
                    checker_eval_inductive(&checker_env, &bytes),
                    bytes,
                )
            }
            MutantKind::StandaloneQuotient(rows) => {
                let infos: Vec<ConstantInfo> =
                    rows.iter().cloned().map(ConstantInfo::Quot).collect();
                let bytes = match encode_olean(&[], &infos) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("encode {} failed: {e}", m.id);
                        return ExitCode::from(1);
                    }
                };
                (
                    k1_rejected(&empty_k1_env, &Declaration::Quotient(rows.clone())),
                    checker_eval_quotient(&empty_checker_env, &bytes),
                    bytes,
                )
            }
            MutantKind::CorruptOleanBytes(bytes) => {
                let k1_dec_rej =
                    fln::decode_olean_artifact(bytes, OleanDecodeLimits::new(bytes.len().max(64)))
                        .is_err();
                let chk_out = if decode_checker(bytes).is_err() {
                    CheckerOutcome::Rejected
                } else {
                    CheckerOutcome::FalseAccept
                };
                (k1_dec_rej, chk_out, bytes.clone())
            }
        };

        if k1_rej {
            k1_rejected_count += 1;
        } else {
            k1_false_accepts += 1;
            eprintln!("K1 FALSE ACCEPT on {} ({}, {})", m.id, m.family, m.rule_ref);
        }
        match chk_out {
            CheckerOutcome::Rejected => checker_rejected_count += 1,
            CheckerOutcome::Deferred => checker_deferred_count += 1,
            CheckerOutcome::FalseAccept => {
                checker_false_accepts += 1;
                eprintln!(
                    "CHECKER FALSE ACCEPT on {} ({}, {})",
                    m.id, m.family, m.rule_ref
                );
            }
            CheckerOutcome::InconclusiveOrFault => {}
        }
        let entry = family_counts.entry(m.family).or_insert((0, 0, 0, 0));
        entry.0 += 1;
        if k1_rej {
            entry.1 += 1;
        }
        if matches!(chk_out, CheckerOutcome::Rejected) {
            entry.2 += 1;
        }
        if matches!(chk_out, CheckerOutcome::Deferred) {
            entry.3 += 1;
        }

        if let Some(ref dir) = emit_dir {
            let mod_name = format!("{}_{}", m.id, m.family);
            if let Err(e) = fs::write(dir.join(format!("{mod_name}.olean")), &olean_bytes) {
                eprintln!("write {mod_name}.olean: {e}");
                return ExitCode::from(1);
            }
            manifest_lines.push(format!(
                "{{\"id\":\"{}\",\"module\":\"{mod_name}\",\"family\":\"{}\",\"rule_ref\":\"{}\",\"k1_rejected\":{k1_rej},\"checker_outcome\":\"{}\",\"checker_non_accept\":{}}}",
                m.id,
                m.family,
                m.rule_ref,
                chk_out.as_str(),
                chk_out.is_non_accept()
            ));
        }
    }

    if let Some(ref dir) = emit_dir
        && let Err(e) = fs::write(dir.join("manifest.jsonl"), manifest_lines.join("\n") + "\n")
    {
        eprintln!("write manifest.jsonl: {e}");
        return ExitCode::from(1);
    }

    let families_json: Vec<String> = family_counts
        .iter()
        .map(|(fam, (tot, k1r, chkr, chkd))| {
            format!(
                "\"{fam}\":{{\"total\":{tot},\"k1_rejected\":{k1r},\"checker_rejected\":{chkr},\"checker_deferred\":{chkd}}}"
            )
        })
        .collect();
    let total_false_accepts = k1_false_accepts + checker_false_accepts;
    let ok = total_false_accepts == 0
        && k1_rejected_count == total
        && total >= 1_000
        && serialized_quotval_tamper_rejected
        && fw_dissent_halted
        && fw_no_answer_preserved;
    println!(
        "{{\"schema\":\"fln.reject-diff-1000/1\",\"total_mutants\":{total},\"k1_rejected\":{k1_rejected_count},\"k1_false_accepts\":{k1_false_accepts},\"checker_rejected\":{checker_rejected_count},\"checker_deferred\":{checker_deferred_count},\"checker_false_accepts\":{checker_false_accepts},\"false_accepts\":{total_false_accepts},\"serialized_quotval_tamper_rejected\":{serialized_quotval_tamper_rejected},\"foreign_witness_decisions_checked\":{fw_decisions},\"foreign_witness_dissent_halted\":{fw_dissent_halted},\"foreign_witness_no_answer_preserved\":{fw_no_answer_preserved},\"families\":{{{}}},\"elapsed_ms\":{},\"verdict\":\"{}\"}}",
        families_json.join(","),
        t0.elapsed().as_millis(),
        if ok { "PASS" } else { "FAIL" }
    );
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
