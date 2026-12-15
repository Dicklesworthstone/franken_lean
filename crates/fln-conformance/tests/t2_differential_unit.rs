//! Pin-free companion unit & negative-control tests for the file-scale T2/T3
//! declaration-identity comparator (bead `fln-file-scale-t2-differential-5f1b`).
//!
//! Runs on every `cargo test -p fln-conformance` without requiring the pinned
//! Reference toolchain, exercising:
//! * planted implicit-binder, type, and universe mutations -> T2 mismatch;
//! * proof-body-only mutation -> T2 preserved, T3 flipped;
//! * alpha-renaming & `MData` normalization preserves ONLY declared equivalences;
//! * auxiliary declaration addition/removal -> name-set T2 mismatch;
//! * attribute mismatch detection (`protected`, `reducibility`, `instance`);
//! * missing & corrupted `.olean` artifact typed refusal + pristine recovery;
//! * crash/resume JSONL checkpoint recovery from truncated/corrupted tail and
//!   digest-invalidation on changed source;
//! * ratchet ledger enforcement of nonzero floors, zero false accepts, zero T2
//!   regressions, and mandatory residual ownership.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;

use fln::OleanDecodeLimits;
use fln_conformance::t2_differential::{
    AuxClass, CheckpointJournal, CheckpointProblemKind, DeclarationRole, LEDGER_SCHEMA,
    LEGACY_LEDGER_SCHEMA_V1, LedgerParseError, MigrationError, ModuleSnapshot, ObservedFileRow,
    RatchetProblemKind, SideVerdict, SnapshotError, T2ExecutableIdentity, T2LedgerRow,
    T2NormalizerId, T2RatchetLedger, T2RunIdentity, TierStatus, classify_declaration_name,
    compare_modules, compute_population_digest, execute_epoch_migration, fixture_digest_hex,
    normalize_expr, plan_epoch_migration, scratch_root,
};
use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap};
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints, TheoremVal,
};

fn n(path: &str) -> Name {
    Name::from_components(path.split('.'))
}

fn identity_type(u_name: &str, alpha_name: &str, x_name: &str, alpha_bi: BinderInfo) -> Expr {
    let sort_u = Expr::sort(Level::param(n(u_name)));
    let b0 = Expr::bvar(0).unwrap();
    let b1 = Expr::bvar(1).unwrap();
    let inner = Expr::forall_e(n(x_name), b0, b1, BinderInfo::Default);
    Expr::forall_e(n(alpha_name), sort_u, inner, alpha_bi)
}

fn identity_value(u_name: &str, alpha_name: &str, x_name: &str, alpha_bi: BinderInfo) -> Expr {
    let sort_u = Expr::sort(Level::param(n(u_name)));
    let b0 = Expr::bvar(0).unwrap();
    let inner = Expr::lam(n(x_name), b0.clone(), b0, BinderInfo::Default);
    Expr::lam(n(alpha_name), sort_u, inner, alpha_bi)
}

fn mk_defn(
    name: &str,
    u_name: &str,
    alpha_name: &str,
    x_name: &str,
    alpha_bi: BinderInfo,
) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![n(u_name)],
            type_: identity_type(u_name, alpha_name, x_name, alpha_bi),
        },
        value: identity_value(u_name, alpha_name, x_name, alpha_bi),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n(name)],
    })
}

fn mk_snapshot(constants: Vec<ConstantInfo>) -> ModuleSnapshot {
    ModuleSnapshot {
        module: n("Main"),
        constants: constants
            .into_iter()
            .map(|c| (c.name().clone(), c))
            .collect(),
        attributes: BTreeMap::new(),
    }
}

#[test]
fn planted_implicit_binder_and_type_mutations_fail_t2() {
    let pin = mk_snapshot(vec![mk_defn("id", "u", "α", "x", BinderInfo::Implicit)]);
    let exact = mk_snapshot(vec![mk_defn("id", "u", "α", "x", BinderInfo::Implicit)]);
    let cmp_ok = compare_modules(&exact, &pin, T2NormalizerId::V1).unwrap();
    assert!(cmp_ok.full_t2_identical);
    assert!(cmp_ok.t3_identical);

    // Planted implicit -> explicit binder mutation must fail T2 and report exact binder_info path.
    let explicit_binder = mk_snapshot(vec![mk_defn("id", "u", "α", "x", BinderInfo::Default)]);
    let cmp_binder = compare_modules(&explicit_binder, &pin, T2NormalizerId::V1).unwrap();
    assert!(!cmp_binder.primary_t2_identical);
    assert!(!cmp_binder.full_t2_identical);
    assert_eq!(cmp_binder.diff_class(), "primary_t2_interface");
    assert!(
        cmp_binder.t2_diffs.iter().any(|d| d
            .reasons
            .iter()
            .any(|r| r.contains("binder_info: Default vs Implicit"))),
        "expected binder_info diff, got {:?}",
        cmp_binder.t2_diffs
    );

    // Planted type change (`Sort (u+1)` vs `Sort u`) must fail T2.
    let mut bad_level = mk_defn("id", "u", "α", "x", BinderInfo::Implicit);
    if let ConstantInfo::Defn(ref mut def) = bad_level {
        let sort_u1 = Expr::sort(Level::param(n("u")).succ().unwrap());
        let b0 = Expr::bvar(0).unwrap();
        let b1 = Expr::bvar(1).unwrap();
        def.base.type_ = Expr::forall_e(
            n("α"),
            sort_u1,
            Expr::forall_e(n("x"), b0, b1, BinderInfo::Default),
            BinderInfo::Implicit,
        );
    }
    let cmp_level =
        compare_modules(&mk_snapshot(vec![bad_level]), &pin, T2NormalizerId::V1).unwrap();
    assert!(!cmp_level.primary_t2_identical);
    assert!(
        cmp_level
            .t2_diffs
            .iter()
            .any(|d| d.reasons.iter().any(|r| r.contains("sort level"))),
        "expected sort level diff, got {:?}",
        cmp_level.t2_diffs
    );
}

#[test]
fn proof_body_change_preserves_t2_and_flips_t3() {
    let prop_type = Expr::const_(n("True"), Vec::new());
    let proof_a = Expr::const_(n("True.intro"), Vec::new());
    let proof_b = Expr::app(
        Expr::lam(
            n("h"),
            prop_type.clone(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        Expr::const_(n("True.intro"), Vec::new()),
    );
    let pin = mk_snapshot(vec![ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("myThm"),
            level_params: Vec::new(),
            type_: prop_type.clone(),
        },
        value: proof_a,
        all: vec![n("myThm")],
    })]);
    let native = mk_snapshot(vec![ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("myThm"),
            level_params: Vec::new(),
            type_: prop_type,
        },
        value: proof_b,
        all: vec![n("myThm")],
    })]);

    let cmp = compare_modules(&native, &pin, T2NormalizerId::V1).unwrap();
    assert!(
        cmp.primary_t2_identical,
        "proof body change must keep primary T2"
    );
    assert!(cmp.full_t2_identical, "proof body change must keep full T2");
    assert!(!cmp.t3_identical, "proof body change must flip T3");
    assert_eq!(cmp.t3_diffs.len(), 1);
    assert!(cmp.t3_diffs[0].detail.starts_with("thm.proof:"));
}

#[test]
fn alpha_and_mdata_normalizer_preserves_only_declared_equivalences() {
    // Alpha renaming of binder names + universe param name + MData wrapper -> identical under V1.
    let pin_defn = mk_defn("id", "u", "α", "x", BinderInfo::Implicit);
    let mut native_defn = mk_defn(
        "id",
        "v_renamed",
        "T_renamed",
        "arg_renamed",
        BinderInfo::Implicit,
    );
    let mut mdata = KVMap::new();
    mdata.insert(n("pp.explicit"), DataValue::OfBool(true));
    if let ConstantInfo::Defn(ref mut def) = native_defn {
        def.base.type_ = Expr::mdata(mdata.clone(), def.base.type_.clone());
        def.value = Expr::mdata(mdata.clone(), def.value.clone());
    }
    let cmp = compare_modules(
        &mk_snapshot(vec![native_defn]),
        &mk_snapshot(vec![pin_defn.clone()]),
        T2NormalizerId::V1,
    )
    .unwrap();
    assert!(
        cmp.full_t2_identical,
        "alpha + MData must normalize equal: {:?}",
        cmp.t2_diffs
    );
    assert!(
        cmp.t3_identical,
        "alpha + MData values must normalize equal: {:?}",
        cmp.t3_diffs
    );

    // Stripping MData must NEVER hide a semantic change (e.g. StrictImplicit vs Implicit inside MData).
    let mut disguised = mk_defn("id", "u", "α", "x", BinderInfo::StrictImplicit);
    if let ConstantInfo::Defn(ref mut def) = disguised {
        def.base.type_ = Expr::mdata(mdata, def.base.type_.clone());
    }
    let cmp_bad = compare_modules(
        &mk_snapshot(vec![disguised]),
        &mk_snapshot(vec![pin_defn]),
        T2NormalizerId::V1,
    )
    .unwrap();
    assert!(!cmp_bad.full_t2_identical);
    assert!(
        cmp_bad.t2_diffs[0]
            .reasons
            .iter()
            .any(|r| r.contains("StrictImplicit vs Implicit"))
    );

    // Algebraic Level normalization: `max u 0` == `u`, while `max u 1` != `u`.
    let u = Level::param(n("u"));
    let max_u_0 = Expr::sort(Level::max(u.clone(), Level::zero()).unwrap());
    let plain_u = Expr::sort(u.clone());
    let max_u_1 = Expr::sort(Level::max(u, Level::one()).unwrap());
    assert_eq!(
        normalize_expr(&max_u_0, &[n("u")], T2NormalizerId::V1).unwrap(),
        normalize_expr(&plain_u, &[n("u")], T2NormalizerId::V1).unwrap(),
    );
    assert_ne!(
        normalize_expr(&max_u_1, &[n("u")], T2NormalizerId::V1).unwrap(),
        normalize_expr(&plain_u, &[n("u")], T2NormalizerId::V1).unwrap(),
    );
}

#[test]
fn auxiliary_name_set_and_attribute_mismatches_fail_t2() {
    let base_fn = mk_defn("foo", "u", "α", "x", BinderInfo::Implicit);
    let aux_eq = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("foo.eq_1"),
            level_params: Vec::new(),
            type_: Expr::const_(n("True"), Vec::new()),
        },
        value: Expr::const_(n("True.intro"), Vec::new()),
        all: vec![n("foo.eq_1")],
    });

    let pin = mk_snapshot(vec![base_fn.clone(), aux_eq.clone()]);
    let missing_aux = mk_snapshot(vec![base_fn.clone()]);
    let cmp_missing = compare_modules(&missing_aux, &pin, T2NormalizerId::V1).unwrap();
    assert!(cmp_missing.primary_t2_identical);
    assert!(!cmp_missing.full_t2_identical);
    assert_eq!(cmp_missing.diff_class(), "auxiliary_name_set");
    assert_eq!(
        cmp_missing.pin_only_auxiliary,
        vec![(n("foo.eq_1"), AuxClass::Equation)]
    );

    let extra_aux = mk_snapshot(vec![
        base_fn.clone(),
        aux_eq,
        mk_defn("foo._sunfold", "u", "α", "x", BinderInfo::Implicit),
    ]);
    let cmp_extra = compare_modules(&extra_aux, &pin, T2NormalizerId::V1).unwrap();
    assert!(!cmp_extra.full_t2_identical);
    assert_eq!(
        cmp_extra.native_only_auxiliary,
        vec![(n("foo._sunfold"), AuxClass::Sunfold)]
    );

    // Attribute mismatch (`protected` missing in native) must fail T2.
    let mut pin_attr = mk_snapshot(vec![base_fn.clone()]);
    pin_attr
        .attributes
        .entry(n("foo"))
        .or_default()
        .insert("protected".to_owned());
    let native_no_attr = mk_snapshot(vec![base_fn]);
    let cmp_attr = compare_modules(&native_no_attr, &pin_attr, T2NormalizerId::V1).unwrap();
    assert!(!cmp_attr.primary_t2_identical);
    assert!(!cmp_attr.full_t2_identical);
    assert!(
        cmp_attr.t2_diffs[0]
            .reasons
            .iter()
            .any(|r| r.contains("missing_in_native=[\"protected\"]"))
    );
}

#[test]
fn private_attribute_change_is_visible_only_with_the_implementation() {
    let module = n("PrivateAttr");
    let limits = OleanDecodeLimits::new(16 * 1024 * 1024);
    let snapshots = |hint: &str| {
        let source = format!(
            "module\nprelude\npublic axiom lcAny : Type\npublic axiom lcErased : Type\n\
             @[{hint}] private def helper.{{u}} {{A : Sort u}} (x : A) := x\n"
        );
        let built = fln::Engine::builder()
            .build_empty()
            .compile_source_modules(
                &[fln::SourceModuleInput {
                    name: &module,
                    source: source.as_bytes(),
                }],
                &module,
                &KVMap::new(),
                fln::source_check::modules::SourceModuleCheckLimits::new(
                    fln::SourceCheckLimits::new(fln::EngineAdmissionLimits::new(
                        fln::Budget::for_stack_bytes(2 * 1024 * 1024),
                    )),
                ),
                fln::OleanWriteBudget::default(),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        let artifact = &built.artifacts[0];
        let parts = artifact.companions.as_ref().unwrap();
        assert!(matches!(
            ModuleSnapshot::from_olean_bytes(
                module.clone(),
                &artifact.bytes,
                None,
                Some(&parts.private),
                limits,
            ),
            Err(SnapshotError::Decode { .. })
        ));
        let read = |private| {
            ModuleSnapshot::from_olean_bytes(
                module.clone(),
                &artifact.bytes,
                Some(&parts.server),
                private,
                limits,
            )
            .unwrap()
        };
        (read(None), read(Some(&parts.private)))
    };
    let (public, complete) = snapshots("inline");
    let (other_public, other_complete) = snapshots("noinline");
    let interface = compare_modules(&public, &other_public, T2NormalizerId::V1).unwrap();
    assert!(interface.full_t2_identical && interface.t3_identical);
    assert_eq!(complete.constants.len(), public.constants.len() + 1);
    let diff = compare_modules(&complete, &other_complete, T2NormalizerId::V1).unwrap();
    assert!(diff.primary_t2_identical && diff.t3_diffs.is_empty());
    assert!(!diff.full_t2_identical && !diff.t3_identical);
    assert_eq!(diff.t2_diffs.len(), 1);
    let owner = &diff.t2_diffs[0].name;
    assert!(owner.to_display_string().ends_with(".helper"));
    assert!(!public.attributes.contains_key(owner));
    assert!(complete.attributes[owner].contains("inline:inline"));
    assert!(other_complete.attributes[owner].contains("inline:no_inline"));
}

#[test]
fn missing_and_corrupted_olean_artifacts_refuse_typed_and_pristine_recovers() {
    let dir = scratch_root("artifact-recovery").unwrap();
    let limits = OleanDecodeLimits::new(16 * 1024 * 1024);

    // 1. Missing artifact -> typed MissingArtifact refusal.
    let absent = dir.join("absent.olean");
    assert!(matches!(
        ModuleSnapshot::from_olean_file(n("Absent"), &absent, limits),
        Err(SnapshotError::MissingArtifact { .. })
    ));

    // 2. Corrupted/truncated bytes -> typed Decode refusal (never panics).
    let corrupt = dir.join("corrupt.olean");
    fs::write(&corrupt, b"not-an-olean-header").unwrap();
    assert!(matches!(
        ModuleSnapshot::from_olean_file(n("Corrupt"), &corrupt, limits),
        Err(SnapshotError::Decode { .. })
    ));

    // 3. Pristine native-emitted `.olean` recovers cleanly into the exact constants.
    //    `prelude` omits `lcAny`, so a polymorphic `def` must be `noncomputable` (Lean v4.36+).
    let initial = fln::Engine::builder().build_empty();
    let source = b"prelude\nnoncomputable def pristine.{u} {A : Sort u} (x : A) : A := x\n";
    let built = initial
        .compile_source_modules(
            &[fln::SourceModuleInput {
                name: &n("Pristine"),
                source,
            }],
            &n("Pristine"),
            &fln::KVMap::new(),
            fln::source_check::modules::SourceModuleCheckLimits::new(fln::SourceCheckLimits::new(
                fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024)),
            )),
            fln::OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let pristine_path = dir.join("Pristine.olean");
    fs::write(&pristine_path, &built.artifacts[0].bytes).unwrap();
    let recovered = ModuleSnapshot::from_olean_file(n("Pristine"), &pristine_path, limits).unwrap();
    assert!(recovered.constants.contains_key(&n("pristine")));
}

#[test]
fn crash_resume_checkpoint_recovers_truncated_tail_and_invalidates_changed_source() {
    let dir = scratch_root("checkpoint-resume").unwrap();
    let ckpt_path = dir.join("run.jsonl");

    let row_a = ObservedFileRow {
        family: "source_ladder".to_owned(),
        file: "examples/a.lean".to_owned(),
        source_digest: fixture_digest_hex(b"def a := 1"),
        pin_tag: "v4.32.0".to_owned(),
        pin_commit: "8c9756b2".to_owned(),
        binary_digest: fixture_digest_hex(b"bin-v1"),
        normalizer: T2NormalizerId::V1.as_str().to_owned(),
        pin_verdict: SideVerdict::Accept,
        native_verdict: SideVerdict::Accept,
        primary_t2: TierStatus::Identical,
        full_t2: TierStatus::Identical,
        t3: TierStatus::Identical,
        diff_class: "identical".to_owned(),
        first_difference: String::new(),
        native_decls: 1,
        pin_decls: 1,
    };

    let mut journal = CheckpointJournal::load(&ckpt_path).unwrap();
    journal.record(row_a.clone()).unwrap();

    // Simulate a crash leaving a half-written JSONL line at the tail.
    let mut raw = fs::read_to_string(&ckpt_path).unwrap();
    raw.push_str("{\"schema\":\"fln.t2-differential-checkpoint/1\",\"file\":\"examples/b.lean\"");
    fs::write(&ckpt_path, raw).unwrap();

    let resumed = CheckpointJournal::load(&ckpt_path).unwrap();
    assert_eq!(resumed.corrupted_lines(), 1);
    // Exact identity hit reuses row_a.
    let hit = resumed
        .reusable(
            "examples/a.lean",
            &row_a.source_digest,
            "v4.32.0",
            "8c9756b2",
            &row_a.binary_digest,
            T2NormalizerId::V1.as_str(),
        )
        .expect("matching checkpoint must be reused");
    assert_eq!(hit, &row_a);
    // Changed source digest invalidates cached entry.
    assert!(
        resumed
            .reusable(
                "examples/a.lean",
                &fixture_digest_hex(b"def a := 2"),
                "v4.32.0",
                "8c9756b2",
                &row_a.binary_digest,
                T2NormalizerId::V1.as_str(),
            )
            .is_none()
    );
    // Truncated entry b.lean is not reused.
    assert!(
        resumed
            .reusable(
                "examples/b.lean",
                &fixture_digest_hex(b"def b := 1"),
                "v4.32.0",
                "8c9756b2",
                &row_a.binary_digest,
                T2NormalizerId::V1.as_str(),
            )
            .is_none()
    );
}

#[test]
fn ratchet_ledger_enforces_floors_forbids_false_accepts_and_catches_t2_regression() {
    let pop_digest = compute_population_digest([
        ("examples/id.lean", "source_ladder", "aaa"),
        ("probe/bad.lean", "ordinary_probe", "ccc"),
    ]);
    let ledger_text = format!(
        "\
# schema={LEDGER_SCHEMA}
# pin_tag=v4.32.0
# pin_commit=8c9756b2
# normalizer=fln.t2-decl-normalizer/1
# population_digest={pop_digest}
# floor source_ladder 1
# floor ordinary_probe 1
source_ladder\texamples/id.lean\taaa\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
ordinary_probe\tprobe/bad.lean\tccc\treject\treject\tn/a\tn/a\tn/a\tboth_reject\tnegative_control
"
    );
    let ledger = T2RatchetLedger::parse(&ledger_text).unwrap();
    let run_id = T2RunIdentity::new(
        "v4.32.0",
        "8c9756b2",
        T2NormalizerId::V1,
        pop_digest.clone(),
    );

    let ok_rows = vec![
        ObservedFileRow {
            family: "source_ladder".to_owned(),
            file: "examples/id.lean".to_owned(),
            source_digest: "aaa".to_owned(),
            pin_tag: "v4.32.0".to_owned(),
            pin_commit: "8c9756b2".to_owned(),
            binary_digest: "bbb".to_owned(),
            normalizer: T2NormalizerId::V1.as_str().to_owned(),
            pin_verdict: SideVerdict::Accept,
            native_verdict: SideVerdict::Accept,
            primary_t2: TierStatus::Identical,
            full_t2: TierStatus::Identical,
            t3: TierStatus::Identical,
            diff_class: "identical".to_owned(),
            first_difference: String::new(),
            native_decls: 1,
            pin_decls: 1,
        },
        ObservedFileRow {
            family: "ordinary_probe".to_owned(),
            file: "probe/bad.lean".to_owned(),
            source_digest: "ccc".to_owned(),
            pin_tag: "v4.32.0".to_owned(),
            pin_commit: "8c9756b2".to_owned(),
            binary_digest: "bbb".to_owned(),
            normalizer: T2NormalizerId::V1.as_str().to_owned(),
            pin_verdict: SideVerdict::Reject,
            native_verdict: SideVerdict::Reject,
            primary_t2: TierStatus::NotApplicable,
            full_t2: TierStatus::NotApplicable,
            t3: TierStatus::NotApplicable,
            diff_class: "both_reject".to_owned(),
            first_difference: String::new(),
            native_decls: 0,
            pin_decls: 0,
        },
    ];
    assert!(ledger.verify(&run_id, &ok_rows).is_clean());

    // 1. T2 regression fails the ratchet.
    let mut regressed = ok_rows.clone();
    regressed[0].full_t2 = TierStatus::Diff;
    regressed[0].first_difference = "pin_only_aux(equation): id.eq_1".to_owned();
    let v_reg = ledger.verify(&run_id, &regressed);
    assert!(!v_reg.is_clean());
    assert!(v_reg.has_kind(RatchetProblemKind::FullT2Regression));
    assert!(
        v_reg
            .problems
            .iter()
            .any(|p| p.contains("REGRESSION (full T2)"))
    );

    // 2. False accept fails loudly.
    let mut false_accept = ok_rows.clone();
    false_accept[1].native_verdict = SideVerdict::Accept;
    let v_fa = ledger.verify(&run_id, &false_accept);
    assert!(!v_fa.is_clean());
    assert!(v_fa.has_kind(RatchetProblemKind::FalseAccept));
    assert!(v_fa.problems.iter().any(|p| p.contains("FALSE ACCEPT")));

    // 3. Dropped family below floor fails loudly.
    let dropped = vec![ok_rows[0].clone()];
    let v_drop = ledger.verify(&run_id, &dropped);
    assert!(!v_drop.is_clean());
    assert!(v_drop.has_kind(RatchetProblemKind::MissingObservedFile));
    assert!(v_drop.has_kind(RatchetProblemKind::FamilyFloorViolation));
    assert!(
        v_drop
            .problems
            .iter()
            .any(|p| p.contains("below declared nonzero floor"))
    );

    // 4. Zero floor in ledger header is refused at parse time.
    let zero_floor = ledger_text.replace("# floor source_ladder 1", "# floor source_ladder 0");
    assert!(matches!(
        T2RatchetLedger::parse(&zero_floor),
        Err(LedgerParseError::ZeroFloor { .. })
    ));
}

#[test]
fn ratchet_ledger_parser_refuses_missing_duplicate_headers_and_unsupported_schema() {
    let pop_digest = compute_population_digest([("examples/id.lean", "source_ladder", "aaa")]);
    let valid = format!(
        "\
# schema={LEDGER_SCHEMA}
# pin_tag=v4.36.0
# pin_commit=611c117b
# normalizer=fln.t2-decl-normalizer/1
# population_digest={pop_digest}
# floor source_ladder 1
source_ladder\texamples/id.lean\taaa\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
"
    );
    assert!(T2RatchetLedger::parse(&valid).is_ok());

    // Duplicate headers are refused distinctly.
    let dup_tag = format!("# pin_tag=v4.32.0\n{valid}");
    assert!(matches!(
        T2RatchetLedger::parse(&dup_tag),
        Err(LedgerParseError::DuplicateHeader {
            header: "pin_tag",
            ..
        })
    ));
    let dup_floor = valid.replace(
        "# floor source_ladder 1\n",
        "# floor source_ladder 1\n# floor source_ladder 2\n",
    );
    assert!(matches!(
        T2RatchetLedger::parse(&dup_floor),
        Err(LedgerParseError::DuplicateFloor { .. })
    ));

    // Missing required headers are refused distinctly.
    for (needle, expected_header) in [
        (format!("# schema={LEDGER_SCHEMA}\n"), "schema"),
        ("# pin_tag=v4.36.0\n".to_owned(), "pin_tag"),
        ("# pin_commit=611c117b\n".to_owned(), "pin_commit"),
        (
            "# normalizer=fln.t2-decl-normalizer/1\n".to_owned(),
            "normalizer",
        ),
        (
            format!("# population_digest={pop_digest}\n"),
            "population_digest",
        ),
    ] {
        let missing = valid.replace(&needle, "");
        assert!(
            matches!(
                T2RatchetLedger::parse(&missing),
                Err(LedgerParseError::MissingHeader { header }) if header == expected_header
            ),
            "missing {expected_header} must fail with MissingHeader"
        );
    }

    // Unsupported schema (including legacy v1 in ordinary verify) is refused distinctly.
    let future_schema = valid.replace(LEDGER_SCHEMA, "fln.t2-differential-ledger/99");
    assert!(matches!(
        T2RatchetLedger::parse(&future_schema),
        Err(LedgerParseError::UnsupportedSchema { .. })
    ));
    let legacy_v1 = format!(
        "\
# schema={LEGACY_LEDGER_SCHEMA_V1}
# pin_tag=v4.32.0
# normalizer=fln.t2-decl-normalizer/1
# floor source_ladder 1
source_ladder\texamples/id.lean\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
"
    );
    assert!(matches!(
        T2RatchetLedger::parse(&legacy_v1),
        Err(LedgerParseError::UnsupportedSchema { ref found, .. })
            if found == LEGACY_LEDGER_SCHEMA_V1
    ));
    // Legacy v1 is accepted ONLY by the explicit migration parser.
    let parsed_legacy = T2RatchetLedger::parse_for_migration(&legacy_v1).unwrap();
    assert_eq!(parsed_legacy.pin_tag, "v4.32.0");

    // Inconsistent declared population_digest vs rows is refused at parse time.
    let bad_pop = valid.replace(&pop_digest, "0000000000000000");
    assert!(matches!(
        T2RatchetLedger::parse(&bad_pop),
        Err(LedgerParseError::PopulationDigestMismatch { .. })
    ));

    // Empty family or empty file column is refused at parse time.
    let empty_family = valid.replace("source_ladder\texamples/id.lean", "\texamples/id.lean");
    assert!(matches!(
        T2RatchetLedger::parse(&empty_family),
        Err(LedgerParseError::MalformedRow { .. })
    ));
    let empty_file = valid.replace("source_ladder\texamples/id.lean", "source_ladder\t");
    assert!(matches!(
        T2RatchetLedger::parse(&empty_file),
        Err(LedgerParseError::MalformedRow { .. })
    ));
}

#[test]
fn ratchet_identity_binding_catches_tag_commit_normalizer_source_and_mixed_epoch_rows() {
    let pop_digest = compute_population_digest([
        ("examples/id.lean", "source_ladder", "digest_a"),
        ("probe/bad.lean", "ordinary_probe", "digest_b"),
    ]);
    let mk_ledger = |tag: &str, commit: &str, norm: &str| {
        let text = format!(
            "\
# schema={LEDGER_SCHEMA}
# pin_tag={tag}
# pin_commit={commit}
# normalizer={norm}
# population_digest={pop_digest}
# floor source_ladder 1
# floor ordinary_probe 1
source_ladder\texamples/id.lean\tdigest_a\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
ordinary_probe\tprobe/bad.lean\tdigest_b\treject\treject\tn/a\tn/a\tn/a\tboth_reject\tnegative_control
"
        );
        T2RatchetLedger::parse(&text).unwrap()
    };
    let run = T2RunIdentity::new(
        "v4.36.0",
        "611c117b",
        T2NormalizerId::V1,
        pop_digest.clone(),
    );
    let mk_rows = |tag: &str, commit: &str, norm: &str, digest_a: &str| {
        vec![
            ObservedFileRow {
                family: "source_ladder".to_owned(),
                file: "examples/id.lean".to_owned(),
                source_digest: digest_a.to_owned(),
                pin_tag: tag.to_owned(),
                pin_commit: commit.to_owned(),
                binary_digest: "bin1".to_owned(),
                normalizer: norm.to_owned(),
                pin_verdict: SideVerdict::Accept,
                native_verdict: SideVerdict::Accept,
                primary_t2: TierStatus::Identical,
                full_t2: TierStatus::Identical,
                t3: TierStatus::Identical,
                diff_class: "identical".to_owned(),
                first_difference: String::new(),
                native_decls: 1,
                pin_decls: 1,
            },
            ObservedFileRow {
                family: "ordinary_probe".to_owned(),
                file: "probe/bad.lean".to_owned(),
                source_digest: "digest_b".to_owned(),
                pin_tag: tag.to_owned(),
                pin_commit: commit.to_owned(),
                binary_digest: "bin1".to_owned(),
                normalizer: norm.to_owned(),
                pin_verdict: SideVerdict::Reject,
                native_verdict: SideVerdict::Reject,
                primary_t2: TierStatus::NotApplicable,
                full_t2: TierStatus::NotApplicable,
                t3: TierStatus::NotApplicable,
                diff_class: "both_reject".to_owned(),
                first_difference: String::new(),
                native_decls: 0,
                pin_decls: 0,
            },
        ]
    };

    let matching_ledger = mk_ledger("v4.36.0", "611c117b", T2NormalizerId::V1.as_str());
    let matching_rows = mk_rows(
        "v4.36.0",
        "611c117b",
        T2NormalizerId::V1.as_str(),
        "digest_a",
    );
    assert!(matching_ledger.verify(&run, &matching_rows).is_clean());

    // 1. Vary tag in BOTH directions with identical semantic rows.
    for bad_tag in ["v4.32.0", "v4.99.0"] {
        let wrong_tag = mk_ledger(bad_tag, "611c117b", T2NormalizerId::V1.as_str());
        let v = wrong_tag.verify(&run, &matching_rows);
        assert_eq!(
            v.earliest_kind(),
            Some(RatchetProblemKind::LedgerPinTagMismatch)
        );
        assert!(v.problems[0].contains("v4.36.0") && v.problems[0].contains(bad_tag));
    }

    // 2. Vary commit under the exact same reused tag.
    let wrong_commit = mk_ledger("v4.36.0", "deadbeef", T2NormalizerId::V1.as_str());
    let v_commit = wrong_commit.verify(&run, &matching_rows);
    assert_eq!(
        v_commit.earliest_kind(),
        Some(RatchetProblemKind::LedgerPinCommitMismatch)
    );
    assert!(v_commit.problems[0].contains("611c117b") && v_commit.problems[0].contains("deadbeef"));

    // 3. Vary normalizer header (`fln.t2-decl-normalizer/999`) with identical rows.
    let wrong_norm = mk_ledger("v4.36.0", "611c117b", "fln.t2-decl-normalizer/999");
    let v_norm = wrong_norm.verify(&run, &matching_rows);
    assert_eq!(
        v_norm.earliest_kind(),
        Some(RatchetProblemKind::LedgerNormalizerMismatch)
    );
    assert!(
        v_norm.problems[0].contains("fln.t2-decl-normalizer/1")
            && v_norm.problems[0].contains("fln.t2-decl-normalizer/999")
    );

    // 4. Changed source bytes under identical semantic rows (both preflight & verify).
    let changed_pop_digest = compute_population_digest([
        ("examples/id.lean", "source_ladder", "digest_a_mutated"),
        ("probe/bad.lean", "ordinary_probe", "digest_b"),
    ]);
    let changed_run = T2RunIdentity::new(
        "v4.36.0",
        "611c117b",
        T2NormalizerId::V1,
        changed_pop_digest,
    );
    let mut changed_pop = BTreeMap::new();
    changed_pop.insert(
        "examples/id.lean".to_owned(),
        ("source_ladder".to_owned(), "digest_a_mutated".to_owned()),
    );
    changed_pop.insert(
        "probe/bad.lean".to_owned(),
        ("ordinary_probe".to_owned(), "digest_b".to_owned()),
    );
    let preflight = matching_ledger.verify_preflight(&changed_run, &changed_pop);
    assert!(preflight.has_kind(RatchetProblemKind::LedgerPopulationDigestMismatch));
    assert!(preflight.has_kind(RatchetProblemKind::RowSourceDigestMismatch));

    let changed_rows = mk_rows(
        "v4.36.0",
        "611c117b",
        T2NormalizerId::V1.as_str(),
        "digest_a_mutated",
    );
    let v_src = matching_ledger.verify(&changed_run, &changed_rows);
    assert!(v_src.has_kind(RatchetProblemKind::LedgerPopulationDigestMismatch));
    assert!(v_src.has_kind(RatchetProblemKind::RowSourceDigestMismatch));

    // 5. Mixed-epoch row inside an otherwise matching run, while still preserving
    //    per-file semantic diagnostics (missing second file).
    let mut mixed_single = vec![matching_rows[0].clone()];
    mixed_single[0].pin_tag = "v4.32.0".to_owned();
    let v_mixed = matching_ledger.verify(&run, &mixed_single);
    assert!(v_mixed.has_kind(RatchetProblemKind::RowPinTagMismatch));
    assert!(
        v_mixed.has_kind(RatchetProblemKind::MissingObservedFile),
        "identity failure must not hide per-file missing-row diagnostics"
    );
}

#[test]
fn checkpoint_resume_validation_refuses_mixed_epoch_and_partial_records_distinctly() {
    let dir = scratch_root("resume-identity").unwrap();
    let mut population = BTreeMap::new();
    population.insert(
        "examples/a.lean".to_owned(),
        ("source_ladder".to_owned(), "src_a".to_owned()),
    );
    let pop_digest = compute_population_digest([("examples/a.lean", "source_ladder", "src_a")]);
    let run = T2RunIdentity::new("v4.36.0", "611c117b", T2NormalizerId::V1, pop_digest);

    let mk_row = |tag: &str, commit: &str, norm: &str, src: &str| ObservedFileRow {
        family: "source_ladder".to_owned(),
        file: "examples/a.lean".to_owned(),
        source_digest: src.to_owned(),
        pin_tag: tag.to_owned(),
        pin_commit: commit.to_owned(),
        binary_digest: "bin".to_owned(),
        normalizer: norm.to_owned(),
        pin_verdict: SideVerdict::Accept,
        native_verdict: SideVerdict::Accept,
        primary_t2: TierStatus::Identical,
        full_t2: TierStatus::Identical,
        t3: TierStatus::Identical,
        diff_class: "identical".to_owned(),
        first_difference: String::new(),
        native_decls: 1,
        pin_decls: 1,
    };

    // Mixed tag, mixed commit, mixed normalizer, changed source -> each produces its own typed kind.
    for (case, row, expected_kind) in [
        (
            "tag",
            mk_row("v4.32.0", "611c117b", T2NormalizerId::V1.as_str(), "src_a"),
            CheckpointProblemKind::MixedEpochPinTag,
        ),
        (
            "commit",
            mk_row("v4.36.0", "8c9756b2", T2NormalizerId::V1.as_str(), "src_a"),
            CheckpointProblemKind::MixedEpochPinCommit,
        ),
        (
            "norm",
            mk_row("v4.36.0", "611c117b", "fln.t2-decl-normalizer/999", "src_a"),
            CheckpointProblemKind::MixedEpochNormalizer,
        ),
        (
            "src",
            mk_row(
                "v4.36.0",
                "611c117b",
                T2NormalizerId::V1.as_str(),
                "src_changed",
            ),
            CheckpointProblemKind::ChangedSourceDigest,
        ),
    ] {
        let path = dir.join(format!("{case}.jsonl"));
        let mut journal = CheckpointJournal::load(&path).unwrap();
        journal.record(row).unwrap();
        let loaded = CheckpointJournal::load(&path).unwrap();
        let problems = loaded.validate_for_resume(&run, &population, false);
        assert_eq!(problems.len(), 1, "{case}: {problems:?}");
        assert_eq!(problems[0].kind, expected_kind, "{case}");
    }

    // Partial/truncated JSONL record is flagged distinctly unless partial recovery is opted in.
    let partial_path = dir.join("partial.jsonl");
    let mut journal = CheckpointJournal::load(&partial_path).unwrap();
    journal
        .record(mk_row(
            "v4.36.0",
            "611c117b",
            T2NormalizerId::V1.as_str(),
            "src_a",
        ))
        .unwrap();
    let mut raw = fs::read_to_string(&partial_path).unwrap();
    raw.push_str("{\"schema\":\"fln.t2-differential-checkpoint/1\",\"file\":\"truncated");
    fs::write(&partial_path, raw).unwrap();
    let loaded = CheckpointJournal::load(&partial_path).unwrap();
    let strict = loaded.validate_for_resume(&run, &population, false);
    assert_eq!(strict.len(), 1);
    assert_eq!(
        strict[0].kind,
        CheckpointProblemKind::PartialOrCorruptedRecord
    );
    assert!(
        loaded
            .validate_for_resume(&run, &population, true)
            .is_empty()
    );
}

#[test]
fn deliberate_epoch_migration_gates_explanations_and_preserves_old_bytes_on_failure() {
    let dir = scratch_root("migration-atomic").unwrap();
    let legacy_v1 = format!(
        "\
# schema={LEGACY_LEDGER_SCHEMA_V1}
# pin_tag=v4.32.0
# normalizer=fln.t2-decl-normalizer/1
# floor source_ladder 1
source_ladder\texamples/a.lean\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
source_ladder\texamples/b.lean\taccept\taccept\tidentical\tidentical\tidentical\tidentical\tverified
"
    );
    let old_path = dir.join("ledger.tsv");
    let backup_path = dir.join("ledger.v4.32.0.tsv");
    let report_path = dir.join("migration_report.md");
    fs::write(&old_path, &legacy_v1).unwrap();
    let old_ledger = T2RatchetLedger::parse_for_migration(&legacy_v1).unwrap();

    let pop_digest = compute_population_digest([
        ("examples/a.lean", "source_ladder", "dig_a"),
        ("examples/b.lean", "source_ladder", "dig_b"),
    ]);
    let new_id = T2RunIdentity::new("v4.36.0", "611c117b", T2NormalizerId::V1, pop_digest);
    let observed = vec![
        ObservedFileRow {
            family: "source_ladder".to_owned(),
            file: "examples/a.lean".to_owned(),
            source_digest: "dig_a".to_owned(),
            pin_tag: "v4.36.0".to_owned(),
            pin_commit: "611c117b".to_owned(),
            binary_digest: "bin".to_owned(),
            normalizer: T2NormalizerId::V1.as_str().to_owned(),
            pin_verdict: SideVerdict::Accept,
            native_verdict: SideVerdict::Accept,
            primary_t2: TierStatus::Identical,
            full_t2: TierStatus::Diff, // lost full T2 -> needs explanation
            t3: TierStatus::Diff,
            diff_class: "auxiliary_name_set".to_owned(),
            first_difference: "pin_only_aux: a.ctorIdx._impl".to_owned(),
            native_decls: 2,
            pin_decls: 3,
        },
        ObservedFileRow {
            family: "source_ladder".to_owned(),
            file: "examples/b.lean".to_owned(),
            source_digest: "dig_b".to_owned(),
            pin_tag: "v4.36.0".to_owned(),
            pin_commit: "611c117b".to_owned(),
            binary_digest: "bin".to_owned(),
            normalizer: T2NormalizerId::V1.as_str().to_owned(),
            pin_verdict: SideVerdict::Accept,
            native_verdict: SideVerdict::Accept,
            primary_t2: TierStatus::Identical,
            full_t2: TierStatus::Identical,
            t3: TierStatus::Diff, // T3-only change tracked separately, does NOT block T2
            diff_class: "identical".to_owned(),
            first_difference: String::new(),
            native_decls: 1,
            pin_decls: 1,
        },
    ];

    // 1. Duplicate observed file is refused (cannot double-count family floors).
    let dup_obs = vec![observed[0].clone(), observed[0].clone()];
    let dup_err = plan_epoch_migration(&old_ledger, &new_id, &dup_obs, &BTreeMap::new(), |_| {
        "verified".to_owned()
    })
    .unwrap_err();
    assert!(matches!(
        dup_err,
        MigrationError::DuplicateObservedFile { .. }
    ));

    // 2. Dropping a file is refused before touching disk.
    let dropped_err = plan_epoch_migration(
        &old_ledger,
        &new_id,
        &observed[..1],
        &BTreeMap::new(),
        |_| "verified".to_owned(),
    )
    .unwrap_err();
    assert!(matches!(dropped_err, MigrationError::DroppedFiles { .. }));
    assert_eq!(fs::read(&old_path).unwrap(), legacy_v1.as_bytes());

    // 2. False accept is refused before touching disk.
    let mut with_fa = observed.clone();
    with_fa[0].pin_verdict = SideVerdict::Reject;
    let fa_err = plan_epoch_migration(&old_ledger, &new_id, &with_fa, &BTreeMap::new(), |_| {
        "verified".to_owned()
    })
    .unwrap_err();
    assert!(matches!(fa_err, MigrationError::FalseAccept { .. }));

    // 3. Publishing without a reviewed explanation for lost full T2 fails AND preserves
    //    old baseline bytes verbatim while still emitting the review report.
    let unexplained_plan =
        plan_epoch_migration(&old_ledger, &new_id, &observed, &BTreeMap::new(), |r| {
            if r.full_t2 == TierStatus::Identical {
                "verified".to_owned()
            } else {
                "fln-j0hb:ctor_idx_impl".to_owned()
            }
        })
        .unwrap();
    assert_eq!(unexplained_plan.diff.lost_full_t2.len(), 1);
    assert_eq!(unexplained_plan.diff.t3_changes.len(), 2);
    let err = execute_epoch_migration(
        &unexplained_plan,
        &observed,
        &old_path,
        &old_path,
        &backup_path,
        &report_path,
        "controls=PASS",
        true,
    )
    .unwrap_err();
    assert!(
        matches!(err, MigrationError::UnexplainedChanges { ref files } if files == &vec!["examples/a.lean".to_owned()])
    );
    assert_eq!(
        fs::read(&old_path).unwrap(),
        legacy_v1.as_bytes(),
        "failed migration must preserve older baseline bytes verbatim"
    );
    assert!(report_path.is_file());

    // 4. With explicit reviewed explanation, migration backs up v1 verbatim and publishes valid v2.
    let mut explanations = BTreeMap::new();
    explanations.insert(
        "examples/a.lean".to_owned(),
        "Lean v4.36 emits ctorIdx._impl auxiliary; tracked under franken_lean-z8j.1.12".to_owned(),
    );
    let explained_plan =
        plan_epoch_migration(&old_ledger, &new_id, &observed, &explanations, |r| {
            if r.full_t2 == TierStatus::Identical {
                "verified".to_owned()
            } else {
                "franken_lean-z8j.1.12:inductive_auxiliaries".to_owned()
            }
        })
        .unwrap();
    // Colliding backup/output or report/old paths are refused while preserving baseline bytes.
    assert!(matches!(
        execute_epoch_migration(
            &explained_plan,
            &observed,
            &old_path,
            &old_path,
            &old_path,
            &report_path,
            "controls=PASS",
            true,
        ),
        Err(MigrationError::Io {
            stage: "validate backup path",
            ..
        })
    ));
    assert_eq!(fs::read(&old_path).unwrap(), legacy_v1.as_bytes());
    assert!(matches!(
        execute_epoch_migration(
            &explained_plan,
            &observed,
            &old_path,
            &old_path,
            &backup_path,
            &old_path,
            "controls=PASS",
            false,
        ),
        Err(MigrationError::Io {
            stage: "validate report path",
            ..
        })
    ));
    assert_eq!(fs::read(&old_path).unwrap(), legacy_v1.as_bytes());

    execute_epoch_migration(
        &explained_plan,
        &observed,
        &old_path,
        &old_path,
        &backup_path,
        &report_path,
        "controls=PASS",
        true,
    )
    .unwrap();
    assert_eq!(fs::read(&backup_path).unwrap(), legacy_v1.as_bytes());
    let published = T2RatchetLedger::parse(&fs::read_to_string(&old_path).unwrap()).unwrap();
    assert!(published.verify(&new_id, &observed).is_clean());
    // Ensure a newly added row with an empty source_digest is never accepted by v2 parser.
    let mut bad_v2 = published.clone();
    bad_v2.rows.insert(
        "examples/c.lean".to_owned(),
        T2LedgerRow {
            family: "source_ladder".to_owned(),
            file: "examples/c.lean".to_owned(),
            source_digest: String::new(),
            pin_verdict: SideVerdict::Accept,
            native_verdict: SideVerdict::Accept,
            primary_t2: TierStatus::Identical,
            full_t2: TierStatus::Identical,
            t3: TierStatus::Identical,
            diff_class: "identical".to_owned(),
            owner_or_note: "verified".to_owned(),
        },
    );
    assert!(T2RatchetLedger::parse(&bad_v2.render()).is_err());
}

#[test]
fn executable_identity_path_spelling_and_changed_bytes_control() {
    let dir = scratch_root("path-spelling").unwrap();
    let bin_dir = dir.join("bin");
    let lib_dir = dir.join("lib/lean");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(&lib_dir).unwrap();
    let canonical_bin = bin_dir.join("lean");
    fs::write(&canonical_bin, b"lean-v4.36.0-payload-a").unwrap();

    let non_canonical_bin = lib_dir.join("../../bin/lean");
    let id_canonical = T2ExecutableIdentity::inspect(&canonical_bin).unwrap();
    let id_non_canonical = T2ExecutableIdentity::inspect(&non_canonical_bin).unwrap();
    assert_ne!(id_canonical.supplied_path, id_non_canonical.supplied_path);
    assert_eq!(id_canonical.resolved_path, id_non_canonical.resolved_path);
    assert_eq!(id_canonical.content_digest, id_non_canonical.content_digest);
    assert!(id_canonical.same_executable(&id_non_canonical));

    // Same nominal path/tag with changed bytes MUST produce a different content digest.
    fs::write(&canonical_bin, b"lean-v4.36.0-payload-b").unwrap();
    let id_mutated = T2ExecutableIdentity::inspect(&canonical_bin).unwrap();
    assert_eq!(id_canonical.resolved_path, id_mutated.resolved_path);
    assert_ne!(id_canonical.content_digest, id_mutated.content_digest);
    assert!(!id_canonical.same_executable(&id_mutated));
}

#[test]
fn declaration_role_classifier_separates_pin_auxiliaries_from_primary_names() {
    // Pin-generated inductive and matcher auxiliaries must classify as Auxiliary
    // (while still participating strictly in `full_t2_identical`).
    assert_eq!(
        classify_declaration_name(&n("Tree.brecOn.eq")),
        DeclarationRole::Auxiliary(AuxClass::InductiveConstruction)
    );
    assert_eq!(
        classify_declaration_name(&n("Below.below.rec")),
        DeclarationRole::Auxiliary(AuxClass::InductiveConstruction)
    );
    assert_eq!(
        classify_declaration_name(&n("T.below.fn")),
        DeclarationRole::Auxiliary(AuxClass::InductiveConstruction)
    );
    assert_eq!(
        classify_declaration_name(&n("Certified.proof._autoParam")),
        DeclarationRole::Auxiliary(AuxClass::InductiveConstruction)
    );
    assert_eq!(
        classify_declaration_name(&n("priority._sparseCasesOn_1")),
        DeclarationRole::Auxiliary(AuxClass::Matcher)
    );
    assert_eq!(
        classify_declaration_name(&n("classify.match_1")),
        DeclarationRole::Auxiliary(AuxClass::Matcher)
    );
    assert_eq!(
        classify_declaration_name(&n("huge_clash._proof_1")),
        DeclarationRole::Auxiliary(AuxClass::ProofAux)
    );

    // Primary user declarations and top-level parser descriptors stay Primary.
    assert_eq!(
        classify_declaration_name(&n("Tree")),
        DeclarationRole::Primary
    );
    assert_eq!(
        classify_declaration_name(&n("NatBox.mk")),
        DeclarationRole::Primary
    );
    assert_eq!(
        classify_declaration_name(&n("termDbl_")),
        DeclarationRole::Primary
    );
}
