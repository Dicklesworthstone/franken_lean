//! Zero-mock end-to-end integration tests for the `fln-admission` multi-seat
//! consensus receipt bridge, foreign external-witness sampling seam, seeded
//! spec-divergence mutant detection, and durable append-only transparency log
//! publication (plan §8.3b–§8.3c; beads `franken_lean-gii`, `franken_lean-d2h5`,
//! `franken_lean-nix9`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use fln_admission::receipt_bridge::{
    AdmissionPublicationError, AdmissionPublicationLanes, ENGINE_ID_KERNEL_K2,
    ENGINE_ID_SIMPLE_VERIFIER, ExternalWitnessKind, ExternalWitnessReport,
    ExternalWitnessSamplePolicyV1, ExternalWitnessSampleReason, PublicationLane,
    ReceiptBuildContext, build_admitted_declaration_receipt, build_declaration_consensus_receipt,
    engine_build_root_from_authority, publish_and_log_receipt,
};
use fln_admission::{Admitted, EngineAdmissionLimits};
use fln_checker::admit::{AdmissionBudget, admit};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety,
    DefinitionBody as CheckerDefinitionBody, DefinitionSafety as CheckerDefinitionSafety,
    EnvironmentBudget, EnvironmentOutcome, ReducibilityHint as CheckerReducibilityHint,
};
use fln_checker::policy::{ContentDigest, HighRiskForm, RiskProfile, VerificationPolicy};
use fln_checker::wire::{
    DecodeBudget, DecodeOutcome, WireExpr, WireName, decode_expr, decode_name,
};
use fln_core::expr::{BinderInfo, Expr};
use fln_core::level::Level;
use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    TheoremVal,
};
use fln_env::environment::Environment;
use fln_hash::canon::Canonical;
use fln_hash::certificate::ClaimedRejectionV1;
use fln_hash::domain::{Domain, hash};
use fln_hash::receipt::{
    ConsensusDisagreementV1, ConsensusHaltReasonV1, ConsensusReceiptV1, ConsensusStatusV1,
    ReceiptPublishError, ReceiptPublisherV1, ReceiptReplayExpectationV1, ReceiptSeatKindV1,
    SeatEvidenceV1, SeatNoAnswerReasonV1, SeatOutcomeV1,
};
use fln_hash::transparency::{
    KeyedBlake3WitnessRing, SplitViewDetectorV1, TransparencyAuditBundleV1, TransparencyLogStoreV1,
    TransparencyStorageLimits, WitnessRegistryV1,
};
use fln_kernel::verdict::Budget;
use fln_kernel::{Declaration, check};

static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

struct TempScratch {
    root: PathBuf,
}

impl TempScratch {
    fn new(tag: &str) -> Self {
        let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "fln-consensus-council-test-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root).expect("create test scratch dir");
        Self { root }
    }

    fn path(&self) -> &Path {
        &self.root
    }

    fn lanes(&self) -> AdmissionPublicationLanes {
        let agreed = self.root.join("agreed");
        let quarantine = self.root.join("quarantine");
        fs::create_dir_all(&agreed).expect("create agreed lane");
        fs::create_dir_all(&quarantine).expect("create quarantine lane");
        AdmissionPublicationLanes::new(agreed, quarantine)
    }
}

impl Drop for TempScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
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

fn root_of(tag: &str) -> ContentRoot {
    ContentRoot::new(hash(Domain::DeclContent, tag.as_bytes()).0)
}

fn build_context() -> ReceiptBuildContext {
    ReceiptBuildContext::from_admission_authority(
        EpochId::new(1),
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BuildProfileId::new(7),
    )
}

fn open_log(dir: &Path, log_id: &str) -> TransparencyLogStoreV1 {
    let mut never_cancel = || false;
    match TransparencyLogStoreV1::open_and_recover(
        dir,
        log_id,
        TransparencyStorageLimits::default(),
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok((store, _))) => store,
        other => panic!("open transparency log failed: {other:?}"),
    }
}

/// Pair one real Lean declaration for simultaneous independent evaluation by
/// Crucible K1 (`fln_kernel::check`) and `fln-checker` (`fln_checker::admit::admit`).
struct DualDecl {
    id: &'static str,
    k1_env: Environment,
    k1_decl: Declaration,
    checker_env: ConstantEnvironment,
    checker_entry: ConstantEntry,
    expected_status: ConsensusStatusV1,
}

fn build_dual_corpus() -> Vec<DualDecl> {
    let prop = Expr::sort(Level::zero());
    let type0 = Expr::sort(Level::one());
    let u_name = n("u");
    let u_level = Level::param(u_name.clone());
    let sort_u = Expr::sort(u_level.clone());

    // Helper: base environment containing `axiom Base : Type`.
    let base_info = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("Base"),
            level_params: Vec::new(),
            type_: type0.clone(),
        },
        is_unsafe: false,
    });
    let base_k1_env = Environment::new().add_decl(base_info).expect("add Base");
    let base_checker_entry = ConstantEntry::new(
        wire_name(&n("Base")),
        ConstantDeclaration::header(
            Vec::new(),
            wire_expr(&type0),
            ConstantKind::Axiom,
            ConstantSafety::Safe,
        ),
    );
    let base_checker_env = match ConstantEnvironment::build(
        vec![base_checker_entry],
        EnvironmentBudget::unlimited(),
    ) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("checker env build failed: {other:?}"),
    };
    let empty_checker_env =
        match ConstantEnvironment::build(Vec::new(), EnvironmentBudget::unlimited()) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("empty checker env build failed: {other:?}"),
        };

    // 1. Accept: simple Axiom `MyType : Type`.
    let ax_decl = Declaration::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("MyType"),
            level_params: Vec::new(),
            type_: type0.clone(),
        },
        is_unsafe: false,
    });
    let ax_entry = ConstantEntry::new(
        wire_name(&n("MyType")),
        ConstantDeclaration::header(
            Vec::new(),
            wire_expr(&type0),
            ConstantKind::Axiom,
            ConstantSafety::Safe,
        ),
    );

    // 2. Accept: universe-polymorphic identity `def polyId.{u} : (A : Sort u) -> A -> A := fun A x => x`.
    let poly_id_ty = Expr::forall_e(
        n("A"),
        sort_u.clone(),
        Expr::forall_e(
            n("x"),
            Expr::bvar(0).expect("bvar 0"),
            Expr::bvar(1).expect("bvar 1"),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let poly_id_val = Expr::lam(
        n("A"),
        sort_u.clone(),
        Expr::lam(
            n("x"),
            Expr::bvar(0).expect("bvar 0"),
            Expr::bvar(0).expect("bvar 0"),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let poly_id_decl = Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: n("polyId"),
            level_params: vec![u_name.clone()],
            type_: poly_id_ty.clone(),
        },
        value: poly_id_val.clone(),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n("polyId")],
    });
    let poly_id_entry = ConstantEntry::new(
        wire_name(&n("polyId")),
        ConstantDeclaration::definition(
            vec![wire_name(&u_name)],
            wire_expr(&poly_id_ty),
            ConstantSafety::Safe,
            CheckerDefinitionBody::new(
                wire_expr(&poly_id_val),
                CheckerReducibilityHint::Regular(1),
                CheckerDefinitionSafety::Safe,
                vec![wire_name(&n("polyId"))],
            ),
        ),
    );

    // 3. Accept: valid Prop theorem `theorem impRefl : (P : Prop) -> P -> P := fun P h => h`.
    let imp_ty = Expr::forall_e(
        n("P"),
        prop.clone(),
        Expr::forall_e(
            n("h"),
            Expr::bvar(0).expect("bvar 0"),
            Expr::bvar(1).expect("bvar 1"),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let imp_val = Expr::lam(
        n("P"),
        prop.clone(),
        Expr::lam(
            n("h"),
            Expr::bvar(0).expect("bvar 0"),
            Expr::bvar(0).expect("bvar 0"),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let imp_decl = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: n("impRefl"),
            level_params: Vec::new(),
            type_: imp_ty.clone(),
        },
        value: imp_val.clone(),
        all: vec![n("impRefl")],
    });
    let imp_entry = ConstantEntry::new(
        wire_name(&n("impRefl")),
        ConstantDeclaration::theorem(
            Vec::new(),
            wire_expr(&imp_ty),
            wire_expr(&imp_val),
            vec![wire_name(&n("impRefl"))],
        ),
    );

    // 4. Reject (KR-974): Theorem whose type is `Type`, not `Prop` -> IllTyped.
    let bad_thm_ty = Expr::forall_e(
        n("x"),
        Expr::const_(n("Base"), Vec::new()),
        Expr::const_(n("Base"), Vec::new()),
        BinderInfo::Default,
    );
    let bad_thm_val = Expr::lam(
        n("x"),
        Expr::const_(n("Base"), Vec::new()),
        Expr::bvar(0).expect("bvar 0"),
        BinderInfo::Default,
    );
    let bad_thm_decl = Declaration::Thm(TheoremVal {
        base: ConstantVal {
            name: n("nonPropThm"),
            level_params: Vec::new(),
            type_: bad_thm_ty.clone(),
        },
        value: bad_thm_val.clone(),
        all: vec![n("nonPropThm")],
    });
    let bad_thm_entry = ConstantEntry::new(
        wire_name(&n("nonPropThm")),
        ConstantDeclaration::theorem(
            Vec::new(),
            wire_expr(&bad_thm_ty),
            wire_expr(&bad_thm_val),
            vec![wire_name(&n("nonPropThm"))],
        ),
    );

    // 5. Reject (KR-971): duplicate universe parameter `[u, u]` -> UniverseViolation.
    let dup_u_decl = Declaration::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("dupUniv"),
            level_params: vec![u_name.clone(), u_name.clone()],
            type_: sort_u.clone(),
        },
        is_unsafe: false,
    });
    let dup_u_entry = ConstantEntry::new(
        wire_name(&n("dupUniv")),
        ConstantDeclaration::header(
            vec![wire_name(&u_name), wire_name(&u_name)],
            wire_expr(&sort_u),
            ConstantKind::Axiom,
            ConstantSafety::Safe,
        ),
    );

    // 6. Reject (KR-974): definition body type mismatch (`def badDef : Prop := Type`) -> DefinitionalMismatch.
    let bad_def_decl = Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: n("badDef"),
            level_params: Vec::new(),
            type_: prop.clone(),
        },
        value: type0.clone(),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n("badDef")],
    });
    let bad_def_entry = ConstantEntry::new(
        wire_name(&n("badDef")),
        ConstantDeclaration::definition(
            Vec::new(),
            wire_expr(&prop),
            ConstantSafety::Safe,
            CheckerDefinitionBody::new(
                wire_expr(&type0),
                CheckerReducibilityHint::Regular(1),
                CheckerDefinitionSafety::Safe,
                vec![wire_name(&n("badDef"))],
            ),
        ),
    );

    // 7. Reject (KR-970): duplicate constant name (`Base` already declared) -> DeclarationConflict.
    let dup_name_decl = Declaration::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("Base"),
            level_params: Vec::new(),
            type_: type0.clone(),
        },
        is_unsafe: false,
    });
    let dup_name_entry = ConstantEntry::new(
        wire_name(&n("Base")),
        ConstantDeclaration::header(
            Vec::new(),
            wire_expr(&type0),
            ConstantKind::Axiom,
            ConstantSafety::Safe,
        ),
    );

    vec![
        DualDecl {
            id: "accept-axiom",
            k1_env: Environment::new(),
            k1_decl: ax_decl,
            checker_env: empty_checker_env.clone(),
            checker_entry: ax_entry,
            expected_status: ConsensusStatusV1::AgreedAccepted,
        },
        DualDecl {
            id: "accept-poly-id",
            k1_env: Environment::new(),
            k1_decl: poly_id_decl,
            checker_env: empty_checker_env.clone(),
            checker_entry: poly_id_entry,
            expected_status: ConsensusStatusV1::AgreedAccepted,
        },
        DualDecl {
            id: "accept-prop-thm",
            k1_env: Environment::new(),
            k1_decl: imp_decl,
            checker_env: empty_checker_env.clone(),
            checker_entry: imp_entry,
            expected_status: ConsensusStatusV1::AgreedAccepted,
        },
        DualDecl {
            id: "reject-non-prop-thm",
            k1_env: base_k1_env.clone(),
            k1_decl: bad_thm_decl,
            checker_env: base_checker_env.clone(),
            checker_entry: bad_thm_entry,
            expected_status: ConsensusStatusV1::AgreedRejected {
                reason: ClaimedRejectionV1::IllTyped,
            },
        },
        DualDecl {
            id: "reject-dup-univ",
            k1_env: Environment::new(),
            k1_decl: dup_u_decl,
            checker_env: empty_checker_env.clone(),
            checker_entry: dup_u_entry,
            expected_status: ConsensusStatusV1::AgreedRejected {
                reason: ClaimedRejectionV1::UniverseViolation,
            },
        },
        DualDecl {
            id: "reject-body-mismatch",
            k1_env: Environment::new(),
            k1_decl: bad_def_decl,
            checker_env: empty_checker_env,
            checker_entry: bad_def_entry,
            expected_status: ConsensusStatusV1::AgreedRejected {
                reason: ClaimedRejectionV1::DefinitionalMismatch,
            },
        },
        DualDecl {
            id: "reject-dup-name",
            k1_env: base_k1_env,
            k1_decl: dup_name_decl,
            checker_env: base_checker_env,
            checker_entry: dup_name_entry,
            expected_status: ConsensusStatusV1::AgreedRejected {
                reason: ClaimedRejectionV1::DeclarationConflict,
            },
        },
    ]
}

#[test]
fn real_k1_and_checker_agree_on_accept_and_reject_corpus_with_receipts_and_transparency_log() {
    let scratch = TempScratch::new("dual-corpus");
    let lanes = scratch.lanes();
    let log_dir = scratch.path().join("tlog");
    let mut store = open_log(&log_dir, "fln.gii.council.tlog");
    let ctx = build_context();
    let mut never_cancel = || false;

    let mut accepted_indices = Vec::new();
    for case in build_dual_corpus() {
        let k1_out = check(&case.k1_env, &case.k1_decl, Budget::DEFAULT);
        let checker_out = admit(
            &case.checker_env,
            &case.checker_entry,
            AdmissionBudget::unlimited(),
        );

        let receipt = build_declaration_consensus_receipt(
            VerificationPolicy::Release,
            &ctx,
            root_of("env"),
            root_of(case.id),
            root_of(case.id),
            root_of("policy-release"),
            &k1_out,
            Some(&checker_out),
            Vec::new(),
        )
        .expect("build consensus receipt");

        assert_eq!(
            receipt.consensus_status, case.expected_status,
            "case `{}` disagreed: k1={k1_out:?}, checker={checker_out:?}",
            case.id
        );

        let file_name = format!("{}.rcpt", case.id);
        let published = match publish_and_log_receipt(
            &lanes,
            &file_name,
            &receipt,
            Some(&mut store),
            &mut never_cancel,
        ) {
            Outcome::Complete(Ok(p)) => p,
            other => panic!("publish_and_log_receipt failed on `{}`: {other:?}", case.id),
        };
        assert_eq!(published.lane, PublicationLane::Agreed);

        if case.expected_status == ConsensusStatusV1::AgreedAccepted {
            let entry = published
                .transparency_entry
                .expect("AgreedAccepted release receipt must be appended to transparency log");
            accepted_indices.push((entry.log_index, published.published.semantic_root));
        } else {
            assert!(
                published.transparency_entry.is_none(),
                "AgreedRejected receipt must NOT enter the accepted transparency log"
            );
        }

        // Verify canonical round-trip replay binding from disk bytes.
        let disk_bytes = fs::read(&published.published.path).expect("read published receipt");
        let decoded = match ConsensusReceiptV1::from_canonical_bytes(&disk_bytes) {
            Outcome::Complete(Ok(r)) => r,
            other => panic!("decode published receipt failed: {other:?}"),
        };
        decoded
            .verify_replay_binding(&ReceiptReplayExpectationV1 {
                epoch: ctx.epoch,
                mode: ctx.mode,
                reproducibility: ctx.reproducibility,
                build_profile: ctx.build_profile,
                environment_root: root_of("env"),
                input_root: root_of(case.id),
                declaration_root: root_of(case.id),
                policy_root: root_of("policy-release"),
                consensus_policy: receipt.consensus_policy,
                expected_dependency_roots: None,
                certificate_digest: None,
                cartridge_manifest_root: None,
                expected_engine_builds: BTreeMap::new(),
                require_agreed: true,
            })
            .expect("replay binding matches exact coordinates");
    }

    assert_eq!(accepted_indices.len(), 3);
    assert_eq!(store.log().tree_size(), 3);

    // Sign a checkpoint with a real witness ring, persist it, export an offline
    // audit bundle for leaf #1, and verify offline with zero network/log access.
    let mut ring = KeyedBlake3WitnessRing::new();
    let mut registry = WitnessRegistryV1::new();
    let w1 = ring.register_secret("witness-alpha", [0x11; 32], 0);
    let w2 = ring.register_secret("witness-beta", [0x22; 32], 0);
    let w1_key = w1.key_id;
    let w2_key = w2.key_id;
    registry.register_key(w1).expect("register witness-alpha");
    registry.register_key(w2).expect("register witness-beta");

    let mut checkpoint = store
        .log()
        .unsigned_checkpoint()
        .expect("build unsigned checkpoint");
    let sig1 = ring
        .sign_checkpoint("witness-alpha", w1_key, &checkpoint)
        .expect("sign alpha");
    let sig2 = ring
        .sign_checkpoint("witness-beta", w2_key, &checkpoint)
        .expect("sign beta");
    checkpoint.signatures = vec![sig1, sig2];
    match store.persist_checkpoint(checkpoint.clone(), &mut never_cancel) {
        Outcome::Complete(Ok(())) => {}
        other => panic!("persist_checkpoint failed: {other:?}"),
    }
    let proof = store
        .log()
        .inclusion_proof(1, checkpoint.tree_size)
        .expect("inclusion proof for leaf 1");
    let bundle = TransparencyAuditBundleV1 {
        checkpoint,
        entry: store.log().entry(1).expect("entry 1").clone(),
        inclusion_proof: proof,
        consistency: None,
    };
    let wire = bundle.to_canonical_bytes().expect("encode audit bundle");
    let decoded_bundle = match TransparencyAuditBundleV1::from_canonical_bytes(&wire) {
        Outcome::Complete(Ok(b)) => b,
        other => panic!("decode audit bundle failed: {other:?}"),
    };
    let mut detector = SplitViewDetectorV1::new();
    decoded_bundle
        .verify_offline(&registry, &ring, 2, Some(&mut detector))
        .expect("offline transparency audit bundle must verify cleanly");
}

#[test]
fn seeded_spec_divergence_mutant_halts_consensus_quarantines_and_never_logs() {
    let scratch = TempScratch::new("spec-divergence-mutant");
    let lanes = scratch.lanes();
    let log_dir = scratch.path().join("tlog");
    let mut store = open_log(&log_dir, "fln.gii.mutant.tlog");
    let ctx = build_context();
    let mut never_cancel = || false;

    let corpus = build_dual_corpus();
    let accept_case = &corpus[1]; // accept-poly-id
    let reject_thm_case = &corpus[3]; // reject-non-prop-thm (K1 rejects IllTyped)
    let reject_univ_case = &corpus[4]; // reject-dup-univ (K1 rejects UniverseViolation)

    // Mutant A: KR-974 unsound-accept mutant (K1 rejects non-Prop theorem,
    // mutated independent checker erroneously accepts it).
    let k1_rejects_thm = check(
        &reject_thm_case.k1_env,
        &reject_thm_case.k1_decl,
        Budget::DEFAULT,
    );
    assert!(matches!(
        k1_rejects_thm,
        Outcome::Complete(fln_kernel::verdict::Verdict::Rejected { .. })
    ));
    let mutant_checker_accept = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::IndependentChecker,
        engine_id: "fln-checker-mutant-kr974".to_owned(),
        engine_version: 1,
        engine_build_root: ctx.checker_build_root,
        fuel: ctx.checker_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    let mutant_a = ConsensusReceiptV1::build(
        fln_hash::receipt::ReceiptProvenanceV1 {
            epoch: ctx.epoch,
            mode: ctx.mode,
            reproducibility: ctx.reproducibility,
            build_profile: ctx.build_profile,
            environment_root: root_of("env"),
            dependency_roots: Vec::new(),
            input_root: root_of("mutant-a"),
            declaration_root: root_of("mutant-a"),
            policy_root: root_of("policy-release"),
            certificate_digest: None,
            cartridge_manifest_root: None,
        },
        fln_hash::certificate::ConsensusPolicyV1::Release,
        vec![
            fln_admission::receipt_bridge::k1_seat_from_verdict(
                &k1_rejects_thm,
                ctx.k1_build_root,
                ctx.k1_fuel,
                None,
            ),
            mutant_checker_accept,
        ],
        None,
    )
    .expect("build mutant A receipt");
    assert!(
        matches!(
            mutant_a.consensus_status,
            ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
                ConsensusDisagreementV1::AcceptVsReject { .. }
            ))
        ),
        "KR-974 unsound-accept mutant must halt consensus: {:?}",
        mutant_a.consensus_status
    );

    // Mutant B: KR-303 false-reject mutant (K1 accepts valid polymorphic def,
    // mutated independent checker rejects it as UniverseViolation).
    let k1_accepts_poly = check(&accept_case.k1_env, &accept_case.k1_decl, Budget::DEFAULT);
    assert!(matches!(
        k1_accepts_poly,
        Outcome::Complete(fln_kernel::verdict::Verdict::Accepted { .. })
    ));
    let mutant_checker_reject = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::IndependentChecker,
        engine_id: "fln-checker-mutant-kr303".to_owned(),
        engine_version: 1,
        engine_build_root: ctx.checker_build_root,
        fuel: ctx.checker_fuel,
        outcome: SeatOutcomeV1::Rejected {
            reason: ClaimedRejectionV1::UniverseViolation,
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    let mutant_b = ConsensusReceiptV1::build(
        mutant_a.provenance.clone(),
        fln_hash::certificate::ConsensusPolicyV1::Release,
        vec![
            fln_admission::receipt_bridge::k1_seat_from_verdict(
                &k1_accepts_poly,
                ctx.k1_build_root,
                ctx.k1_fuel,
                None,
            ),
            mutant_checker_reject,
        ],
        None,
    )
    .expect("build mutant B receipt");
    assert!(matches!(
        mutant_b.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
            ConsensusDisagreementV1::AcceptVsReject { .. }
        ))
    ));

    // Mutant C: rejection-class conflict (K1 rejects UniverseViolation, mutated
    // checker classifies IllTyped).
    let k1_rejects_univ = check(
        &reject_univ_case.k1_env,
        &reject_univ_case.k1_decl,
        Budget::DEFAULT,
    );
    let mutant_c = ConsensusReceiptV1::build(
        mutant_a.provenance.clone(),
        fln_hash::certificate::ConsensusPolicyV1::Release,
        vec![
            fln_admission::receipt_bridge::k1_seat_from_verdict(
                &k1_rejects_univ,
                ctx.k1_build_root,
                ctx.k1_fuel,
                None,
            ),
            SeatEvidenceV1 {
                seat: ReceiptSeatKindV1::IndependentChecker,
                engine_id: "fln-checker-mutant-class".to_owned(),
                engine_version: 1,
                engine_build_root: ctx.checker_build_root,
                fuel: ctx.checker_fuel,
                outcome: SeatOutcomeV1::Rejected {
                    reason: ClaimedRejectionV1::IllTyped,
                },
                replay_trace_root: None,
                witness_attestation: None,
            },
        ],
        None,
    )
    .expect("build mutant C receipt");
    assert!(matches!(
        mutant_c.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
            ConsensusDisagreementV1::RejectionClassConflict { .. }
        ))
    ));

    // Mutant D: Zero-outvote against 3-to-1 majority (K1 + K2 + IndependentChecker
    // ALL accept, while 1 foreign ExternalWitness `ext-lean4checker` rejects).
    let real_checker_accepts_poly = admit(
        &accept_case.checker_env,
        &accept_case.checker_entry,
        AdmissionBudget::unlimited(),
    );
    assert!(real_checker_accepts_poly.is_admitted());
    let foreign_reject = ExternalWitnessReport {
        witness: ExternalWitnessKind::Lean4Checker,
        engine_version: 1,
        engine_build_root: engine_build_root_from_authority("ext-lean4checker"),
        fuel: ctx.k1_fuel,
        outcome: SeatOutcomeV1::Rejected {
            reason: ClaimedRejectionV1::UniverseViolation,
        },
        replay_trace_root: None,
        attestation: None,
    }
    .into_seat_evidence();
    let k2_accept = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK2,
        engine_id: ENGINE_ID_KERNEL_K2.to_owned(),
        engine_version: 1,
        engine_build_root: engine_build_root_from_authority(ENGINE_ID_KERNEL_K2),
        fuel: ctx.k1_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    let mutant_d = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        root_of("env"),
        root_of("mutant-d"),
        root_of("mutant-d"),
        root_of("policy-release"),
        &k1_accepts_poly,
        Some(&real_checker_accepts_poly),
        vec![k2_accept, foreign_reject],
    )
    .expect("build mutant D receipt");
    assert!(
        matches!(
            mutant_d.consensus_status,
            ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
                ConsensusDisagreementV1::AcceptVsReject {
                    reject_seat: ReceiptSeatKindV1::ExternalWitness,
                    ..
                }
            ))
        ),
        "1 dissenting foreign witness must halt even against 3 accepting seats: {:?}",
        mutant_d.consensus_status
    );

    // Every halting mutant MUST be refused by ReceiptPublisherV1::publish_agreed,
    // quarantined exclusively in quarantine_dir, and NEVER appended to the log.
    for (idx, mutant) in [&mutant_a, &mutant_b, &mutant_c, &mutant_d]
        .iter()
        .enumerate()
    {
        let fname = format!("mutant-{idx}.rcpt");
        assert!(matches!(
            ReceiptPublisherV1::publish_agreed(
                &lanes.agreed_dir,
                &fname,
                mutant,
                &mut never_cancel
            ),
            Outcome::Complete(Err(ReceiptPublishError::HaltedReceiptRefusedForAgreedLane))
        ));

        let published = match publish_and_log_receipt(
            &lanes,
            &fname,
            mutant,
            Some(&mut store),
            &mut never_cancel,
        ) {
            Outcome::Complete(Ok(p)) => p,
            other => panic!("quarantine publication failed: {other:?}"),
        };
        assert_eq!(published.lane, PublicationLane::QuarantinedHalt);
        assert!(published.transparency_entry.is_none());
        assert!(!lanes.agreed_dir.join(&fname).exists());
        assert!(lanes.quarantine_dir.join(&fname).is_file());
    }
    assert_eq!(
        store.log().tree_size(),
        0,
        "halted/disagreement receipts must NEVER enter the transparency log"
    );
}

#[test]
fn external_witness_sampling_seam_is_deterministic_and_compat_bench_never_logs() {
    let policy = ExternalWitnessSamplePolicyV1::new(1, 16).expect("valid 1/16 rate");
    assert!(ExternalWitnessSamplePolicyV1::new(0, 0).is_none());
    assert!(ExternalWitnessSamplePolicyV1::new(17, 16).is_none());

    let sample_digest = ContentDigest::new(hash(Domain::DeclContent, b"decl-alpha").0);

    // Determinism: repeated invocations yield identical bucket and selection.
    let d1 = policy.decide(
        ExternalWitnessKind::Lean4Checker,
        VerificationPolicy::Standard,
        sample_digest,
        RiskProfile::none(),
    );
    let d2 = policy.decide(
        ExternalWitnessKind::Lean4Checker,
        VerificationPolicy::Standard,
        sample_digest,
        RiskProfile::none(),
    );
    assert_eq!(d1, d2);

    // CompatBench is never sampled and never attestable.
    let bench = policy.decide(
        ExternalWitnessKind::Lean4Checker,
        VerificationPolicy::CompatBench,
        sample_digest,
        RiskProfile::only(HighRiskForm::Recursor),
    );
    assert!(!bench.selected);
    assert!(!bench.attestable);
    assert_eq!(
        bench.reason,
        ExternalWitnessSampleReason::CompatBenchNonAttestable
    );

    // Release and Paranoid always select every foreign witness.
    let rel = policy.decide(
        ExternalWitnessKind::Lean4Lean,
        VerificationPolicy::Release,
        sample_digest,
        RiskProfile::none(),
    );
    assert!(rel.selected);
    assert_eq!(rel.reason, ExternalWitnessSampleReason::ReleaseClosure);

    let par = policy.decide(
        ExternalWitnessKind::WasmJudge,
        VerificationPolicy::Paranoid,
        sample_digest,
        RiskProfile::none(),
    );
    assert!(par.selected);
    assert_eq!(par.reason, ExternalWitnessSampleReason::ParanoidMandatory);

    // High-risk floor overrides ordinary bucket exclusion under Standard.
    let mut found_outside = None;
    for i in 0u64..256 {
        let dig = ContentDigest::new(hash(Domain::DeclContent, &i.to_le_bytes()).0);
        let probe = policy.decide(
            ExternalWitnessKind::Lean4Checker,
            VerificationPolicy::Standard,
            dig,
            RiskProfile::none(),
        );
        if !probe.selected {
            found_outside = Some(dig);
            break;
        }
    }
    let outside = found_outside.expect("1/16 bucket should have an outside digest in 256 probes");
    let high_risk = policy.decide(
        ExternalWitnessKind::Lean4Checker,
        VerificationPolicy::Standard,
        outside,
        RiskProfile::only(HighRiskForm::QuotientPrimitive),
    );
    assert!(high_risk.selected);
    assert_eq!(high_risk.reason, ExternalWitnessSampleReason::HighRiskFloor);

    // CompatBench receipt MUST be refused when paired with a transparency log.
    let scratch = TempScratch::new("compat-bench-no-log");
    let lanes = scratch.lanes();
    let mut store = open_log(&scratch.path().join("tlog"), "fln.gii.compat.tlog");
    let ctx = build_context();
    let corpus = build_dual_corpus();
    let k1_out = check(&corpus[0].k1_env, &corpus[0].k1_decl, Budget::DEFAULT);
    let compat_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::CompatBench,
        &ctx,
        root_of("env"),
        root_of("compat"),
        root_of("compat"),
        root_of("policy-compat"),
        &k1_out,
        None,
        Vec::new(),
    )
    .expect("build compat-bench receipt");
    assert_eq!(
        compat_receipt.consensus_status,
        ConsensusStatusV1::AgreedAccepted
    );
    let mut never_cancel = || false;
    assert!(matches!(
        publish_and_log_receipt(
            &lanes,
            "compat.rcpt",
            &compat_receipt,
            Some(&mut store),
            &mut never_cancel,
        ),
        Outcome::Complete(Err(AdmissionPublicationError::NonAttestablePolicyForLog))
    ));
    assert_eq!(store.log().tree_size(), 0);
}

#[test]
fn fl_inv_07_exhaustion_missing_seats_cancellation_and_real_admitted_transition() {
    let scratch = TempScratch::new("fl-inv-07");
    let lanes = scratch.lanes();
    let mut store = open_log(&scratch.path().join("tlog"), "fln.gii.inv07.tlog");
    let ctx = build_context();
    let corpus = build_dual_corpus();
    let poly_case = &corpus[1];

    // 1. Real K1 step-budget exhaustion (`steps = 0`) -> ResourceExhausted halt (never Accepted/Rejected).
    let mut tight = Budget::DEFAULT;
    tight.steps = 0;
    let k1_exhausted = check(&poly_case.k1_env, &poly_case.k1_decl, tight);
    assert!(matches!(k1_exhausted, Outcome::Inconclusive(_)));
    let checker_ok = admit(
        &poly_case.checker_env,
        &poly_case.checker_entry,
        AdmissionBudget::unlimited(),
    );
    let exh_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        root_of("env"),
        root_of("exh"),
        root_of("exh"),
        root_of("policy"),
        &k1_exhausted,
        Some(&checker_ok),
        Vec::new(),
    )
    .expect("build exhausted receipt");
    assert!(matches!(
        exh_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::ResourceExhausted {
            seat: ReceiptSeatKindV1::KernelK1,
            ..
        })
    ));

    // 2. Paranoid policy without K2 / simple verifier halts with MissingRequiredSeat.
    let k1_ok = check(&poly_case.k1_env, &poly_case.k1_decl, Budget::DEFAULT);
    let par_missing = build_declaration_consensus_receipt(
        VerificationPolicy::Paranoid,
        &ctx,
        root_of("env"),
        root_of("par-missing"),
        root_of("par-missing"),
        root_of("policy-par"),
        &k1_ok,
        Some(&checker_ok),
        Vec::new(),
    )
    .expect("build paranoid missing-seat receipt");
    assert_eq!(
        par_missing.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
            seat: ReceiptSeatKindV1::KernelK2,
        })
    );

    // 3. Paranoid policy WITH K1 + K2 + IndependentChecker + SimpleVerifier + ForeignWitness agrees!
    let par_full = build_declaration_consensus_receipt(
        VerificationPolicy::Paranoid,
        &ctx,
        root_of("env"),
        root_of("par-full"),
        root_of("par-full"),
        root_of("policy-par"),
        &k1_ok,
        Some(&checker_ok),
        vec![
            SeatEvidenceV1 {
                seat: ReceiptSeatKindV1::KernelK2,
                engine_id: ENGINE_ID_KERNEL_K2.to_owned(),
                engine_version: 1,
                engine_build_root: engine_build_root_from_authority(ENGINE_ID_KERNEL_K2),
                fuel: ctx.k1_fuel,
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
                replay_trace_root: None,
                witness_attestation: None,
            },
            SeatEvidenceV1 {
                seat: ReceiptSeatKindV1::SimpleCertificateVerifier,
                engine_id: ENGINE_ID_SIMPLE_VERIFIER.to_owned(),
                engine_version: 1,
                engine_build_root: engine_build_root_from_authority(ENGINE_ID_SIMPLE_VERIFIER),
                fuel: ctx.k1_fuel,
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
                replay_trace_root: None,
                witness_attestation: None,
            },
            ExternalWitnessReport {
                witness: ExternalWitnessKind::WasmJudge,
                engine_version: 1,
                engine_build_root: engine_build_root_from_authority("ext-fln-wasm-judge"),
                fuel: ctx.k1_fuel,
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
                replay_trace_root: None,
                attestation: None,
            }
            .into_seat_evidence(),
        ],
    )
    .expect("build full paranoid receipt");
    assert_eq!(par_full.consensus_status, ConsensusStatusV1::AgreedAccepted);

    // 4. Skipped independent checker under Standard records NotRun (honest halt, not fake agreement).
    let skipped = build_declaration_consensus_receipt(
        VerificationPolicy::Standard,
        &ctx,
        root_of("env"),
        root_of("skipped"),
        root_of("skipped"),
        root_of("policy-std"),
        &k1_ok,
        None,
        Vec::new(),
    )
    .expect("build skipped receipt");
    assert_eq!(
        skipped.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
            seat: ReceiptSeatKindV1::IndependentChecker,
            engine_id: "fln-checker".to_owned(),
            reason: SeatNoAnswerReasonV1::NotRun,
        })
    );

    // 5. Cooperative cancel during publish_and_log_receipt returns Outcome::Inconclusive
    // without publishing any file or appending any log leaf.
    let mut always_cancel = || true;
    assert!(matches!(
        publish_and_log_receipt(
            &lanes,
            "cancelled.rcpt",
            &par_full,
            Some(&mut store),
            &mut always_cancel,
        ),
        Outcome::Inconclusive(_)
    ));
    assert!(!lanes.agreed_dir.join("cancelled.rcpt").exists());
    assert_eq!(store.log().tree_size(), 0);

    // 6. Real `fln_admission::Admitted::admit_declaration` transition bridged
    // straight into a canonical ConsensusReceiptV1 + transparency log entry!
    let admitted_engine = Admitted {
        environment: Environment::new(),
        checker_environment: None,
        imported_modules: Arc::new(BTreeSet::new()),
        imported_environment: None,
        imported_module_dependencies: Arc::new(BTreeMap::new()),
        executable_opaques: Arc::new(BTreeSet::new()),
        runtime_initializers: Arc::new(BTreeSet::new()),
        options: KVMap::new(),
    };
    let options = KVMap::new();
    let decl = Declaration::Axiom(AxiomVal {
        base: ConstantVal {
            name: n("LiveAdmitted"),
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        },
        is_unsafe: false,
    });
    let transition = match admitted_engine
        .admit_declaration(decl, &options, EngineAdmissionLimits::new(Budget::DEFAULT))
        .expect("real admission must succeed")
    {
        Outcome::Complete(t) => t,
        other => panic!("expected complete admission, got {other:?}"),
    };
    let live_receipt = build_admitted_declaration_receipt(
        &transition,
        VerificationPolicy::Release,
        &ctx,
        root_of("live-input"),
        Vec::new(),
    )
    .expect("build receipt from live Admitted transition");
    assert_eq!(
        live_receipt.consensus_status,
        ConsensusStatusV1::AgreedAccepted
    );
    assert_ne!(
        live_receipt.provenance.environment_root,
        live_receipt.provenance.declaration_root
    );

    let mut never_cancel = || false;
    let published = match publish_and_log_receipt(
        &lanes,
        "live.rcpt",
        &live_receipt,
        Some(&mut store),
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok(p)) => p,
        other => panic!("publish live receipt failed: {other:?}"),
    };
    assert_eq!(published.lane, PublicationLane::Agreed);
    assert_eq!(store.log().tree_size(), 1);

    // 7. Overlapping lane directories (even via `sub/../agreed`) are refused
    // before writing anything.
    let overlapping = AdmissionPublicationLanes::new(
        lanes.agreed_dir.clone(),
        lanes.agreed_dir.join("nested/../"),
    );
    assert!(matches!(
        publish_and_log_receipt(
            &overlapping,
            "overlap.rcpt",
            &live_receipt,
            None,
            &mut never_cancel
        ),
        Outcome::Complete(Err(AdmissionPublicationError::OverlappingLanes { .. }))
    ));

    // 8. A forged receipt claiming AgreedAccepted when seats actually disagree
    // must be refused by receipt.validate() before lane routing or disk I/O.
    let mut forged = live_receipt.clone();
    forged.seats[1].outcome = SeatOutcomeV1::Rejected {
        reason: ClaimedRejectionV1::IllTyped,
    };
    assert!(matches!(
        publish_and_log_receipt(
            &lanes,
            "forged.rcpt",
            &forged,
            Some(&mut store),
            &mut never_cancel
        ),
        Outcome::Complete(Err(AdmissionPublicationError::ReceiptPublish(
            ReceiptPublishError::InvalidReceipt(_)
        )))
    ));
    assert!(!lanes.agreed_dir.join("forged.rcpt").exists());
    assert!(!lanes.quarantine_dir.join("forged.rcpt").exists());
    assert_eq!(store.log().tree_size(), 1);
}
