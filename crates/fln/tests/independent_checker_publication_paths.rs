//! Qualification suite for independent-checker publication coverage across all
//! public entry points, witness/council failure modes, and real native vs. Wasm
//! module/corpus lanes (Dicklesworthstone/franken_lean#8).
//!
//! Covers all three acceptance criteria:
//! - AT1: Accepted and deliberately inconsistent declarations across every
//!   public publication entry point (`admit_declaration`, `admit_decl`,
//!   `admit_declarations`, `decide_bv` / `decide_bv_with_cancel`,
//!   `admit_source_declaration`, `execute_definition`, `check_olean_*` /
//!   `check_decoded_olean`, `import_olean_modules_with_posture`, and
//!   `seal_olean_capsule` / `verify_olean_capsule`), proving that a negative
//!   independent verdict prevents publication even when K1 accepts, with zero
//!   retained state from refused input.
//! - AT2: Empty councils, missing checker data, Reference-oracle vs. genuine
//!   independent implementation separation, stale witness bindings, and
//!   exhausted budgets, strictly distinguishing `Accepted`, `Rejected`,
//!   `Inconclusive`, and `Unavailable` with zero silent release approval.
//! - AT3: Supported module and pinned corpus lanes with named denominators,
//!   explicit independent-implementation identification, and separate native
//!   vs. `wasm32-wasip1` execution results.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use fln::capsule::{
    CapsuleError, CapsuleLimits, CapsuleVerification, PINNED_EPOCH, seal_olean_capsule,
    verify_olean_capsule,
};
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::source_check::modules::reuse::{
    CheckerIdentity, ImportClosureKey, ImportPostureRequest, ImportReuseStore, ReuseVerified,
};
use fln::{
    AxiomVal, BinderInfo, Budget, CheckerAdmissionGround, ConstantInfo, ConstantVal,
    ConstructorVal, ContentRoot, Declaration, DefinitionSafety, DefinitionVal, Engine,
    EngineAdmissionError, EngineAdmissionLimits, EngineBvDecideError, EngineBvDecideLimits,
    EngineBvDecideOutcome, EngineExecutionError, EngineExecutionLimits, EpochId, Expr,
    InductiveVal, KVMap, Level, Mode, Name, OLEAN_ACCEPTED_VERSIONS, OLEAN_PIN_COMMIT,
    OLEAN_PIN_TAG, OLEAN_REGION_ALIGN, OleanCheckError, OleanCheckLimits, OleanFrontierJobs,
    OleanModuleImport, OleanModuleInput, OleanModuleWriteInput, OleanWriteBudget, OleanWriteHeader,
    Outcome, RecursorRule, RecursorVal, ReducibilityHints, ReproducibilityProfile, TheoremVal,
    VerificationPolicy, decode_olean_artifact, encode_olean_module, independent_reading,
};
use fln_admission::receipt_bridge::{
    BoundExternalWitnessReport, ENGINE_ID_KERNEL_K1, ExecutionSubstrate, ExternalWitnessKind,
    ExternalWitnessReport, PublicationLane, ReceiptBuildContext, ReceiptDisposition,
    StaleWitnessError, WitnessBinding, build_checked_olean_receipt,
    build_declaration_consensus_receipt, classify_consensus_status,
    collect_bound_external_witness_seats, engine_build_root_from_authority,
    publish_and_log_receipt, receipt_has_independent_implementation,
    seat_is_independent_implementation,
};
use fln_checker::admit::{AdmissionBudget, admit as checker_admit};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, EnvironmentBudget, EnvironmentOutcome,
};
use fln_checker::wire::{DecodeBudget, DecodeOutcome, decode_expr, decode_name};
use fln_core::mode::BuildProfileId;
use fln_env::environment::Environment;
use fln_hash::canon::Canonical;
use fln_hash::certificate::ConsensusPolicyV1;
use fln_hash::domain::{Domain, hash};
use fln_hash::receipt::{
    ConsensusHaltReasonV1, ConsensusReceiptV1, ConsensusStatusV1, ReceiptProvenanceV1,
    ReceiptRefusalV1, ReceiptSeatKindV1, SeatEvidenceV1, SeatNoAnswerReasonV1, SeatOutcomeV1,
    evaluate_consensus,
};
use fln_hash::transparency::{TransparencyLogStoreV1, TransparencyStorageLimits};
use fln_kernel::capability::admit as kernel_admit;
use fln_kernel::check as kernel_check;
use fln_kernel::council::{Council, CouncilOutcome, SeatOrigin, convene};
use fln_verdict::{BoolExpr, BvDecideRequest};

const STACK_BYTES: usize = 8 * 1024 * 1024;
const STDLIB_STACK_BYTES: usize = 32 * 1024 * 1024;
static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

fn n(dotted: &str) -> Name {
    Name::from_components(dotted.split('.'))
}

fn b(idx: u32) -> Expr {
    Expr::bvar(idx).expect("valid bvar")
}

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

fn on_stack<R: Send>(stack_bytes: usize, body: impl FnOnce() -> R + Send) -> R {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(stack_bytes)
            .spawn_scoped(scope, body)
            .expect("spawn test thread")
            .join()
            .expect("join test thread")
    })
}

fn make_scratch_dir(tag: &str) -> PathBuf {
    let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("fln-issue8-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir).expect("create test scratch directory");
    dir
}

fn bv_request(proposition: BoolExpr, name: &str) -> BvDecideRequest {
    let thm = valid_prop_identity_theorem(name);
    BvDecideRequest::new(
        proposition,
        n(name),
        Vec::new(),
        thm.base.type_,
        thm.value,
        Mode::Sound,
        ReproducibilityProfile::Standard,
    )
}

fn valid_prop_identity_theorem(name: &str) -> TheoremVal {
    let prop = Expr::sort(Level::zero());
    TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::forall_e(
                n("P"),
                prop.clone(),
                Expr::forall_e(n("h"), b(0), b(1), BinderInfo::Default),
                BinderInfo::Default,
            ),
        },
        value: Expr::lam(
            n("P"),
            prop,
            Expr::lam(n("h"), b(0), b(0), BinderInfo::Default),
            BinderInfo::Default,
        ),
        all: vec![n(name)],
    }
}

fn forged_prop_identity_theorem(name: &str) -> TheoremVal {
    let prop = Expr::sort(Level::zero());
    TheoremVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::forall_e(
                n("P"),
                prop.clone(),
                Expr::forall_e(n("h"), b(0), b(1), BinderInfo::Default),
                BinderInfo::Default,
            ),
        },
        value: Expr::lam(
            n("P"),
            prop,
            Expr::lam(n("h"), b(0), b(1), BinderInfo::Default),
            BinderInfo::Default,
        ),
        all: vec![n(name)],
    }
}

fn simple_prop_axiom(name: &str) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe: false,
    })
}

fn unsafe_prop_id_def(name: &str, prop_name: &str, binder_info: BinderInfo) -> ConstantInfo {
    let prop = Expr::const_(n(prop_name), vec![]);
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: n(name),
            level_params: vec![],
            type_: Expr::forall_e(n("h"), prop.clone(), prop.clone(), binder_info),
        },
        value: Expr::lam(n("h"), prop, b(0), binder_info),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Unsafe,
        all: vec![n(name)],
    })
}

fn encode_olean(constants: &[ConstantInfo], imports: &[&str], region: u64) -> Vec<u8> {
    let imports: Vec<_> = imports
        .iter()
        .map(|name| OleanModuleImport {
            module: n(name),
            import_all: false,
            is_exported: true,
            is_meta: false,
        })
        .collect();
    encode_olean_module(
        OleanModuleWriteInput {
            is_module: false,
            imports: &imports,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: OLEAN_PIN_TAG
                .strip_prefix('v')
                .expect("pin tag has v prefix"),
            githash: OLEAN_PIN_COMMIT,
            base_addr: region * OLEAN_REGION_ALIGN as u64,
        },
        OleanWriteBudget::default(),
    )
    .expect("encode olean module")
    .bytes
}

fn unit_inductive_rows(prefix: &str) -> Vec<ConstantInfo> {
    let family = n(&format!("{prefix}.Unit"));
    let ctor = n(&format!("{prefix}.Unit.unit"));
    let ty = || Expr::const_(family.clone(), vec![]);
    let unit = || Expr::const_(ctor.clone(), vec![]);
    let motive = Expr::forall_e(
        n("t"),
        ty(),
        Expr::sort(Level::param(n("u"))),
        BinderInfo::Default,
    );
    let rec_type = Expr::forall_e(
        n("motive"),
        motive.clone(),
        Expr::forall_e(
            n("unit"),
            Expr::app(b(0), unit()),
            Expr::forall_e(n("t"), ty(), Expr::app(b(2), b(0)), BinderInfo::Default),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    let rule = Expr::lam(
        n("motive"),
        motive,
        Expr::lam(
            n("unit"),
            Expr::app(b(0), unit()),
            b(0),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    vec![
        ConstantInfo::Rec(RecursorVal {
            base: ConstantVal {
                name: n(&format!("{prefix}.Unit.rec")),
                level_params: vec![n("u")],
                type_: rec_type,
            },
            all: vec![family.clone()],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: ctor.clone(),
                nfields: 0,
                rhs: rule,
            }],
            k: false,
            is_unsafe: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: ctor.clone(),
                level_params: vec![],
                type_: ty(),
            },
            induct: family.clone(),
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: family.clone(),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![family],
            ctors: vec![ctor],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
    ]
}

#[derive(Default)]
struct MemoryReuseStore {
    entries: Mutex<BTreeMap<ImportClosureKey, Vec<u8>>>,
}

impl MemoryReuseStore {
    fn len(&self) -> usize {
        self.entries.lock().expect("lock store").len()
    }
}

impl ImportReuseStore for MemoryReuseStore {
    fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
        Ok(self.entries.lock().expect("lock store").get(&key).cloned())
    }

    fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
        self.entries
            .lock()
            .expect("lock store")
            .insert(key, bytes.to_vec());
        Ok(())
    }
}

fn reuse_limits(policy: VerificationPolicy) -> SourceOleanImportLimits {
    let jobs = OleanFrontierJobs {
        threads: NonZeroUsize::new(1).expect("non-zero"),
        worker_stack_bytes: STACK_BYTES,
    };
    let mut check = OleanCheckLimits::new(4 * 1024 * 1024, budget());
    check = check.with_policy(policy);
    SourceOleanImportLimits {
        jobs,
        read_jobs: jobs,
        ..SourceOleanImportLimits::new(check)
    }
}

// ============================================================================
// AT1: Every public publication entry point enforces independent-checker veto
//      and retains zero state from refused inputs
// ============================================================================

#[test]
fn at1_declaration_batch_and_reflected_theorem_doors_enforce_independent_veto_with_zero_retained_state()
 {
    on_stack(STACK_BYTES, || {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);

        // 1. admit_declaration & admit_decl: valid Release accepted.
        let valid = Declaration::Thm(valid_prop_identity_theorem("AT1.validId"));
        let admitted = engine
            .admit_declaration(
                valid.clone(),
                &options,
                EngineAdmissionLimits::new(budget()),
            )
            .expect("Release admits valid theorem")
            .into_complete()
            .expect("Release completes");
        assert_eq!(
            admitted.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(admitted.engine.environment().contains(&n("AT1.validId")));
        assert!(
            engine.environment().is_empty(),
            "receiver must remain untouched"
        );
        assert_eq!(engine.logical_root(&options), base_root);

        let via_admit_decl = engine
            .admit_decl(valid.clone(), EngineAdmissionLimits::new(budget()))
            .expect("admit_decl accepts valid theorem")
            .into_complete()
            .expect("admit_decl completes");
        assert_eq!(
            via_admit_decl.result_logical_root,
            admitted.result_logical_root
        );

        // Deliberately inconsistent declaration rejected; zero retained state.
        let forged = Declaration::Thm(forged_prop_identity_theorem("AT1.forgedId"));
        assert!(matches!(
            engine.admit_declaration(
                forged.clone(),
                &options,
                EngineAdmissionLimits::new(budget())
            ),
            Err(EngineAdmissionError::KernelRejected { .. })
        ));
        assert!(engine.environment().is_empty());
        assert_eq!(engine.logical_root(&options), base_root);

        // K1 accepts, independent checker vetoes via constrained step budget ->
        // CouncilNoAnswer, zero retained state.
        let mut veto_limits = EngineAdmissionLimits::new(budget());
        veto_limits.checker.admission.inference.max_steps = 0;
        assert!(matches!(
            engine.admit_declaration(valid.clone(), &options, veto_limits),
            Err(EngineAdmissionError::CouncilNoAnswer { .. })
        ));
        assert!(engine.environment().is_empty());
        assert_eq!(engine.logical_root(&options), base_root);

        // Standard and CompatBench are refused upfront on admit_declaration even
        // for high-risk unsafe declarations that sampling would otherwise select!
        let base_with_prop = engine
            .admit_declaration(
                Declaration::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n("AT1.PropAtom"),
                        level_params: vec![],
                        type_: Expr::sort(Level::zero()),
                    },
                    is_unsafe: false,
                }),
                &options,
                EngineAdmissionLimits::new(budget()),
            )
            .expect("admit prop atom")
            .into_complete()
            .expect("prop atom completes")
            .engine;
        let prop_root = base_with_prop.logical_root(&options);
        let ConstantInfo::Defn(unsafe_def) =
            unsafe_prop_id_def("AT1.unsafeId", "AT1.PropAtom", BinderInfo::Default)
        else {
            unreachable!()
        };
        for policy in [
            VerificationPolicy::Standard,
            VerificationPolicy::CompatBench,
        ] {
            let refused = base_with_prop.admit_declaration(
                Declaration::Defn(unsafe_def.clone()),
                &options,
                EngineAdmissionLimits::new(budget()).with_policy(policy),
            );
            assert!(
                matches!(refused, Err(EngineAdmissionError::CheckerBridge { .. })),
                "admit_declaration must refuse {policy} upfront even on high-risk decls, got {refused:?}"
            );
            assert!(!base_with_prop.environment().contains(&n("AT1.unsafeId")));
            assert_eq!(base_with_prop.logical_root(&options), prop_root);
        }

        // Paranoid halts fail-closed on admit_declaration.
        let paranoid = engine.admit_declaration(
            valid.clone(),
            &options,
            EngineAdmissionLimits::new(budget()).with_policy(VerificationPolicy::Paranoid),
        );
        assert!(
            matches!(
                paranoid,
                Err(EngineAdmissionError::CouncilNoAnswer { ref summary })
                    if summary.contains("paranoid-second-witness")
            ),
            "Paranoid must halt fail-closed, got {paranoid:?}"
        );
        assert!(engine.environment().is_empty());

        // 2. admit_declarations batch atomicity: first valid, second vetoed ->
        //    zero retained state (first declaration is NOT published).
        let second_valid = Declaration::Thm(valid_prop_identity_theorem("AT1.secondId"));
        let batch_refused = engine.admit_declarations(
            &[valid.clone(), forged],
            &options,
            EngineAdmissionLimits::new(budget()),
        );
        assert!(matches!(
            batch_refused,
            Err(EngineAdmissionError::BatchDeclaration { index: 1, .. })
        ));
        assert!(engine.environment().is_empty());
        assert_eq!(engine.logical_root(&options), base_root);

        let batch_vetoed =
            engine.admit_declarations(&[valid.clone(), second_valid], &options, veto_limits);
        assert!(matches!(
            batch_vetoed,
            Err(EngineAdmissionError::BatchDeclaration { index: 0, ref error })
                if matches!(error.as_ref(), EngineAdmissionError::CouncilNoAnswer { .. })
        ));
        assert!(engine.environment().is_empty());

        // 3. decide_bv & decide_bv_with_cancel (reflected theorems):
        let bv_ok = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "AT1.bvTrue"),
                &options,
                EngineBvDecideLimits::new(budget()),
            )
            .expect("decide_bv accepts true proposition under Release");
        let EngineBvDecideOutcome::Proved(pub_bv) = bv_ok else {
            panic!("expected Proved outcome for true proposition");
        };
        assert_eq!(
            pub_bv.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(pub_bv.engine.environment().contains(&n("AT1.bvTrue")));
        assert!(engine.environment().is_empty());

        // False proposition -> Counterexample, zero retained state.
        let bv_false = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(false), "AT1.bvFalse"),
                &options,
                EngineBvDecideLimits::new(budget()),
            )
            .expect("decide_bv refutes false proposition");
        assert!(matches!(bv_false, EngineBvDecideOutcome::Counterexample(_)));
        assert!(engine.environment().is_empty());

        // Independent checker vetoes reflected theorem even after Verdict + K1 accept!
        let mut bv_veto = EngineBvDecideLimits::new(budget());
        bv_veto.admission.checker.admission.inference.max_steps = 0;
        let bv_halted = engine.decide_bv(
            bv_request(BoolExpr::Constant(true), "AT1.bvVetoed"),
            &options,
            bv_veto,
        );
        assert!(
            matches!(
                bv_halted,
                Err(EngineBvDecideError::Admission(
                    EngineAdmissionError::CouncilNoAnswer { .. }
                ))
            ),
            "checker veto must block reflected-theorem publication, got {bv_halted:?}"
        );
        assert!(engine.environment().is_empty());
        assert_eq!(engine.logical_root(&options), base_root);

        // Standard, CompatBench, and Paranoid policies refuse/halt reflected publication!
        for policy in [
            VerificationPolicy::Standard,
            VerificationPolicy::CompatBench,
        ] {
            let mut pol_limits = EngineBvDecideLimits::new(budget());
            pol_limits.admission = pol_limits.admission.with_policy(policy);
            let res = engine.decide_bv(
                bv_request(BoolExpr::Constant(true), "AT1.bvPolicy"),
                &options,
                pol_limits,
            );
            assert!(
                matches!(
                    res,
                    Err(EngineBvDecideError::Admission(
                        EngineAdmissionError::CheckerBridge { .. }
                    ))
                ),
                "decide_bv must refuse {policy} upfront, got {res:?}"
            );
            assert!(engine.environment().is_empty());
        }
        let mut bv_paranoid = EngineBvDecideLimits::new(budget());
        bv_paranoid.admission = bv_paranoid
            .admission
            .with_policy(VerificationPolicy::Paranoid);
        assert!(matches!(
            engine.decide_bv(
                bv_request(BoolExpr::Constant(true), "AT1.bvParanoid"),
                &options,
                bv_paranoid,
            ),
            Err(EngineBvDecideError::Admission(
                EngineAdmissionError::CouncilNoAnswer { .. }
            ))
        ));
        assert!(engine.environment().is_empty());
        assert_eq!(engine.logical_root(&options), base_root);
    });
}

#[test]
fn at1_source_module_reuse_and_capsule_doors_enforce_independent_veto_with_zero_retained_state() {
    on_stack(STACK_BYTES, || {
        let options = KVMap::new();

        // 4. Source definitions & execution (`admit_source_declaration` & `execute_definition`):
        let seeded = Engine::with_source_seed(EngineAdmissionLimits::new(budget()))
            .expect("source seed")
            .into_complete()
            .expect("source seed completes");
        let seed_root = seeded.logical_root(&options);

        let src_ok = seeded
            .admit_source_declaration(
                b"def at1Ok (x : Nat) : Nat := x",
                &options,
                EngineAdmissionLimits::new(budget()),
            )
            .expect("valid source def")
            .into_complete()
            .expect("source def completes");
        assert!(src_ok.engine.environment().contains(&n("at1Ok")));
        assert!(!seeded.environment().contains(&n("at1Ok")));
        assert_eq!(seeded.logical_root(&options), seed_root);

        // Inconsistent source theorem rejected, zero retained state.
        assert!(
            seeded
                .admit_source_declaration(
                    b"theorem at1Bad : (1 : Nat) = 2 := by rfl",
                    &options,
                    EngineAdmissionLimits::new(budget()),
                )
                .is_err()
        );
        assert!(!seeded.environment().contains(&n("at1Bad")));
        assert_eq!(seeded.logical_root(&options), seed_root);

        // Checker veto on source admission & execute_source_definition when K1 accepts!
        let mut src_veto = EngineAdmissionLimits::new(budget());
        src_veto.checker.admission.inference.max_steps = 0;
        assert!(matches!(
            seeded.admit_source_declaration(
                b"def at1Veto (x : Nat) : Nat := x",
                &options,
                src_veto
            ),
            Err(EngineExecutionError::CouncilNoAnswer { .. })
        ));
        assert!(!seeded.environment().contains(&n("at1Veto")));
        assert_eq!(seeded.logical_root(&options), seed_root);

        let mut exec_veto = EngineExecutionLimits::new(budget());
        exec_veto.checker.admission.inference.max_steps = 0;
        assert!(matches!(
            seeded.execute_source_definition(b"def at1ExecVeto : Nat := 7", &options, exec_veto),
            Err(EngineExecutionError::CouncilNoAnswer { .. })
        ));
        assert!(!seeded.environment().contains(&n("at1ExecVeto")));
        assert_eq!(seeded.logical_root(&options), seed_root);

        // Standard/CompatBench refused upfront on source door too.
        for policy in [
            VerificationPolicy::Standard,
            VerificationPolicy::CompatBench,
        ] {
            let pol = EngineAdmissionLimits::new(budget()).with_policy(policy);
            assert!(matches!(
                seeded.admit_source_declaration(b"def at1Pol (x : Nat) : Nat := x", &options, pol),
                Err(EngineExecutionError::CheckerBridge { .. })
            ));
            assert!(!seeded.environment().contains(&n("at1Pol")));
        }

        // 5. Module imports (`check_olean_artifact`, `check_decoded_olean`, `check_olean_modules`):
        // Plant a genuine disagreement where K1 ACCEPTS primary_bytes cleanly
        // (binder info does not affect typing) while fln-checker's independent
        // reading disagrees (`CouncilHalted`, NOT merely budget exhaustion!).
        let empty = Engine::from_environment(Environment::new());
        let empty_root = empty.logical_root(&options);
        let primary_rows = vec![
            simple_prop_axiom("AT1Mod.P"),
            unsafe_prop_id_def("AT1Mod.id", "AT1Mod.P", BinderInfo::Default),
        ];
        let flipped_rows = vec![
            simple_prop_axiom("AT1Mod.P"),
            unsafe_prop_id_def("AT1Mod.id", "AT1Mod.P", BinderInfo::Implicit),
        ];
        let primary_bytes = encode_olean(&primary_rows, &[], 2);
        let flipped_bytes = encode_olean(&flipped_rows, &[], 2);
        let check_limits =
            OleanCheckLimits::new(primary_bytes.len().max(flipped_bytes.len()) * 4, budget());

        // Positive control: unmutated module passes K1 + fln-checker under Release.
        let clean_checked = empty
            .check_olean_artifact(&primary_bytes, &options, check_limits)
            .expect("clean module checks under Release")
            .into_complete()
            .expect("clean module completes");
        assert!(
            clean_checked
                .declarations
                .iter()
                .all(|d| d.is_checker_reviewed())
        );

        // Negative independent verdict when K1 accepts:
        let mut tampered_decoded =
            decode_olean_artifact(&primary_bytes, check_limits.decode).expect("decode primary");
        tampered_decoded.independent = independent_reading(&[&flipped_bytes], check_limits.decode);
        let disagreed = empty.check_decoded_olean(tampered_decoded, &options, check_limits);
        assert!(
            matches!(
                disagreed,
                Err(OleanCheckError::Admission(
                    EngineAdmissionError::BatchDeclaration { ref error, .. }
                )) if matches!(error.as_ref(), EngineAdmissionError::CouncilHalted { .. })
            ),
            "negative independent verdict must halt publication even when K1 accepts, got {disagreed:?}"
        );
        assert!(empty.environment().is_empty());
        assert_eq!(empty.logical_root(&options), empty_root);

        // Subsumed axiom repeat under Paranoid must NOT silently succeed!
        let axiom_only = encode_olean(&[simple_prop_axiom("AT1Mod.P")], &[], 3);
        let with_axiom = empty
            .check_olean_artifact(&axiom_only, &options, check_limits)
            .expect("admit initial axiom")
            .into_complete()
            .expect("initial axiom completes")
            .engine;
        let repeat_paranoid = with_axiom.check_olean_artifact(
            &axiom_only,
            &options,
            check_limits.with_policy(VerificationPolicy::Paranoid),
        );
        assert!(
            matches!(
                repeat_paranoid,
                Ok(Outcome::Inconclusive(_))
                    | Err(OleanCheckError::Admission(
                        EngineAdmissionError::CouncilNoAnswer { .. }
                    ))
            ),
            "subsumed axiom repeat must halt fail-closed under Paranoid (never Complete), got {repeat_paranoid:?}"
        );
        assert!(
            !matches!(repeat_paranoid, Ok(Outcome::Complete(_))),
            "Paranoid must never return Outcome::Complete on a subsumed axiom repeat"
        );

        // 6. Reusable verified imports (`import_olean_modules_with_posture`):
        let base_bytes = encode_olean(
            &[ConstantInfo::Thm(valid_prop_identity_theorem(
                "ReuseBase.t",
            ))],
            &[],
            4,
        );
        let top_bytes = encode_olean(
            &[ConstantInfo::Thm(valid_prop_identity_theorem("ReuseTop.t"))],
            &["ReuseBase"],
            5,
        );
        let forged_top_bytes = encode_olean(
            &[ConstantInfo::Thm(forged_prop_identity_theorem(
                "ReuseTop.t",
            ))],
            &["ReuseBase"],
            5,
        );
        let base_name = n("ReuseBase");
        let top_name = n("ReuseTop");
        let clean_inputs = [
            OleanModuleInput {
                name: &base_name,
                artifact: &base_bytes,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &top_name,
                artifact: &top_bytes,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let store = MemoryReuseStore::default();
        let checker_id = CheckerIdentity::of_executable(b"issue8-reuse-checker-v1");

        // Refused forged module leaves zero state in engine AND zero poisoned record in store.
        let forged_inputs = [
            clean_inputs[0],
            OleanModuleInput {
                name: &top_name,
                artifact: &forged_top_bytes,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let forged_import = empty.import_olean_modules_with_posture(
            &forged_inputs,
            std::slice::from_ref(&top_name),
            &options,
            reuse_limits(VerificationPolicy::Release),
            ImportPostureRequest::ReuseVerified(ReuseVerified {
                checker: checker_id,
                store: &store,
            }),
            None,
        );
        assert!(forged_import.is_err(), "forged module import must fail");
        assert!(empty.environment().is_empty());
        assert_eq!(empty.logical_root(&options), empty_root);

        // Cold Release import succeeds & saves verified records; warm Release reuses them.
        let warm_store = MemoryReuseStore::default();
        let (cold, cold_report) = empty
            .import_olean_modules_with_posture(
                &clean_inputs,
                std::slice::from_ref(&top_name),
                &options,
                reuse_limits(VerificationPolicy::Release),
                ImportPostureRequest::ReuseVerified(ReuseVerified {
                    checker: checker_id,
                    store: &warm_store,
                }),
                None,
            )
            .expect("cold Release reuse import")
            .into_complete()
            .expect("cold completes");
        assert_eq!(cold_report.council_modules, 2);
        assert_eq!(cold_report.reused_modules, 0);
        assert!(warm_store.len() >= 2);

        let (warm, warm_report) = empty
            .import_olean_modules_with_posture(
                &clean_inputs,
                std::slice::from_ref(&top_name),
                &options,
                reuse_limits(VerificationPolicy::Release),
                ImportPostureRequest::ReuseVerified(ReuseVerified {
                    checker: checker_id,
                    store: &warm_store,
                }),
                None,
            )
            .expect("warm Release reuse import")
            .into_complete()
            .expect("warm completes");
        assert_eq!(warm_report.reused_modules, 2);
        assert_eq!(warm.result_logical_root, cold.result_logical_root);

        // Non-Release policies CANNOT reuse warm records or save new verified records!
        for policy in [
            VerificationPolicy::Standard,
            VerificationPolicy::CompatBench,
        ] {
            let (_, non_rel_report) = empty
                .import_olean_modules_with_posture(
                    &clean_inputs,
                    std::slice::from_ref(&top_name),
                    &options,
                    reuse_limits(policy),
                    ImportPostureRequest::ReuseVerified(ReuseVerified {
                        checker: checker_id,
                        store: &warm_store,
                    }),
                    None,
                )
                .expect("non-Release import falls back to fresh check without reusing records")
                .into_complete()
                .expect("non-Release import completes");
            assert_eq!(
                non_rel_report.reused_modules, 0,
                "ReuseVerified must refuse warm reuse under {policy} policy"
            );
            let fresh_store = MemoryReuseStore::default();
            let (_, fresh_report) = empty
                .import_olean_modules_with_posture(
                    &clean_inputs,
                    std::slice::from_ref(&top_name),
                    &options,
                    reuse_limits(policy),
                    ImportPostureRequest::ReuseVerified(ReuseVerified {
                        checker: checker_id,
                        store: &fresh_store,
                    }),
                    None,
                )
                .expect("non-Release import runs without recording")
                .into_complete()
                .expect("non-Release import completes");
            assert_eq!(fresh_report.reused_modules, 0);
            assert_eq!(
                fresh_store.len(),
                0,
                "ReuseVerified must NEVER write verified records under {policy} policy"
            );
        }
        // Paranoid halts fail-closed even when warm Release records exist!
        let paranoid_reuse = empty.import_olean_modules_with_posture(
            &clean_inputs,
            std::slice::from_ref(&top_name),
            &options,
            reuse_limits(VerificationPolicy::Paranoid),
            ImportPostureRequest::ReuseVerified(ReuseVerified {
                checker: checker_id,
                store: &warm_store,
            }),
            None,
        );
        assert!(
            paranoid_reuse.is_err(),
            "Paranoid must halt even when warm Release records exist, got {paranoid_reuse:?}"
        );

        // 7. Reusable `.flnpack` capsules (`seal_olean_capsule` & `verify_olean_capsule`):
        let cap_limits = CapsuleLimits::new(4 * 1024 * 1024, budget());
        let sealed = seal_olean_capsule(&clean_inputs, &options, PINNED_EPOCH, cap_limits)
            .expect("Release seals valid module graph")
            .into_complete()
            .expect("seal completes");
        let verified = verify_olean_capsule(&sealed.bytes, cap_limits)
            .expect("Release verifies valid capsule")
            .into_complete()
            .expect("verify completes");
        assert!(matches!(
            verified,
            CapsuleVerification::Semantic(ref report)
                if report.result_logical_root == sealed.report.result_logical_root
                    && report.modules == 2
                    && report.declarations == 2
        ));

        // Forged module graph refused during sealing (no capsule bytes emitted).
        assert!(seal_olean_capsule(&forged_inputs, &options, PINNED_EPOCH, cap_limits).is_err());

        // Independent checker veto prevents sealing AND verifying even when K1 accepts!
        let mut cap_veto = cap_limits;
        cap_veto
            .check
            .admission
            .checker
            .admission
            .inference
            .max_steps = 0;
        assert!(matches!(
            seal_olean_capsule(&clean_inputs, &options, PINNED_EPOCH, cap_veto),
            Err(CapsuleError::Check(_))
        ));
        assert!(matches!(
            verify_olean_capsule(&sealed.bytes, cap_veto),
            Err(CapsuleError::Check(_))
        ));

        // Standard & CompatBench refused upfront with CapsuleError::UnsupportedPolicy!
        for policy in [
            VerificationPolicy::Standard,
            VerificationPolicy::CompatBench,
        ] {
            let mut pol_cap = cap_limits;
            pol_cap.check = pol_cap.check.with_policy(policy);
            let seal_err = seal_olean_capsule(&clean_inputs, &options, PINNED_EPOCH, pol_cap)
                .expect_err("capsule seal must refuse sampled/non-attestable policy");
            assert_eq!(seal_err, CapsuleError::UnsupportedPolicy { policy });
            assert_eq!(seal_err.disposition(), ("unsupported-policy", false, 1));

            let verify_err = verify_olean_capsule(&sealed.bytes, pol_cap)
                .expect_err("capsule verify must refuse sampled/non-attestable policy");
            assert_eq!(verify_err, CapsuleError::UnsupportedPolicy { policy });
            assert_eq!(verify_err.disposition(), ("unsupported-policy", false, 1));
        }

        // Paranoid halts fail-closed on both seal and verify (never silent approval).
        let mut par_cap = cap_limits;
        par_cap.check = par_cap.check.with_policy(VerificationPolicy::Paranoid);
        assert!(matches!(
            seal_olean_capsule(&clean_inputs, &options, PINNED_EPOCH, par_cap),
            Err(CapsuleError::Check(_))
        ));
        assert!(matches!(
            verify_olean_capsule(&sealed.bytes, par_cap),
            Err(CapsuleError::Check(_))
        ));
    });
}

// ============================================================================
// AT2: Empty councils, missing checker data, Reference oracle vs. independent
//      checker separation, stale witness results, and exhausted budgets —
//      distinguishing Accepted / Rejected / Inconclusive / Unavailable with
//      zero silent release approval
// ============================================================================

#[test]
fn at2_councils_missing_data_stale_witnesses_and_exhausted_budgets_distinguish_dispositions_without_silent_release_approval()
 {
    let ctx = ReceiptBuildContext::from_admission_authority(
        PINNED_EPOCH,
        Mode::Sound,
        ReproducibilityProfile::Standard,
        BuildProfileId::new(1),
    );
    let env_root = ContentRoot::new(hash(Domain::DeclContent, b"at2-env").0);
    let decl_root = ContentRoot::new(hash(Domain::DeclContent, b"at2-decl").0);
    let input_root = ContentRoot::new(hash(Domain::DeclContent, b"at2-input").0);
    let policy_root = ContentRoot::new(hash(Domain::DeclContent, b"at2-policy").0);
    let expected_binding = WitnessBinding {
        epoch: PINNED_EPOCH,
        environment_root: env_root,
        declaration_root: decl_root,
        input_root,
    };

    // Build one valid and one forged declaration evaluated by both K1 and fln-checker.
    let k1_env = Environment::new();
    let valid_decl = Declaration::Thm(valid_prop_identity_theorem("AT2.ok"));
    let forged_decl = Declaration::Thm(forged_prop_identity_theorem("AT2.bad"));
    let k1_ok = kernel_check(&k1_env, &valid_decl, budget());
    let k1_rej = kernel_check(&k1_env, &forged_decl, budget());

    let to_wire_name =
        |name: &Name| match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
            DecodeOutcome::Complete(Ok(w)) => w,
            other => panic!("decode wire name: {other:?}"),
        };
    let to_wire_expr =
        |expr: &Expr| match decode_expr(&expr.to_canonical_bytes(), DecodeBudget::unlimited()) {
            DecodeOutcome::Complete(Ok(w)) => w,
            other => panic!("decode wire expr: {other:?}"),
        };
    let checker_env = match ConstantEnvironment::build(Vec::new(), EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("empty checker env: {other:?}"),
    };
    let to_checker_entry = |thm: &TheoremVal| {
        let name = to_wire_name(&thm.base.name);
        ConstantEntry::new(
            name.clone(),
            ConstantDeclaration::theorem(
                vec![],
                to_wire_expr(&thm.base.type_),
                to_wire_expr(&thm.value),
                vec![name],
            ),
        )
    };
    let valid_entry = to_checker_entry(&valid_prop_identity_theorem("AT2.ok"));
    let forged_entry = to_checker_entry(&forged_prop_identity_theorem("AT2.bad"));
    let checker_ok = checker_admit(&checker_env, &valid_entry, AdmissionBudget::unlimited());
    let checker_rej = checker_admit(&checker_env, &forged_entry, AdmissionBudget::unlimited());

    // 1. Empty council: evaluate_consensus -> NoAuthoritativeEngineSeat (Unavailable);
    //    ConsensusReceiptV1::build -> Err(EmptySeats); empty council never overturns K1 reject.
    let empty_status = evaluate_consensus(ConsensusPolicyV1::Release, &[]);
    assert_eq!(
        empty_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::NoAuthoritativeEngineSeat)
    );
    assert_eq!(
        classify_consensus_status(&empty_status),
        ReceiptDisposition::Unavailable
    );
    let empty_provenance = ReceiptProvenanceV1 {
        epoch: PINNED_EPOCH,
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Standard,
        build_profile: BuildProfileId::new(1),
        environment_root: env_root,
        dependency_roots: vec![],
        input_root,
        declaration_root: decl_root,
        policy_root,
        certificate_digest: None,
        cartridge_manifest_root: None,
    };
    assert!(matches!(
        ConsensusReceiptV1::build(
            empty_provenance.clone(),
            ConsensusPolicyV1::Release,
            vec![],
            ctx.operational.clone(),
        ),
        Err(ReceiptRefusalV1::InvalidStructure { .. })
    ));
    let k1_admit_rejected = kernel_admit(&k1_env, forged_decl.clone(), budget())
        .into_complete()
        .expect("k1 reject completes");
    assert!(matches!(
        convene(&Council::nobody_was_asked(), k1_admit_rejected),
        CouncilOutcome::KernelRejected { .. }
    ));

    // 2. Missing checker data -> Unavailable (NEVER silent release approval!).
    let missing_checker = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_ok,
        None,
        vec![],
    )
    .expect("build missing-checker receipt");
    assert!(matches!(
        missing_checker.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
            seat: ReceiptSeatKindV1::IndependentChecker,
            reason: SeatNoAnswerReasonV1::NotRun,
            ..
        })
    ));
    assert_eq!(
        classify_consensus_status(&missing_checker.consensus_status),
        ReceiptDisposition::Unavailable
    );
    assert!(!receipt_has_independent_implementation(&missing_checker));

    // Sampled Standard CheckedOlean (with checker-skipped declarations) promoted to
    // Release receipt MUST halt Unavailable, never silent release approval!
    let mut many_axioms = Vec::new();
    for idx in 0..48 {
        many_axioms.push(simple_prop_axiom(&format!("AT2Sample.P{idx}")));
    }
    let sample_bytes = encode_olean(&many_axioms, &[], 6);
    let std_checked = Engine::from_environment(Environment::new())
        .check_olean_artifact(
            &sample_bytes,
            &KVMap::new(),
            OleanCheckLimits::new(sample_bytes.len() * 4, budget())
                .with_policy(VerificationPolicy::Standard),
        )
        .expect("standard olean check")
        .into_complete()
        .expect("standard completes");
    assert!(
        std_checked
            .declarations
            .iter()
            .any(|d| !d.is_checker_reviewed()),
        "48 ordinary axioms must leave at least one skipped under 1/16 Standard policy"
    );
    let promoted_release = build_checked_olean_receipt(
        &std_checked,
        VerificationPolicy::Release,
        &ctx,
        input_root,
        vec![],
    )
    .expect("build promoted release receipt");
    assert!(matches!(
        promoted_release.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
            seat: ReceiptSeatKindV1::IndependentChecker,
            reason: SeatNoAnswerReasonV1::NotRun,
            ..
        })
    ));
    assert_eq!(
        classify_consensus_status(&promoted_release.consensus_status),
        ReceiptDisposition::Unavailable
    );

    // 3. Separate ReferenceKernelOracle (lean4checker) from genuine
    //    IndependentImplementation (fln-checker, lean4lean, nanoda, fln-wasm-judge).
    assert_eq!(
        ExternalWitnessKind::Lean4Checker.seat_origin(),
        SeatOrigin::ReferenceKernelOracle
    );
    assert!(!ExternalWitnessKind::Lean4Checker.is_independent_implementation());
    assert_eq!(
        ExternalWitnessKind::Lean4Checker.execution_substrate(),
        ExecutionSubstrate::Native
    );
    for independent in [
        ExternalWitnessKind::Lean4Lean,
        ExternalWitnessKind::Nanoda,
        ExternalWitnessKind::WasmJudge,
    ] {
        assert_eq!(
            independent.seat_origin(),
            SeatOrigin::IndependentImplementation
        );
        assert!(independent.is_independent_implementation());
    }
    assert_eq!(
        ExternalWitnessKind::WasmJudge.execution_substrate(),
        ExecutionSubstrate::Wasm32Wasip1
    );
    assert_eq!(
        ExternalWitnessKind::Nanoda.execution_substrate(),
        ExecutionSubstrate::Native
    );

    // K1 + lean4checker (ReferenceKernelOracle) WITHOUT IndependentChecker MUST
    // halt MissingRequiredSeat(IndependentChecker) -> Unavailable, and
    // receipt_has_independent_implementation MUST be false!
    let k1_seat = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK1,
        engine_id: ENGINE_ID_KERNEL_K1.to_owned(),
        engine_version: 1,
        engine_build_root: ctx.k1_build_root,
        fuel: ctx.k1_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    let lean4checker_seat = ExternalWitnessReport {
        witness: ExternalWitnessKind::Lean4Checker,
        engine_version: 1,
        engine_build_root: engine_build_root_from_authority("ext-lean4checker"),
        fuel: ctx.k1_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        attestation: None,
    }
    .into_seat_evidence();
    assert!(!seat_is_independent_implementation(&lean4checker_seat));
    let ref_only_receipt = ConsensusReceiptV1::build(
        empty_provenance,
        ConsensusPolicyV1::Release,
        vec![k1_seat, lean4checker_seat],
        ctx.operational.clone(),
    )
    .expect("build ref-only receipt");
    assert_eq!(
        ref_only_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
            seat: ReceiptSeatKindV1::IndependentChecker,
        })
    );
    assert_eq!(
        classify_consensus_status(&ref_only_receipt.consensus_status),
        ReceiptDisposition::Unavailable
    );
    assert!(!receipt_has_independent_implementation(&ref_only_receipt));

    // 4. Stale witness results (epoch, environment_root, declaration_root, input_root):
    let mk_bound =
        |witness: ExternalWitnessKind, binding: WitnessBinding| BoundExternalWitnessReport {
            binding,
            report: ExternalWitnessReport {
                witness,
                engine_version: 1,
                engine_build_root: engine_build_root_from_authority(witness.engine_id()),
                fuel: ctx.k1_fuel,
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                },
                replay_trace_root: None,
                attestation: None,
            },
        };
    let stale_cases = [
        (
            "epoch",
            mk_bound(
                ExternalWitnessKind::Nanoda,
                WitnessBinding {
                    epoch: EpochId::new(PINNED_EPOCH.get() + 1),
                    ..expected_binding
                },
            ),
        ),
        (
            "environment_root",
            mk_bound(
                ExternalWitnessKind::Lean4Lean,
                WitnessBinding {
                    environment_root: ContentRoot::new(hash(Domain::DeclContent, b"stale-env").0),
                    ..expected_binding
                },
            ),
        ),
        (
            "declaration_root",
            mk_bound(
                ExternalWitnessKind::WasmJudge,
                WitnessBinding {
                    declaration_root: ContentRoot::new(hash(Domain::DeclContent, b"stale-decl").0),
                    ..expected_binding
                },
            ),
        ),
        (
            "input_root",
            mk_bound(
                ExternalWitnessKind::WasmJudge,
                WitnessBinding {
                    input_root: ContentRoot::new(hash(Domain::DeclContent, b"stale-input").0),
                    ..expected_binding
                },
            ),
        ),
    ];

    let scratch = make_scratch_dir("at2-lanes");
    let agreed_dir = scratch.join("agreed");
    let quarantine_dir = scratch.join("quarantine");
    let tlog_dir = scratch.join("tlog");
    fs::create_dir_all(&agreed_dir).expect("agreed dir");
    fs::create_dir_all(&quarantine_dir).expect("quarantine dir");
    let lanes =
        fln_admission::receipt_bridge::AdmissionPublicationLanes::new(&agreed_dir, &quarantine_dir);
    let mut never_cancel = || false;
    let mut log_store = match TransparencyLogStoreV1::open_and_recover(
        &tlog_dir,
        "fln.issue8.at2.tlog",
        TransparencyStorageLimits::default(),
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok((store, _))) => store,
        other => panic!("open transparency log: {other:?}"),
    };

    for (label, stale_witness) in stale_cases {
        let err = stale_witness
            .verify_binding(&expected_binding)
            .expect_err("stale witness must fail binding verification");
        match label {
            "epoch" => assert!(matches!(err, StaleWitnessError::EpochMismatch { .. })),
            "environment_root" => {
                assert!(matches!(
                    err,
                    StaleWitnessError::EnvironmentRootMismatch { .. }
                ))
            }
            "declaration_root" => {
                assert!(matches!(
                    err,
                    StaleWitnessError::DeclarationRootMismatch { .. }
                ))
            }
            "input_root" => assert!(matches!(err, StaleWitnessError::InputRootMismatch { .. })),
            _ => unreachable!(),
        }

        let seats = collect_bound_external_witness_seats(&expected_binding, vec![stale_witness]);
        let stale_receipt = build_declaration_consensus_receipt(
            VerificationPolicy::Release,
            &ctx,
            env_root,
            decl_root,
            input_root,
            policy_root,
            &k1_ok,
            Some(&checker_ok),
            seats,
        )
        .expect("build stale-witness receipt");
        assert!(
            matches!(
                stale_receipt.consensus_status,
                ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
                    seat: ReceiptSeatKindV1::ExternalWitness,
                    reason: SeatNoAnswerReasonV1::IncompatibleVersion,
                    ..
                })
            ),
            "stale {label} witness must halt consensus as IncompatibleVersion, got {:?}",
            stale_receipt.consensus_status
        );
        assert_eq!(
            classify_consensus_status(&stale_receipt.consensus_status),
            ReceiptDisposition::Unavailable
        );
        let published = publish_and_log_receipt(
            &lanes,
            &format!("stale-{label}.rcpt"),
            &stale_receipt,
            Some(&mut log_store),
            &mut never_cancel,
        )
        .into_complete()
        .expect("publish completes")
        .expect("quarantine publish succeeds");
        assert_eq!(published.lane, PublicationLane::QuarantinedHalt);
        assert!(published.transparency_entry.is_none());
        assert_eq!(
            log_store.log().tree_size(),
            0,
            "stale witness receipt must NEVER enter transparency log"
        );
    }

    // 5. Exhausted budgets -> Inconclusive (strictly distinct from Rejected & Unavailable!).
    let mut zero_k1 = budget();
    zero_k1.steps = 0;
    let k1_exhausted = kernel_check(&k1_env, &valid_decl, zero_k1);
    let k1_exh_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_exhausted,
        Some(&checker_ok),
        vec![],
    )
    .expect("build k1 exhausted receipt");
    assert!(matches!(
        k1_exh_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::ResourceExhausted {
            seat: ReceiptSeatKindV1::KernelK1,
            ..
        })
    ));
    assert_eq!(
        classify_consensus_status(&k1_exh_receipt.consensus_status),
        ReceiptDisposition::Inconclusive
    );

    let mut zero_checker = AdmissionBudget::unlimited();
    zero_checker.inference.max_steps = 0;
    let checker_exhausted = checker_admit(&checker_env, &valid_entry, zero_checker);
    let checker_exh_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_ok,
        Some(&checker_exhausted),
        vec![],
    )
    .expect("build checker exhausted receipt");
    assert!(matches!(
        checker_exh_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::ResourceExhausted {
            seat: ReceiptSeatKindV1::IndependentChecker,
            ..
        })
    ));
    assert_eq!(
        classify_consensus_status(&checker_exh_receipt.consensus_status),
        ReceiptDisposition::Inconclusive
    );

    // 6. Rejection & Disagreement -> Rejected (strictly distinct from Inconclusive & Unavailable!).
    let agreed_rejected = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_rej,
        Some(&checker_rej),
        vec![],
    )
    .expect("build agreed rejected receipt");
    assert!(matches!(
        agreed_rejected.consensus_status,
        ConsensusStatusV1::AgreedRejected { .. }
    ));
    assert_eq!(
        classify_consensus_status(&agreed_rejected.consensus_status),
        ReceiptDisposition::Rejected
    );

    let disagreed_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_ok,
        Some(&checker_rej),
        vec![],
    )
    .expect("build disagreement receipt");
    assert!(matches!(
        disagreed_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(_))
    ));
    assert_eq!(
        classify_consensus_status(&disagreed_receipt.consensus_status),
        ReceiptDisposition::Rejected
    );

    // None of the negative/halted receipts may append to the transparency log!
    for (idx, rcpt) in [
        &k1_exh_receipt,
        &checker_exh_receipt,
        &agreed_rejected,
        &disagreed_receipt,
    ]
    .into_iter()
    .enumerate()
    {
        let pub_res = publish_and_log_receipt(
            &lanes,
            &format!("neg-{idx}.rcpt"),
            rcpt,
            Some(&mut log_store),
            &mut never_cancel,
        )
        .into_complete()
        .expect("neg publish completes")
        .expect("neg publish succeeds");
        assert!(pub_res.transparency_entry.is_none());
    }
    assert_eq!(
        log_store.log().tree_size(),
        0,
        "no rejected, inconclusive, or unavailable receipt may append to transparency log"
    );

    // 7. Positive control: matching WitnessBinding + K1 + fln-checker + independent WasmJudge -> Accepted!
    let fresh_wasm = mk_bound(ExternalWitnessKind::WasmJudge, expected_binding);
    let fresh_seat = fresh_wasm
        .into_checked_seat_evidence(&expected_binding)
        .expect("fresh witness matches binding");
    assert!(seat_is_independent_implementation(&fresh_seat));
    let accepted_receipt = build_declaration_consensus_receipt(
        VerificationPolicy::Release,
        &ctx,
        env_root,
        decl_root,
        input_root,
        policy_root,
        &k1_ok,
        Some(&checker_ok),
        vec![fresh_seat],
    )
    .expect("build accepted receipt");
    assert_eq!(
        accepted_receipt.consensus_status,
        ConsensusStatusV1::AgreedAccepted
    );
    assert_eq!(
        classify_consensus_status(&accepted_receipt.consensus_status),
        ReceiptDisposition::Accepted
    );
    assert!(receipt_has_independent_implementation(&accepted_receipt));
    let logged = publish_and_log_receipt(
        &lanes,
        "accepted.rcpt",
        &accepted_receipt,
        Some(&mut log_store),
        &mut never_cancel,
    )
    .into_complete()
    .expect("accepted publish completes")
    .expect("accepted publish succeeds");
    assert_eq!(logged.lane, PublicationLane::Agreed);
    assert!(logged.transparency_entry.is_some());
    assert_eq!(log_store.log().tree_size(), 1);
}

// ============================================================================
// AT3: Real supported module & corpus lanes with named denominators, explicit
//      independent-implementation identity, and separate native vs. Wasm results
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
struct LaneReport {
    lane: &'static str,
    substrate: ExecutionSubstrate,
    independent_implementation: &'static str,
    seat_origin: SeatOrigin,
    modules_passed: usize,
    modules_total: usize,
    declarations_passed: usize,
    declarations_total: usize,
    checker_reviewed: usize,
    forged_rejected: usize,
    forged_total: usize,
}

#[test]
fn at3_supported_module_lane_records_named_denominators_and_substrate_separation() {
    on_stack(STACK_BYTES, || {
        let options = KVMap::new();
        let mut base_rows = vec![simple_prop_axiom("LaneBase.P")];
        base_rows.extend(unit_inductive_rows("LaneBase"));
        let base_bytes = encode_olean(&base_rows, &[], 10);

        let mid_rows = vec![
            ConstantInfo::Thm(valid_prop_identity_theorem("LaneMid.id")),
            unsafe_prop_id_def("LaneMid.unsafeId", "LaneBase.P", BinderInfo::Default),
        ];
        let mid_bytes = encode_olean(&mid_rows, &["LaneBase"], 11);

        let top_rows = vec![ConstantInfo::Thm(valid_prop_identity_theorem("LaneTop.id"))];
        let top_bytes = encode_olean(&top_rows, &["LaneBase", "LaneMid"], 12);

        let forged_bytes = encode_olean(
            &[ConstantInfo::Thm(forged_prop_identity_theorem(
                "LaneBad.forged",
            ))],
            &["LaneBase"],
            13,
        );

        let (base_n, mid_n, top_n, bad_n) =
            (n("LaneBase"), n("LaneMid"), n("LaneTop"), n("LaneBad"));
        let inputs = [
            OleanModuleInput {
                name: &base_n,
                artifact: &base_bytes,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &mid_n,
                artifact: &mid_bytes,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &top_n,
                artifact: &top_bytes,
                server_artifact: None,
                private_artifact: None,
            },
        ];

        let limits = OleanCheckLimits::new(8 * 1024 * 1024, budget());
        let checked = Engine::from_environment(Environment::new())
            .check_olean_modules(&inputs, &options, limits)
            .expect("supported 3-module closure checks under Release")
            .into_complete()
            .expect("3-module closure completes");

        let decls_total: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
        let decls_reviewed: usize = checked
            .modules
            .iter()
            .flat_map(|m| m.declarations.iter())
            .filter(|d| d.is_checker_reviewed())
            .count();

        let forged_err = Engine::from_environment(Environment::new()).check_olean_modules(
            &[
                inputs[0],
                OleanModuleInput {
                    name: &bad_n,
                    artifact: &forged_bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            &options,
            limits,
        );
        assert!(forged_err.is_err(), "forged module must be rejected");

        let native_report = LaneReport {
            lane: "in-tree-supported-3-module-closure",
            substrate: ExecutionSubstrate::Native,
            independent_implementation: "fln-checker",
            seat_origin: SeatOrigin::IndependentImplementation,
            modules_passed: checked.modules.len(),
            modules_total: inputs.len(),
            declarations_passed: decls_total,
            declarations_total: decls_total,
            checker_reviewed: decls_reviewed,
            forged_rejected: usize::from(forged_err.is_err()),
            forged_total: 1,
        };
        assert_eq!(native_report.modules_passed, 3);
        assert_eq!(native_report.modules_total, 3);
        assert_eq!(native_report.declarations_passed, 7);
        assert_eq!(native_report.checker_reviewed, 7);
        assert_eq!(native_report.forged_rejected, 1);

        // Seal & re-verify the exact same 3-module graph as a reusable `.flnpack` capsule.
        let cap_limits = CapsuleLimits::new(8 * 1024 * 1024, budget());
        let sealed = seal_olean_capsule(&inputs, &options, PINNED_EPOCH, cap_limits)
            .expect("seal 3-module capsule")
            .into_complete()
            .expect("seal completes");
        let verified = verify_olean_capsule(&sealed.bytes, cap_limits)
            .expect("verify 3-module capsule")
            .into_complete()
            .expect("verify completes");
        assert!(matches!(
            verified,
            CapsuleVerification::Semantic(ref report)
                if report.result_logical_root == checked.result_logical_root
                    && report.modules == 3
                    && report.declarations == 7
        ));
    });
}

fn read_optional_bytes(path: &Path) -> Option<Vec<u8>> {
    path.exists()
        .then(|| fs::read(path).expect("read companion file"))
}

fn run_wasm_qualify(
    node_bin: &Path,
    wasm_path: &Path,
    capsule_bytes: &[u8],
) -> (i32, String, String) {
    const RUNNER: &str = r#"
const fs = require('node:fs');
const { WASI } = require('node:wasi');
const wasmPath = process.argv[1];
const wasiArgs = process.argv.slice(2);
const wasi = new WASI({ version: 'preview1', returnOnExit: true, args: ['fln-wasm-judge', ...wasiArgs], env: {}, preopens: {} });
const mod = new WebAssembly.Module(fs.readFileSync(wasmPath));
const inst = new WebAssembly.Instance(mod, wasi.getImportObject());
process.exit(wasi.start(inst));
"#;
    let mut child = Command::new(node_bin)
        .args(["-e", RUNNER])
        .arg(wasm_path)
        .args(["--qualify", "--flnpack"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn node WASI runner");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(capsule_bytes)
        .expect("write capsule bytes to stdin");
    let out = child.wait_with_output().expect("wait for wasm judge");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// Live pinned Lean v4.36.0 stdlib closure lane (60 transitive `Init.*`
/// modules, 100% K1 + `fln-checker` under `VerificationPolicy::Release`).
///
/// Invoke with:
/// `FLN_UPSTREAM_LEAN_BIN=<toolchain>/bin/lean cargo test --release --locked -p fln --test independent_checker_publication_paths -- --ignored --nocapture`
#[test]
#[ignore = "requires pinned Lean v4.36.0 toolchain"]
fn at3_pinned_stdlib_closure_native_release_lane() {
    let lean_bin = PathBuf::from(
        std::env::var("FLN_UPSTREAM_LEAN_BIN")
            .expect("set FLN_UPSTREAM_LEAN_BIN to pinned Lean v4.36.0 binary"),
    );
    let toolchain_bin = lean_bin.parent().expect("lean bin parent").to_path_buf();
    let toolchain_root = toolchain_bin
        .parent()
        .expect("toolchain root")
        .to_path_buf();
    let stdlib_dir = toolchain_root.join("lib").join("lean");

    // Verify exact pinned Lean version first.
    let version_out = Command::new(&lean_bin)
        .arg("--version")
        .output()
        .expect("run lean --version");
    assert!(version_out.status.success());
    let version_str = String::from_utf8_lossy(&version_out.stdout);
    assert!(
        version_str.contains(OLEAN_PIN_COMMIT),
        "expected pinned Lean commit {OLEAN_PIN_COMMIT}, got: {version_str}"
    );

    // ------------------------------------------------------------------------
    // Lane A: Real pinned Lean v4.36.0 stdlib `.olean` transitive closure
    //         rooted at {Init.Prelude, Init.Core, Init.Notation,
    //         Init.BinderNameHint, Init.SizeOfLemmas} (Native Release)
    // ------------------------------------------------------------------------
    let stdlib_roots = [
        "Init.Prelude",
        "Init.Core",
        "Init.Notation",
        "Init.BinderNameHint",
        "Init.SizeOfLemmas",
    ];
    struct LoadedOleanParts {
        public: Vec<u8>,
        server: Option<Vec<u8>>,
        private: Option<Vec<u8>>,
    }

    let mut loaded_map: BTreeMap<Name, LoadedOleanParts> = BTreeMap::new();
    let mut queue: Vec<Name> = stdlib_roots.iter().map(|s| n(s)).collect();
    while let Some(mod_name) = queue.pop() {
        if loaded_map.contains_key(&mod_name) {
            continue;
        }
        let rel = format!("{}.olean", mod_name.to_display_string().replace('.', "/"));
        let base = stdlib_dir.join(&rel);
        let public = fs::read(&base).unwrap_or_else(|e| panic!("read {}: {e}", base.display()));
        let server = read_optional_bytes(&PathBuf::from(format!("{}.server", base.display())));
        let private = read_optional_bytes(&PathBuf::from(format!("{}.private", base.display())));
        let part_bytes = public.len()
            + server.as_ref().map_or(0, Vec::len)
            + private.as_ref().map_or(0, Vec::len);
        let decode_limits =
            OleanCheckLimits::new(part_bytes.saturating_mul(2).max(1024), budget()).decode;
        let decoded = match (server.as_deref(), private.as_deref()) {
            (Some(s), Some(p)) => {
                fln_admission::decode_olean_module_artifacts(&public, s, p, decode_limits)
            }
            _ => decode_olean_artifact(&public, decode_limits),
        }
        .unwrap_or_else(|e| panic!("decode header of {}: {e}", mod_name.to_display_string()));
        for import in decoded.module.imports {
            if !loaded_map.contains_key(&import.module) {
                queue.push(import.module);
            }
        }
        loaded_map.insert(
            mod_name,
            LoadedOleanParts {
                public,
                server,
                private,
            },
        );
    }
    let loaded_stdlib: Vec<(Name, LoadedOleanParts)> = loaded_map.into_iter().collect();
    let stdlib_module_names: Vec<String> = loaded_stdlib
        .iter()
        .map(|(name, _)| name.to_display_string())
        .collect();
    let stdlib_module_count = loaded_stdlib.len();

    let stdlib_report = on_stack(STDLIB_STACK_BYTES, move || {
        let inputs: Vec<OleanModuleInput<'_>> = loaded_stdlib
            .iter()
            .map(|(name, parts)| OleanModuleInput {
                name,
                artifact: parts.public.as_slice(),
                server_artifact: parts.server.as_deref(),
                private_artifact: parts.private.as_deref(),
            })
            .collect();
        let total_bytes: usize = loaded_stdlib
            .iter()
            .map(|(_, parts)| {
                parts.public.len()
                    + parts.server.as_ref().map_or(0, Vec::len)
                    + parts.private.as_ref().map_or(0, Vec::len)
            })
            .sum();
        let mut limits = OleanCheckLimits::new(
            total_bytes.saturating_mul(4).max(64 * 1024 * 1024),
            Budget::for_stack_bytes(16 * 1024 * 1024),
        );
        limits.max_modules = stdlib_module_count.saturating_add(16);
        limits.max_declarations = 200_000;
        let checked = Engine::from_environment(Environment::new())
            .check_olean_modules(&inputs, &KVMap::new(), limits)
            .expect("pinned stdlib closure must check under Release")
            .into_complete()
            .expect("pinned stdlib closure must complete");
        let decls_total: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
        let decls_reviewed: usize = checked
            .modules
            .iter()
            .flat_map(|m| m.declarations.iter())
            .filter(|d| d.is_checker_reviewed())
            .count();
        assert_eq!(checked.modules.len(), stdlib_module_count);
        assert_eq!(decls_reviewed, decls_total);
        assert!(
            decls_total > 1000,
            "real Init stdlib closure must check >1000 declarations"
        );
        LaneReport {
            lane: "pinned-v4.36.0-stdlib-closure",
            substrate: ExecutionSubstrate::Native,
            independent_implementation: "fln-checker",
            seat_origin: SeatOrigin::IndependentImplementation,
            modules_passed: checked.modules.len(),
            modules_total: stdlib_module_count,
            declarations_passed: decls_total,
            declarations_total: decls_total,
            checker_reviewed: decls_reviewed,
            forged_rejected: 0,
            forged_total: 0,
        }
    });
    println!("AT3_LANE_A_MODULES={stdlib_module_names:?}");
    println!("AT3_LANE_A={stdlib_report:?}");
}

/// Live pinned Lean v4.36.0 compiled self-contained corpus lane preserving
/// separate named-denominator results for native (`x86_64`) and offline
/// `wasm32-wasip1` execution, plus live external `nanoda_bin`
/// (`IndependentImplementation`) vs. `leanchecker` (`ReferenceKernelOracle`).
///
/// Invoke with:
/// `FLN_UPSTREAM_LEAN_BIN=<toolchain>/bin/lean FLN_WASM_JUDGE_WASM=<path/to/fln-wasm-judge.wasm> FLN_NODE_BIN=<path/to/node> cargo test --release --locked -p fln --test independent_checker_publication_paths -- --ignored --nocapture`
#[test]
#[ignore = "requires pinned Lean v4.36.0 toolchain, fln-wasm-judge.wasm, and node WASI runtime"]
fn at3_pinned_custom_corpus_native_vs_wasm_and_external_checkers() {
    let lean_bin = PathBuf::from(
        std::env::var("FLN_UPSTREAM_LEAN_BIN")
            .expect("set FLN_UPSTREAM_LEAN_BIN to pinned Lean v4.36.0 binary"),
    );
    let wasm_path = PathBuf::from(
        std::env::var("FLN_WASM_JUDGE_WASM")
            .expect("set FLN_WASM_JUDGE_WASM to built fln-wasm-judge.wasm"),
    );
    let node_bin =
        PathBuf::from(std::env::var("FLN_NODE_BIN").unwrap_or_else(|_| "node".to_owned()));
    let toolchain_bin = lean_bin.parent().expect("lean bin parent").to_path_buf();
    let toolchain_root = toolchain_bin
        .parent()
        .expect("toolchain root")
        .to_path_buf();
    let stdlib_dir = toolchain_root.join("lib").join("lean");

    let work = make_scratch_dir("at3-corpus");
    let custom_sources: [(&str, &str); 3] = [
        (
            "AT3PureBase",
            "prelude\n\
             universe u\n\
             noncomputable def idFn {α : Sort u} (x : α) : α := x\n\
             theorem idProp (P : Prop) (h : P) : P := h\n",
        ),
        (
            "AT3PureDerived",
            "prelude\n\
             import AT3PureBase\n\
             universe u\n\
             noncomputable def composeId {α : Sort u} (x : α) : α := idFn (idFn x)\n\
             theorem chainProp (P : Prop) (h : P) : P := idProp P (idProp P h)\n",
        ),
        (
            "AT3UnitInductive",
            "prelude\n\
             inductive MyUnit : Type where\n\
               | star : MyUnit\n\
             noncomputable def pickStar : MyUnit := MyUnit.star\n",
        ),
    ];

    let mut compiled_oleans: Vec<(Name, Vec<u8>)> = Vec::new();
    for (mod_name, src) in custom_sources {
        let lean_file = work.join(format!("{mod_name}.lean"));
        let olean_file = work.join(format!("{mod_name}.olean"));
        fs::write(&lean_file, src).expect("write lean source");
        let status = Command::new(&lean_bin)
            .current_dir(&work)
            .env(
                "LEAN_PATH",
                format!("{}:{}", work.display(), stdlib_dir.display()),
            )
            .arg("--root")
            .arg(&work)
            .arg("-o")
            .arg(&olean_file)
            .arg(&lean_file)
            .status()
            .expect("compile lean module");
        assert!(status.success(), "pinned lean failed to compile {mod_name}");
        compiled_oleans.push((
            n(mod_name),
            fs::read(&olean_file).expect("read compiled olean"),
        ));
    }

    // Build 3 real valid `.flnpack` capsules from the compiled upstream `.olean`s
    // plus 1 deliberately forged capsule (mutated archive bytes).
    let (valid_capsules, forged_capsule, custom_decl_total) = on_stack(STACK_BYTES, || {
        let cap_limits = CapsuleLimits::new(8 * 1024 * 1024, budget());
        let cap1 = seal_olean_capsule(
            &[OleanModuleInput {
                name: &compiled_oleans[0].0,
                artifact: &compiled_oleans[0].1,
                server_artifact: None,
                private_artifact: None,
            }],
            &KVMap::new(),
            PINNED_EPOCH,
            cap_limits,
        )
        .expect("seal AT3PureBase")
        .into_complete()
        .expect("seal AT3PureBase completes");
        let cap2 = seal_olean_capsule(
            &[
                OleanModuleInput {
                    name: &compiled_oleans[0].0,
                    artifact: &compiled_oleans[0].1,
                    server_artifact: None,
                    private_artifact: None,
                },
                OleanModuleInput {
                    name: &compiled_oleans[1].0,
                    artifact: &compiled_oleans[1].1,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            &KVMap::new(),
            PINNED_EPOCH,
            cap_limits,
        )
        .expect("seal AT3PureBase+AT3PureDerived")
        .into_complete()
        .expect("seal pair completes");
        let cap3 = seal_olean_capsule(
            &[OleanModuleInput {
                name: &compiled_oleans[2].0,
                artifact: &compiled_oleans[2].1,
                server_artifact: None,
                private_artifact: None,
            }],
            &KVMap::new(),
            PINNED_EPOCH,
            cap_limits,
        )
        .expect("seal AT3UnitInductive")
        .into_complete()
        .expect("seal AT3UnitInductive completes");

        let mut forged = cap1.bytes.clone();
        let last = forged.len() - 1;
        forged[last] ^= 0xFF;

        let total_decls =
            cap1.report.declarations + cap2.report.declarations + cap3.report.declarations;
        (vec![cap1, cap2, cap3], forged, total_decls)
    });

    // Separate Native execution lane (`ExecutionSubstrate::Native`):
    let native_lane = on_stack(STACK_BYTES, || {
        let cap_limits = CapsuleLimits::new(8 * 1024 * 1024, budget());
        let mut passed = 0usize;
        let mut decls_ok = 0usize;
        for cap in &valid_capsules {
            let res = verify_olean_capsule(&cap.bytes, cap_limits)
                .expect("native verify capsule")
                .into_complete()
                .expect("native verify completes");
            match res {
                CapsuleVerification::Semantic(rep) => {
                    assert_eq!(rep.result_logical_root, cap.report.result_logical_root);
                    passed += 1;
                    decls_ok += rep.declarations;
                }
                CapsuleVerification::Legacy => panic!("expected semantic verification"),
            }
        }
        let forged_rejected = verify_olean_capsule(&forged_capsule, cap_limits).is_err();
        assert!(forged_rejected, "native must reject mutated capsule");
        LaneReport {
            lane: "pinned-v4.36.0-flnpack-corpus-native",
            substrate: ExecutionSubstrate::Native,
            independent_implementation: "fln-checker (native)",
            seat_origin: SeatOrigin::IndependentImplementation,
            modules_passed: passed,
            modules_total: valid_capsules.len(),
            declarations_passed: decls_ok,
            declarations_total: custom_decl_total,
            checker_reviewed: decls_ok,
            forged_rejected: usize::from(forged_rejected),
            forged_total: 1,
        }
    });

    // Separate Offline Wasm execution lane (`ExecutionSubstrate::Wasm32Wasip1`):
    let mut wasm_passed = 0usize;
    let mut wasm_decls_ok = 0usize;
    for cap in &valid_capsules {
        let (code, stdout, stderr) = run_wasm_qualify(&node_bin, &wasm_path, &cap.bytes);
        assert_eq!(
            code, 0,
            "wasm32-wasip1 fln-wasm-judge must accept valid capsule (stderr: {stderr}, stdout: {stdout})"
        );
        let expected_root = cap.report.result_logical_root.0.to_hex();
        assert!(
            stdout.contains(&expected_root),
            "wasm verdict must bind exact result_logical_root {expected_root}, stdout: {stdout}"
        );
        assert!(
            stdout.contains("\"status\":\"accept\"") && stdout.contains("\"gate_satisfied\":true"),
            "wasm verdict must be accept with gate_satisfied=true, stdout: {stdout}"
        );
        wasm_passed += 1;
        wasm_decls_ok += cap.report.declarations;
    }
    let (forged_code, forged_stdout, _forged_stderr) =
        run_wasm_qualify(&node_bin, &wasm_path, &forged_capsule);
    assert_eq!(
        forged_code, 1,
        "wasm32-wasip1 fln-wasm-judge must exit 1 (reject) on mutated capsule, stdout: {forged_stdout}"
    );
    assert!(
        forged_stdout.contains("\"status\":\"reject\"")
            && forged_stdout.contains("\"gate_satisfied\":false"),
        "wasm32-wasip1 fln-wasm-judge must report status=reject & gate_satisfied=false, stdout: {forged_stdout}"
    );
    let wasm_lane = LaneReport {
        lane: "pinned-v4.36.0-flnpack-corpus-wasm32-wasip1",
        substrate: ExecutionSubstrate::Wasm32Wasip1,
        independent_implementation: "fln-wasm-judge (fln-checker on wasm32-wasip1)",
        seat_origin: SeatOrigin::IndependentImplementation,
        modules_passed: wasm_passed,
        modules_total: valid_capsules.len(),
        declarations_passed: wasm_decls_ok,
        declarations_total: custom_decl_total,
        checker_reviewed: wasm_decls_ok,
        forged_rejected: usize::from(forged_code != 0),
        forged_total: 1,
    };

    // Preserve separate results AND verify 100% parity between Native and Wasm!
    assert_ne!(native_lane.substrate, wasm_lane.substrate);
    assert_eq!(native_lane.modules_passed, wasm_lane.modules_passed);
    assert_eq!(
        native_lane.declarations_passed,
        wasm_lane.declarations_passed
    );
    assert_eq!(native_lane.forged_rejected, wasm_lane.forged_rejected);
    println!("AT3_LANE_B_NATIVE={native_lane:?}");
    println!("AT3_LANE_B_WASM={wasm_lane:?}");

    // External checkers on compiled `.olean`s: separate ReferenceKernelOracle
    // (`leanchecker`) from third-party IndependentImplementation (`nanoda_bin`).
    let path_env = format!(
        "{}:{}",
        toolchain_bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let lean_path_env = format!("{}:{}", work.display(), stdlib_dir.display());

    let leanchecker_bin = toolchain_bin.join("leanchecker");
    let mut ref_oracle_passed = 0usize;
    if leanchecker_bin.exists() {
        for (mod_name, _) in custom_sources {
            let status = Command::new(&leanchecker_bin)
                .env("PATH", &path_env)
                .env("LEAN_PATH", &lean_path_env)
                .arg(mod_name)
                .status()
                .expect("run leanchecker");
            assert!(
                status.success(),
                "leanchecker (ReferenceKernelOracle) failed on {mod_name}"
            );
            ref_oracle_passed += 1;
        }
    }
    println!(
        "AT3_EXTERNAL_REFERENCE_ORACLE=leanchecker origin={:?} passed={}/{}",
        ExternalWitnessKind::Lean4Checker.seat_origin(),
        ref_oracle_passed,
        custom_sources.len()
    );

    let leanexport_bin = toolchain_bin.join("leanexport");
    let nanoda_bin = toolchain_bin.join("nanoda_bin");
    let mut nanoda_passed = 0usize;
    if leanexport_bin.exists() && nanoda_bin.exists() {
        let nanoda_cfg = work.join("nanoda_cfg.json");
        fs::write(
            &nanoda_cfg,
            r#"{"use_stdin":true,"permitted_axioms":[],"unpermitted_axiom_hard_error":true,"nat_extension":false,"string_extension":false,"print_success_message":false}"#,
        )
        .expect("write nanoda config");
        for (mod_name, _) in custom_sources {
            let exported = Command::new(&leanexport_bin)
                .env("PATH", &path_env)
                .env("LEAN_PATH", &lean_path_env)
                .arg(mod_name)
                .output()
                .expect("run leanexport");
            assert!(
                exported.status.success(),
                "leanexport failed on {mod_name}: {}",
                String::from_utf8_lossy(&exported.stderr)
            );
            let mut child = Command::new(&nanoda_bin)
                .arg(&nanoda_cfg)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn nanoda_bin");
            child
                .stdin
                .as_mut()
                .expect("nanoda stdin")
                .write_all(&exported.stdout)
                .expect("write export stream to nanoda_bin");
            let nanoda_out = child.wait_with_output().expect("wait nanoda_bin");
            assert!(
                nanoda_out.status.success(),
                "nanoda_bin (IndependentImplementation) failed on {mod_name}: {}",
                String::from_utf8_lossy(&nanoda_out.stderr)
            );
            nanoda_passed += 1;
        }
    }
    println!(
        "AT3_EXTERNAL_INDEPENDENT=nanoda_bin origin={:?} passed={}/{}",
        ExternalWitnessKind::Nanoda.seat_origin(),
        nanoda_passed,
        custom_sources.len()
    );
}
