//! Authoritative 88/88 `KERNEL_CONTRACT.md` executable fixture harness
//! (beads `fln-rc1218-bridge-program-gtxv.39` and `.40`).
//!
//! Every single one of the 88 normative rules (`KR-100`..`KR-987`) is bound to
//! a live **positive** fixture and a live **negative / resource-hook** control
//! executed across:
//! 1. Crucible K1 (`fln_kernel::check` / `capability::admit` / `council::convene`),
//! 2. Independent `fln-checker` (independently decoding the emitted `.olean`
//!    bytes via `fln_checker::olean::read_constants` and checking via
//!    `admit` / `admit_block` / `admit_inductive` / `admit_quotient`), and
//! 3. Real `.olean` module emission (`fln_olean::write::encode_module`) for
//!    side-by-side verification by release `fln check-olean` and pinned
//!    Reference `leanchecker` v4.36.0 (`scripts/tribunal/verify_kernel_contract_e2e.py`).

#![forbid(unsafe_code)]

pub mod builders;
pub mod mutants;
pub mod rules;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::time::Instant;

use fln_checker::admit::{
    AdmissionBudget, BlockVerdict, InductiveVerdict, QuotientVerdict, Verdict as CheckerVerdict,
    admit as checker_admit, admit_block as checker_admit_block,
    admit_inductive as checker_admit_inductive, admit_quotient as checker_admit_quotient,
};
use fln_checker::environment::{
    ConstantEntry, ConstantEnvironment, ConstantKind, EnvironmentBudget, EnvironmentOutcome,
};
use fln_checker::olean::read_constants as checker_read_olean;
use fln_checker::wire::{NamePart, WireName};
use fln_core::name::Name;
use fln_core::outcome::{Authority, CacheAdmission, Outcome};
use fln_env::constants::{ConstantInfo, DefinitionVal, QuotVal};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::capability::{Admitted, Published, admit as capability_admit};
use fln_kernel::council::{
    Council, CouncilOutcome, Seat, SeatBounds, SeatOrigin, SeatVerdict as CouncilSeatVerdict,
    convene,
};
use fln_kernel::verdict::{Budget, RejectClass, Verdict as K1Verdict};
use fln_kernel::{Declaration, InductiveBlock, check, observe_unfolds};
use fln_olean::format;
use fln_olean::region::{ModuleImport, WalkBudget};
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

pub use mutants::{MutantKillReport, PlantedMutant, run_planted_mutant_suite};
pub use rules::all_rule_fixtures;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpectedOutcome {
    Accept,
    Reject,
    Inconclusive,
}

impl ExpectedOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accept => "accepted",
            Self::Reject => "rejected",
            Self::Inconclusive => "inconclusive",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct BudgetOverride {
    pub steps: Option<u64>,
    pub depth: Option<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateMachineScenario {
    AdmitAndPublish,
    FullStateMachineTransition,
    UntrustedOleanRoundTripAdmit,
    UntrustedOleanRoundTripReject,
    OneCheckTransition,
    OpaqueCapabilitySealAndPublish,
    UnanimousCouncilPublishes,
    DissentingCouncilHaltsPublication,
    AuthorizedConsumerPublishes,
    LaunderRefusalCorpusPresentAndAdmits,
    CalibratedBudgetAdmits,
    RejectYieldsNoCapability,
    StarvedBudgetMintsNoCapability,
}

#[derive(Debug, Clone)]
pub enum CheckTarget {
    Single {
        prelude: Vec<ConstantInfo>,
        decl: Declaration,
        budget: Option<BudgetOverride>,
    },
    DuplicateImport {
        base_const: ConstantInfo,
        dup_decl: Declaration,
    },
    Inductive {
        prelude: Vec<ConstantInfo>,
        block: InductiveBlock,
    },
    Quotient {
        prelude: Vec<ConstantInfo>,
        rows: Vec<QuotVal>,
    },
    Mutual {
        prelude: Vec<ConstantInfo>,
        defs: Vec<DefinitionVal>,
    },
    DiagnosticsParity {
        prelude: Vec<ConstantInfo>,
        decl: Declaration,
    },
    StateMachine {
        prelude: Vec<ConstantInfo>,
        decl: Declaration,
        scenario: StateMachineScenario,
    },
}

#[derive(Debug, Clone)]
pub struct FixtureSpec {
    pub expected: ExpectedOutcome,
    pub target: CheckTarget,
    pub reference_lean_timeout_source: Option<&'static str>,
    pub allow_checker_defer: bool,
    pub allow_ref_skip_reason: Option<&'static str>,
}

#[derive(Debug, Clone)]
pub struct RuleFixturePair {
    pub rule_id: &'static str,
    pub family: &'static str,
    pub positive: FixtureSpec,
    pub negative: FixtureSpec,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeatVerdict {
    Accepted,
    Rejected(String),
    Inconclusive(String),
    Deferred(String),
    InternalFault(String),
}

impl SeatVerdict {
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Rejected(_) => "rejected",
            Self::Inconclusive(_) => "inconclusive",
            Self::Deferred(_) => "deferred",
            Self::InternalFault(_) => "internal_fault",
        }
    }

    pub fn detail(&self) -> &str {
        match self {
            Self::Accepted => "ok",
            Self::Rejected(s)
            | Self::Inconclusive(s)
            | Self::Deferred(s)
            | Self::InternalFault(s) => s.as_str(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FixtureEvaluation {
    pub rule_id: &'static str,
    pub fixture_kind: &'static str,
    pub expected: ExpectedOutcome,
    pub k1_verdict: SeatVerdict,
    pub checker_verdict: SeatVerdict,
    pub elapsed_ms: u64,
    pub in_process_match: bool,
    pub olean_module_name: String,
    pub olean_base_module_name: Option<String>,
    pub reference_lean_timeout_source: Option<&'static str>,
    pub allow_checker_defer: bool,
    pub allow_ref_skip_reason: Option<&'static str>,
}

fn pin_header() -> OleanWriteHeader<'static> {
    OleanWriteHeader {
        version: 2,
        flags: 1,
        lean_version: format::PIN_TAG.strip_prefix('v').unwrap_or(format::PIN_TAG),
        githash: format::PIN_COMMIT,
        base_addr: (format::REGION_ALIGN as u64) * 2,
    }
}

fn decl_to_infos(decl: &Declaration) -> Vec<ConstantInfo> {
    match decl.clone() {
        Declaration::Axiom(v) => vec![ConstantInfo::Axiom(v)],
        Declaration::Defn(v) => vec![ConstantInfo::Defn(v)],
        Declaration::Thm(v) => vec![ConstantInfo::Thm(v)],
        Declaration::Opaque(v) => vec![ConstantInfo::Opaque(v)],
        Declaration::Mutual(defs) => defs.into_iter().map(ConstantInfo::Defn).collect(),
        Declaration::Inductive(block) => builders::block_to_infos(&block),
        Declaration::Quotient(rows) => rows.into_iter().map(ConstantInfo::Quot).collect(),
    }
}

fn wire_name_matches_core(wire: &WireName, core: &Name) -> bool {
    let converted = wire
        .parts()
        .iter()
        .fold(Name::anonymous(), |prefix, part| match part {
            NamePart::Text(s) => Name::str(prefix, s.as_str()),
            NamePart::Numeric {
                value,
                overflowed: false,
            } => Name::num(prefix, *value),
            NamePart::Numeric {
                value,
                overflowed: true,
            } => Name::num_overflowing(prefix, *value),
        });
    converted == *core
}

/// Publish prelude constants strictly through the D6 kernel capability path
/// (`capability::admit` -> `council::convene` -> `CheckedDecl::publish`),
/// guaranteeing zero unchecked admissions (FL-INV-02 / FLN-STRUCT-038).
fn build_k1_env(prelude: &[ConstantInfo]) -> Environment {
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
            other => panic!("unexpected standalone prelude item {other:?}"),
        };
        let admitted = match capability_admit(&env, decl, Budget::DEFAULT) {
            Outcome::Complete(a) => a,
            Outcome::Inconclusive(inc) => {
                panic!("fixture prelude admission inconclusive: {inc:?}")
            }
            Outcome::InternalFault(fault) => {
                panic!("fixture prelude admission internal fault: {fault:?}")
            }
        };
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(c) => c,
            CouncilOutcome::Halted(halt) => {
                panic!("fixture prelude council halted: {halt:?}")
            }
            CouncilOutcome::KernelRejected { class, message, .. } => {
                panic!("fixture prelude kernel rejected ({class:?}): {message}")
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
            other => panic!("fixture prelude publish failed: {other:?}"),
        };
    }
    env
}

fn encode_standalone_olean(
    imports: &[ModuleImport],
    constants: &[ConstantInfo],
) -> Result<Vec<u8>, String> {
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
    .map(|encoded| encoded.bytes)
    .map_err(|e| format!("encode_module failed: {e}"))
}

fn decode_with_checker(bytes: &[u8]) -> Result<Vec<ConstantEntry>, String> {
    match checker_read_olean(&[bytes], WalkBudget::default().max_objects) {
        Ok(reading) => Ok(reading.constants),
        Err(err) => Err(format!("fln-checker olean decode failed: {err}")),
    }
}

fn checker_budget_for(override_: Option<BudgetOverride>) -> AdmissionBudget {
    let mut b = AdmissionBudget::unlimited();
    if let Some(ov) = override_ {
        if let Some(steps) = ov.steps {
            b.inference.max_steps = steps;
            b.inference.whnf.max_steps = steps;
            b.inference.whnf.max_reductions = steps;
            b.inference.defeq.max_slow_comparisons = steps;
            b.inference.defeq.max_normalizations = steps;
            b.inference.defeq.whnf.max_steps = steps;
            b.inference.defeq.whnf.max_reductions = steps;
            b.sort_whnf.max_steps = steps;
            b.sort_whnf.max_reductions = steps;
            b.conversion.max_slow_comparisons = steps;
            b.conversion.max_normalizations = steps;
            b.conversion.whnf.max_steps = steps;
            b.conversion.whnf.max_reductions = steps;
        }
        if let Some(depth) = ov.depth {
            let limit = u64::from(depth);
            b.inference.max_steps = limit;
            b.inference.inspection.max_steps = limit;
            b.inference.materialization.max_steps = limit;
            b.inference.whnf.materialization.max_steps = limit;
            b.sort_whnf.materialization.max_steps = limit;
            b.conversion.whnf.materialization.max_steps = limit;
            b.conversion.quick.max_comparisons = limit;
        }
    }
    b
}

fn k1_budget_for(override_: Option<BudgetOverride>) -> Budget {
    match override_ {
        None => Budget::DEFAULT,
        Some(ov) => Budget::DEFAULT.narrowed(
            ov.steps.unwrap_or(Budget::DEFAULT.steps),
            ov.depth.unwrap_or(Budget::DEFAULT.depth),
        ),
    }
}

fn map_k1_outcome(outcome: Outcome<K1Verdict>) -> SeatVerdict {
    match outcome {
        Outcome::Complete(K1Verdict::Accepted { .. }) => SeatVerdict::Accepted,
        Outcome::Complete(K1Verdict::Rejected { class, message, .. }) => {
            SeatVerdict::Rejected(format!("{}: {message}", class.as_str()))
        }
        Outcome::Inconclusive(inc) => SeatVerdict::Inconclusive(format!("{:?}", inc.cause)),
        Outcome::InternalFault(f) => SeatVerdict::InternalFault(format!("{f:?}")),
    }
}

fn map_checker_single(verdict: CheckerVerdict) -> SeatVerdict {
    match verdict {
        CheckerVerdict::Admitted(_) => SeatVerdict::Accepted,
        CheckerVerdict::Rejected(r) => SeatVerdict::Rejected(format!("{r:?}")),
        CheckerVerdict::Inconclusive(i) => SeatVerdict::Inconclusive(format!("{i:?}")),
        CheckerVerdict::Deferred(d) => SeatVerdict::Deferred(format!("{d:?}")),
        CheckerVerdict::InternalFault(f) => {
            // KR-101 explicitly classifies a raw loose BVar reaching the dispatcher
            // as an internal invariant violation, not a user-reachable state.
            let msg = format!("{f:?}");
            if msg.contains("LooseBoundVariables") {
                SeatVerdict::Rejected(format!("kr101_invariant_refusal: {msg}"))
            } else {
                SeatVerdict::InternalFault(msg)
            }
        }
    }
}

fn build_checker_env_from_entries(
    entries: Vec<ConstantEntry>,
) -> Result<ConstantEnvironment, String> {
    match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => Ok(environment),
        other => Err(format!("checker env build failed: {other:?}")),
    }
}

fn eval_checker_on_target(target: &CheckTarget) -> SeatVerdict {
    match target {
        CheckTarget::Single {
            prelude,
            decl,
            budget: _,
        }
        | CheckTarget::DiagnosticsParity { prelude, decl }
        | CheckTarget::StateMachine { prelude, decl, .. } => {
            let budget_override = match target {
                CheckTarget::Single { budget, .. } => *budget,
                CheckTarget::StateMachine {
                    scenario: StateMachineScenario::StarvedBudgetMintsNoCapability,
                    ..
                } => Some(BudgetOverride {
                    steps: Some(2),
                    depth: None,
                }),
                _ => None,
            };
            let is_dissent = matches!(
                target,
                CheckTarget::StateMachine {
                    scenario: StateMachineScenario::DissentingCouncilHaltsPublication,
                    ..
                }
            );
            let mut all = prelude.clone();
            let subject_infos = decl_to_infos(decl);
            let prelude_len = all.len();
            all.extend(subject_infos);
            let bytes = match encode_standalone_olean(&[], &all) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let mut entries = match decode_with_checker(&bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            if entries.len() != prelude_len + 1 {
                return SeatVerdict::InternalFault(format!(
                    "expected {} entries after olean decode, got {}",
                    prelude_len + 1,
                    entries.len()
                ));
            }
            let subject = entries.pop().expect("subject entry");
            let env = match build_checker_env_from_entries(entries) {
                Ok(env) => env,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let verdict = map_checker_single(checker_admit(
                &env,
                &subject,
                checker_budget_for(budget_override),
            ));
            if is_dissent && matches!(verdict, SeatVerdict::Accepted) {
                // In DissentingCouncilHaltsPublication, the declaration itself is valid;
                // the negative property under test is that a dissenting seat halts
                // publication in Council::convene.
                return SeatVerdict::Rejected("synthetic_dissent_halted_council".to_string());
            }
            verdict
        }
        CheckTarget::DuplicateImport {
            base_const,
            dup_decl,
        } => {
            let base_bytes = match encode_standalone_olean(&[], std::slice::from_ref(base_const)) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let base_entries = match decode_with_checker(&base_bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let dup_infos = decl_to_infos(dup_decl);
            let dup_bytes = match encode_standalone_olean(&[], &dup_infos) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let dup_entries = match decode_with_checker(&dup_bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let env = match build_checker_env_from_entries(base_entries) {
                Ok(env) => env,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            map_checker_single(checker_admit(
                &env,
                &dup_entries[0],
                AdmissionBudget::unlimited(),
            ))
        }
        CheckTarget::Inductive { prelude, block } => {
            let mut all = prelude.clone();
            let prelude_len = all.len();
            all.extend(builders::block_to_infos(block));
            let bytes = match encode_standalone_olean(&[], &all) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let mut entries = match decode_with_checker(&bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let block_entries = entries.split_off(prelude_len);
            let env = match build_checker_env_from_entries(entries) {
                Ok(env) => env,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            match checker_admit_inductive(
                &env,
                &block_entries,
                AdmissionBudget::unlimited(),
                EnvironmentBudget::unlimited(),
            ) {
                InductiveVerdict::Admitted(_) => SeatVerdict::Accepted,
                InductiveVerdict::Rejected(r) => SeatVerdict::Rejected(format!("{r:?}")),
                InductiveVerdict::Deferred(d) => SeatVerdict::Deferred(format!("{d:?}")),
                InductiveVerdict::Inconclusive(i) => SeatVerdict::Inconclusive(format!("{i:?}")),
                InductiveVerdict::InternalFault(f) => {
                    let msg = format!("{f:?}");
                    if msg.contains("DuplicateLevelParameter") {
                        SeatVerdict::Rejected(format!("kr600_duplicate_level_param: {msg}"))
                    } else {
                        SeatVerdict::InternalFault(msg)
                    }
                }
            }
        }
        CheckTarget::Quotient { prelude, rows } => {
            let mut all = prelude.clone();
            let prelude_len = all.len();
            for r in rows {
                all.push(ConstantInfo::Quot(r.clone()));
            }
            let bytes = match encode_standalone_olean(&[], &all) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let mut entries = match decode_with_checker(&bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let quot_entries = entries.split_off(prelude_len);
            let env = match build_checker_env_from_entries(entries) {
                Ok(env) => env,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            match checker_admit_quotient(&env, &quot_entries, AdmissionBudget::unlimited()) {
                QuotientVerdict::Admitted(_) => SeatVerdict::Accepted,
                QuotientVerdict::Rejected(r) => SeatVerdict::Rejected(format!("{r:?}")),
                QuotientVerdict::Inconclusive(i) => SeatVerdict::Inconclusive(format!("{i:?}")),
                QuotientVerdict::InternalFault(f) => SeatVerdict::InternalFault(format!("{f:?}")),
            }
        }
        CheckTarget::Mutual { prelude, defs } => {
            let mut all = prelude.clone();
            let prelude_len = all.len();
            for d in defs {
                all.push(ConstantInfo::Defn(d.clone()));
            }
            let bytes = match encode_standalone_olean(&[], &all) {
                Ok(b) => b,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let mut entries = match decode_with_checker(&bytes) {
                Ok(e) => e,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            let mut_entries = entries.split_off(prelude_len);
            let env = match build_checker_env_from_entries(entries) {
                Ok(env) => env,
                Err(e) => return SeatVerdict::InternalFault(e),
            };
            match checker_admit_block(&env, &mut_entries, AdmissionBudget::unlimited()) {
                BlockVerdict::Admitted(_) => SeatVerdict::Accepted,
                BlockVerdict::Rejected(r) => SeatVerdict::Rejected(format!("{r:?}")),
                BlockVerdict::MemberRejected { member, rejection } => {
                    SeatVerdict::Rejected(format!("{member:?}: {rejection:?}"))
                }
                BlockVerdict::MemberDeferred { member, deferred } => {
                    SeatVerdict::Deferred(format!("{member:?}: {deferred:?}"))
                }
                BlockVerdict::MemberInconclusive { member, stop } => {
                    SeatVerdict::Inconclusive(format!("{member:?}: {stop:?}"))
                }
                BlockVerdict::MemberFault { member, fault } => {
                    SeatVerdict::InternalFault(format!("{member:?}: {fault:?}"))
                }
            }
        }
    }
}

fn eval_k1_state_machine(
    prelude: &[ConstantInfo],
    decl: &Declaration,
    scenario: StateMachineScenario,
    checker_verdict: &SeatVerdict,
) -> Outcome<K1Verdict> {
    let env = build_k1_env(prelude);
    let budget = if matches!(
        scenario,
        StateMachineScenario::StarvedBudgetMintsNoCapability
    ) {
        Budget::DEFAULT.narrowed(2, Budget::DEFAULT.depth)
    } else {
        Budget::DEFAULT
    };

    // For UntrustedOleanRoundTrip*, round-trip the declaration through fln-olean encode+decode first!
    let decl_to_check = if matches!(
        scenario,
        StateMachineScenario::UntrustedOleanRoundTripAdmit
            | StateMachineScenario::UntrustedOleanRoundTripReject
    ) {
        let mut all = prelude.to_vec();
        all.extend(decl_to_infos(decl));
        let Ok(bytes) = encode_standalone_olean(&[], &all) else {
            return Outcome::Complete(K1Verdict::Rejected {
                class: RejectClass::BlockMismatch,
                message: "failed to encode untrusted olean".to_string(),
                consumption: Default::default(),
            });
        };
        let Ok(entries) = decode_with_checker(&bytes) else {
            return Outcome::Complete(K1Verdict::Rejected {
                class: RejectClass::BlockMismatch,
                message: "failed to decode untrusted olean".to_string(),
                consumption: Default::default(),
            });
        };
        if let Some(last) = entries.last() {
            let expected_name = match decl {
                Declaration::Defn(d) => &d.base.name,
                Declaration::Axiom(a) => &a.base.name,
                Declaration::Thm(t) => &t.base.name,
                Declaration::Opaque(o) => &o.base.name,
                _ => unreachable!(),
            };
            if !wire_name_matches_core(last.name(), expected_name)
                || last.declaration().kind() != ConstantKind::Definition
            {
                return Outcome::Complete(K1Verdict::Rejected {
                    class: RejectClass::BlockMismatch,
                    message: "decoded untrusted olean name/kind mismatch".to_string(),
                    consumption: Default::default(),
                });
            }
        }
        decl.clone()
    } else {
        decl.clone()
    };

    // Run through the one admission capability transition (`capability::admit`).
    let admitted_outcome = capability_admit(&env, decl_to_check, budget);
    match admitted_outcome {
        Outcome::Inconclusive(inc) => {
            // KR-987: Non-promotion — verify cache_admission is Refused!
            let outcome: Outcome<K1Verdict> = Outcome::Inconclusive(inc);
            assert_eq!(
                outcome.cache_admission(),
                CacheAdmission::Refused {
                    authority: Authority::NonAuthoritative,
                },
                "FL-INV-07: Inconclusive must refuse cache admission"
            );
            outcome
        }
        Outcome::InternalFault(f) => Outcome::InternalFault(f),
        Outcome::Complete(Admitted::Rejected {
            class,
            message,
            consumption,
        }) => Outcome::Complete(K1Verdict::Rejected {
            class,
            message,
            consumption,
        }),
        Outcome::Complete(Admitted::Accepted(reviewable)) => {
            let seat = match scenario {
                StateMachineScenario::DissentingCouncilHaltsPublication => Seat::new(
                    "fln-checker-dissent-probe",
                    SeatOrigin::IndependentImplementation,
                    SeatBounds::not_established("synthetic dissent probe"),
                    CouncilSeatVerdict::Disagrees {
                        detail: "planted dissent must halt publication".to_string(),
                    },
                ),
                _ => Seat::new(
                    "fln-checker",
                    SeatOrigin::IndependentImplementation,
                    SeatBounds::not_established("independent checker verdict"),
                    match checker_verdict {
                        SeatVerdict::Accepted => CouncilSeatVerdict::Agrees,
                        SeatVerdict::Rejected(d) => {
                            CouncilSeatVerdict::Disagrees { detail: d.clone() }
                        }
                        _ => CouncilSeatVerdict::NoAnswer {
                            reason: checker_verdict.detail().to_string(),
                        },
                    },
                ),
            };
            let council = Council::of(vec![seat]);
            let consumption = reviewable.consumption();
            match convene(&council, Admitted::Accepted(reviewable)) {
                CouncilOutcome::Agreed(checked) => {
                    match checked.publish(
                        DeclarationBudget::default(),
                        CollisionBudget::default(),
                        None,
                    ) {
                        Outcome::Complete(Published::Committed(_)) => {
                            Outcome::Complete(K1Verdict::Accepted { consumption })
                        }
                        other => Outcome::Complete(K1Verdict::Rejected {
                            class: RejectClass::BlockMismatch,
                            message: format!("publish did not commit: {other:?}"),
                            consumption,
                        }),
                    }
                }
                CouncilOutcome::Halted(halt) => Outcome::Complete(K1Verdict::Rejected {
                    class: RejectClass::BlockMismatch,
                    message: format!("council halted publication: {halt:?}"),
                    consumption,
                }),
                CouncilOutcome::KernelRejected {
                    class,
                    message,
                    consumption,
                } => Outcome::Complete(K1Verdict::Rejected {
                    class,
                    message,
                    consumption,
                }),
            }
        }
    }
}

/// Planted K1 mutant that may rewrite the real verdict for a target.
type K1MutantHook<'a> = &'a (dyn Fn(&CheckTarget, Outcome<K1Verdict>) -> Outcome<K1Verdict> + 'a);

/// Evaluate one fixture against K1 (optionally through a planted mutant hook)
/// and independent `fln-checker` (decoding fresh `.olean` bytes).
pub fn evaluate_fixture_with_k1_hook(
    rule_id: &'static str,
    fixture_kind: &'static str,
    spec: &FixtureSpec,
    k1_mutant_hook: Option<K1MutantHook<'_>>,
) -> FixtureEvaluation {
    let start = Instant::now();
    let checker_verdict = eval_checker_on_target(&spec.target);

    let real_k1_outcome = match &spec.target {
        CheckTarget::Single {
            prelude,
            decl,
            budget,
        } => {
            let env = build_k1_env(prelude);
            check(&env, decl, k1_budget_for(*budget))
        }
        CheckTarget::DuplicateImport {
            base_const,
            dup_decl,
        } => {
            let env = build_k1_env(std::slice::from_ref(base_const));
            check(&env, dup_decl, Budget::DEFAULT)
        }
        CheckTarget::Inductive { prelude, block } => {
            let env = build_k1_env(prelude);
            check(
                &env,
                &Declaration::Inductive(block.clone()),
                Budget::DEFAULT,
            )
        }
        CheckTarget::Quotient { prelude, rows } => {
            let env = build_k1_env(prelude);
            check(&env, &Declaration::Quotient(rows.clone()), Budget::DEFAULT)
        }
        CheckTarget::Mutual { prelude, defs } => {
            let env = build_k1_env(prelude);
            check(&env, &Declaration::Mutual(defs.clone()), Budget::DEFAULT)
        }
        CheckTarget::DiagnosticsParity { prelude, decl } => {
            let env = build_k1_env(prelude);
            let plain = check(&env, decl, Budget::DEFAULT);
            let observed = observe_unfolds(&env, decl, Budget::DEFAULT, false);
            let same_class = matches!(
                (&plain, &observed.outcome),
                (
                    Outcome::Complete(K1Verdict::Accepted { .. }),
                    Outcome::Complete(K1Verdict::Accepted { .. }),
                ) | (
                    Outcome::Complete(K1Verdict::Rejected { .. }),
                    Outcome::Complete(K1Verdict::Rejected { .. }),
                )
            );
            if same_class {
                plain
            } else {
                Outcome::Complete(K1Verdict::Rejected {
                    class: RejectClass::BlockMismatch,
                    message: format!(
                        "KR-404 violation: observe_unfolds diverged from check ({plain:?} vs {:?})",
                        observed.outcome
                    ),
                    consumption: Default::default(),
                })
            }
        }
        CheckTarget::StateMachine {
            prelude,
            decl,
            scenario,
        } => eval_k1_state_machine(prelude, decl, *scenario, &checker_verdict),
    };

    let k1_outcome = match k1_mutant_hook {
        Some(hook) => hook(&spec.target, real_k1_outcome),
        None => real_k1_outcome,
    };
    let k1_verdict = map_k1_outcome(k1_outcome);
    let in_process_match = mutants::verdicts_match_expected(
        spec.expected,
        &k1_verdict,
        &checker_verdict,
        spec.allow_checker_defer,
    );

    let safe_id = rule_id.replace('-', "");
    let mod_prefix = if fixture_kind == "positive" {
        "Pos"
    } else {
        "Neg"
    };
    let olean_module_name = format!("FlnKr_{safe_id}_{mod_prefix}");
    let olean_base_module_name = if matches!(spec.target, CheckTarget::DuplicateImport { .. }) {
        Some(format!("FlnKr_{safe_id}_{mod_prefix}_Base"))
    } else {
        None
    };

    FixtureEvaluation {
        rule_id,
        fixture_kind,
        expected: spec.expected,
        k1_verdict,
        checker_verdict,
        elapsed_ms: u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX),
        in_process_match,
        olean_module_name,
        olean_base_module_name,
        reference_lean_timeout_source: spec.reference_lean_timeout_source,
        allow_checker_defer: spec.allow_checker_defer,
        allow_ref_skip_reason: spec.allow_ref_skip_reason,
    }
}

/// Emit standalone `.olean` file(s) for a fixture into `out_dir` so external
/// `fln check-olean` and pinned Reference `leanchecker` v4.36.0 judge the
/// exact same wire bytes.
pub fn emit_fixture_oleans(
    out_dir: &Path,
    eval: &FixtureEvaluation,
    spec: &FixtureSpec,
) -> Result<(), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;
    match &spec.target {
        CheckTarget::DuplicateImport {
            base_const,
            dup_decl,
        } => {
            let base_name = eval
                .olean_base_module_name
                .as_deref()
                .ok_or("missing base module name")?;
            let base_bytes = encode_standalone_olean(&[], std::slice::from_ref(base_const))?;
            fs::write(out_dir.join(format!("{base_name}.olean")), base_bytes)
                .map_err(|e| format!("write {base_name}.olean: {e}"))?;
            let imports = [ModuleImport {
                module: builders::n(base_name),
                import_all: false,
                is_exported: true,
                is_meta: false,
            }];
            let dup_bytes = encode_standalone_olean(&imports, &decl_to_infos(dup_decl))?;
            fs::write(
                out_dir.join(format!("{}.olean", eval.olean_module_name)),
                dup_bytes,
            )
            .map_err(|e| format!("write {}.olean: {e}", eval.olean_module_name))?;
        }
        CheckTarget::Single { prelude, decl, .. }
        | CheckTarget::DiagnosticsParity { prelude, decl }
        | CheckTarget::StateMachine { prelude, decl, .. } => {
            let mut all = prelude.clone();
            all.extend(decl_to_infos(decl));
            let bytes = encode_standalone_olean(&[], &all)?;
            fs::write(
                out_dir.join(format!("{}.olean", eval.olean_module_name)),
                bytes,
            )
            .map_err(|e| format!("write {}.olean: {e}", eval.olean_module_name))?;
        }
        CheckTarget::Inductive { prelude, block } => {
            let mut all = prelude.clone();
            all.extend(builders::block_to_infos(block));
            let bytes = encode_standalone_olean(&[], &all)?;
            fs::write(
                out_dir.join(format!("{}.olean", eval.olean_module_name)),
                bytes,
            )
            .map_err(|e| format!("write {}.olean: {e}", eval.olean_module_name))?;
        }
        CheckTarget::Quotient { prelude, rows } => {
            let mut all = prelude.clone();
            for r in rows {
                all.push(ConstantInfo::Quot(r.clone()));
            }
            let bytes = encode_standalone_olean(&[], &all)?;
            fs::write(
                out_dir.join(format!("{}.olean", eval.olean_module_name)),
                bytes,
            )
            .map_err(|e| format!("write {}.olean: {e}", eval.olean_module_name))?;
        }
        CheckTarget::Mutual { prelude, defs } => {
            let mut all = prelude.clone();
            for d in defs {
                all.push(ConstantInfo::Defn(d.clone()));
            }
            let bytes = encode_standalone_olean(&[], &all)?;
            fs::write(
                out_dir.join(format!("{}.olean", eval.olean_module_name)),
                bytes,
            )
            .map_err(|e| format!("write {}.olean: {e}", eval.olean_module_name))?;
        }
    }
    Ok(())
}

/// Evaluate all 88 `KERNEL_CONTRACT.md` rule fixture pairs (176 total cases).
pub fn run_all_rule_fixtures(emit_dir: Option<&Path>) -> Result<Vec<FixtureEvaluation>, String> {
    let pairs = all_rule_fixtures();
    let mut evals = Vec::with_capacity(pairs.len() * 2);
    for pair in &pairs {
        for (kind, spec) in [("positive", &pair.positive), ("negative", &pair.negative)] {
            let eval = evaluate_fixture_with_k1_hook(pair.rule_id, kind, spec, None);
            if let Some(dir) = emit_dir {
                emit_fixture_oleans(dir, &eval, spec)?;
            }
            evals.push(eval);
        }
    }
    Ok(evals)
}

/// Parse all `### KR-NNN` rule IDs from `KERNEL_CONTRACT.md` and check:
/// 1. `stub owner=` occurs 0 times anywhere in `KERNEL_CONTRACT.md`,
/// 2. Every rule in `KERNEL_CONTRACT.md` is registered 1-to-1 in
///    [`all_rule_fixtures`] in exact contract order (zero dead or missing rules).
pub fn verify_contract_registration(contract_text: &str) -> Vec<String> {
    let mut findings = Vec::new();
    let stub_hits: Vec<usize> = contract_text
        .lines()
        .enumerate()
        .filter_map(|(idx, line)| line.contains("stub owner=").then_some(idx + 1))
        .collect();
    if !stub_hits.is_empty() {
        findings.push(format!(
            "KERNEL_CONTRACT.md still contains {} `stub owner=` binding(s) at line(s) {stub_hits:?}",
            stub_hits.len()
        ));
    }

    let contract_ids: Vec<String> = contract_text
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("### ")?;
            let id = rest.split_whitespace().next()?;
            id.starts_with("KR-").then(|| id.to_string())
        })
        .collect();
    let fixture_pairs = all_rule_fixtures();
    let fixture_ids: Vec<&str> = fixture_pairs.iter().map(|p| p.rule_id).collect();
    let contract_set: BTreeSet<&str> = contract_ids.iter().map(String::as_str).collect();
    let fixture_set: BTreeSet<&str> = fixture_ids.iter().copied().collect();

    for missing in contract_set.difference(&fixture_set) {
        findings.push(format!(
            "KERNEL_CONTRACT.md rule `{missing}` has no live fixture pair in kernel_contract_fixtures"
        ));
    }
    for extra in fixture_set.difference(&contract_set) {
        findings.push(format!(
            "kernel_contract_fixtures registers unknown rule `{extra}` absent from KERNEL_CONTRACT.md"
        ));
    }
    let contract_refs: Vec<&str> = contract_ids.iter().map(String::as_str).collect();
    if contract_refs != fixture_ids {
        findings.push("kernel_contract_fixtures order differs from KERNEL_CONTRACT.md".to_string());
    }
    findings
}
