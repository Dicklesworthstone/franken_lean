//! Independently consumable offline proof-capsule judge (FrankenOS §26.9 / issue #7).
//!
//! This module defines the bounded offline consumer contract separately from
//! FrankenLean's broader compiler, elaborator, tactic, Lake, VM, and FFI
//! toolchain claims. Given only in-memory bytes of a sealed `.flnpack` capsule
//! or standalone `.olean` part chain, it:
//!
//! 1. Declares and enforces explicit supported input schema/format versions
//!    (`fln.canon.cartridge-archive/1`, `fln.canon.cartridge-manifest/1`,
//!    `fln.capsule.olean-replay/1`, `.olean` framing versions `2`/`3`, and the
//!    pinned Lean epoch/tag/commit).
//! 2. Enforces explicit work limits across payload bytes, memory units,
//!    declarations, inference/planning steps, reduction steps, and monotonic
//!    wall-clock time or external cancellation. Exhaustion yields
//!    [`JudgmentStatus::Inconclusive`] and can **never** satisfy a gate
//!    (FL-INV-07).
//! 3. Verifies archive integrity, dependency closure, module-companion
//!    consistency, and (by default for `.flnpack`) independently recomputes the
//!    exact `Domain::DeclContent` / `Domain::LogicalRoot` roots directly from
//!    `fln-checker`'s own `.olean` reading — never trusting a producer label.
//! 4. Independently typechecks every declaration through `fln-checker`,
//!    enforces an explicit permitted-axiom allowlist and safety policy
//!    (`unsafe` / `partial`), and checks any caller-supplied statement-identity
//!    expectations.
//! 5. Cryptographically binds every verdict (`Accept` / `Reject` / `Unsupported`
//!    / `Inconclusive`) to both artifact identity and statement identity.
//!
//! Requires zero filesystem, network, or fallback compiler access.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::time::{Duration, Instant};

use fln_checker::admit::{
    AdmissionBudget, AdmissionStop, BlockVerdict, InductiveStop, InductiveVerdict, QuotientVerdict,
    Verdict as CheckerVerdict, admit_block_with, admit_inductive_with, admit_quotient_with,
    admit_with,
};
use fln_checker::defeq::{DefEqLimit, DefEqStop, QuickDefEqStop};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety,
    DefinitionSafety, EnvironmentBudget, EnvironmentLimit, EnvironmentOutcome, EnvironmentStop,
    QuotientKind, ReducibilityHint,
};
use fln_checker::infer::{InferenceLimit, InferenceStop};
use fln_checker::olean::{OleanReadError, OleanReader, OleanReading};
use fln_checker::term::{TermLimit, TermStop};
use fln_checker::whnf::{WhnfLimit, WhnfStop};
use fln_checker::wire::{
    BinderStyle, ExprNode, LevelId, LevelNode, MetadataValue, NamePart, WireExpr, WireName,
};
use fln_core::mode::{EpochId, Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_hash::canon::{
    CanonHasher, CanonReader, CanonWriter, Canonical, DecodeBudget, SCHEMA_CARTRIDGE_ARCHIVE,
    SCHEMA_CARTRIDGE_MANIFEST,
};
use fln_hash::cartridge::{
    CartridgeArchiveV1, CartridgeDecodeBudgetsV1, CartridgeObjectIdV1, CartridgeObjectKindV1,
    CartridgeRefusalV1, CartridgeTransportStateV1, ObjectPortabilityV1, ObjectRequirementV1,
};
use fln_hash::domain::{Digest, Domain, DomainHasher, hash as hash_domain};
use fln_hash::root::{LogicalRoot, LogicalRootBuilder};

use crate::browse::DeclarationKind;
use crate::declaration_plan::{PlanError, UnitKind, plan_declarations};
use crate::{
    PIN_COMMIT, PIN_TAG, PINNED_EPOCH, SCHEMA_OLEAN_CAPSULE, agrees_with_private, ct_eq_32,
    hex_bytes, import_repeats, object_starts_with, push_json_str, wire_name_to_core,
};

/// Canonical schema of the qualified offline proof-capsule consumer judgment.
pub const SCHEMA_OFFLINE_CAPSULE_JUDGMENT: &str = "fln.offline-capsule-judgment/1";

/// Supported `fln.canon.cartridge-archive` schema version.
pub const SUPPORTED_CARTRIDGE_ARCHIVE_VERSION: u16 = SCHEMA_CARTRIDGE_ARCHIVE.version;

/// Supported `fln.canon.cartridge-manifest` schema version.
pub const SUPPORTED_CARTRIDGE_MANIFEST_VERSION: u16 = SCHEMA_CARTRIDGE_MANIFEST.version;

/// Supported `fln.capsule.olean-replay` semantic profile schema version.
pub const SUPPORTED_SEMANTIC_PROFILE_VERSION: u16 = SCHEMA_OLEAN_CAPSULE.version;

/// Supported `.olean` binary framing versions accepted by the pinned loader and
/// `fln-checker`'s independent reader.
pub const SUPPORTED_OLEAN_VERSIONS: [u8; 2] = [2, 3];

/// Explicit scope statement kept separate from full Lean toolchain claims.
pub const CONSUMER_SCOPE_STATEMENT: &str = "bounded offline kernel-language proof-capsule checker (fln-checker independent olean replay); excludes elaborator, tactics, Lake, compiler/VM/FFI, and full Lean toolchain claims";

/// Explicit inventory of input formats, versions, and toolchain pin accepted by
/// this offline consumer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SupportedInputVersions {
    pub cartridge_archive_schema: &'static str,
    pub cartridge_archive_version: u16,
    pub cartridge_manifest_schema: &'static str,
    pub cartridge_manifest_version: u16,
    pub semantic_profile_schema: &'static str,
    pub semantic_profile_version: u16,
    pub olean_versions: [u8; 2],
    pub lean_epoch: EpochId,
    pub lean_pin_tag: &'static str,
    pub lean_pin_commit: &'static str,
    pub mode: &'static str,
    pub reproducibility_profile: &'static str,
}

impl SupportedInputVersions {
    /// The exact versions qualified by this build.
    pub const fn current() -> Self {
        Self {
            cartridge_archive_schema: SCHEMA_CARTRIDGE_ARCHIVE.name,
            cartridge_archive_version: SUPPORTED_CARTRIDGE_ARCHIVE_VERSION,
            cartridge_manifest_schema: SCHEMA_CARTRIDGE_MANIFEST.name,
            cartridge_manifest_version: SUPPORTED_CARTRIDGE_MANIFEST_VERSION,
            semantic_profile_schema: SCHEMA_OLEAN_CAPSULE.name,
            semantic_profile_version: SUPPORTED_SEMANTIC_PROFILE_VERSION,
            olean_versions: SUPPORTED_OLEAN_VERSIONS,
            lean_epoch: PINNED_EPOCH,
            lean_pin_tag: PIN_TAG,
            lean_pin_commit: PIN_COMMIT,
            mode: "sound",
            reproducibility_profile: "standard",
        }
    }
}

/// Explicit permitted-axiom and declaration-safety policy.
///
/// Defaults to fail-closed (`AxiomPolicy::pure()`): zero axioms, no `unsafe`
/// declarations, and no `partial` definitions are admitted unless explicitly
/// enabled by the caller.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AxiomPolicy {
    pub permitted_axioms: BTreeSet<Name>,
    pub allow_unsafe: bool,
    pub allow_partial: bool,
}

impl AxiomPolicy {
    /// Permit zero axioms and forbid `unsafe` and `partial` declarations.
    pub fn pure() -> Self {
        Self::default()
    }

    /// Permit Lean's three standard classical foundation axioms (`propext`,
    /// `Quot.sound`, `Classical.choice`) while forbidding `sorryAx`,
    /// `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, `unsafe`, and
    /// `partial` declarations.
    pub fn standard_lean() -> Self {
        let mut permitted_axioms = BTreeSet::new();
        permitted_axioms.insert(Name::from_components(["propext"]));
        permitted_axioms.insert(Name::from_components(["Quot", "sound"]));
        permitted_axioms.insert(Name::from_components(["Classical", "choice"]));
        Self {
            permitted_axioms,
            allow_unsafe: false,
            allow_partial: false,
        }
    }

    /// Construct a policy permitting exactly the named axioms.
    pub fn with_permitted<I>(axioms: I) -> Self
    where
        I: IntoIterator<Item = Name>,
    {
        Self {
            permitted_axioms: axioms.into_iter().collect(),
            allow_unsafe: false,
            allow_partial: false,
        }
    }

    /// Add one permitted axiom name.
    pub fn allow_axiom(mut self, axiom: Name) -> Self {
        self.permitted_axioms.insert(axiom);
        self
    }

    /// Control whether `unsafe` declarations are permitted.
    pub const fn with_allow_unsafe(mut self, allow: bool) -> Self {
        self.allow_unsafe = allow;
        self
    }

    /// Control whether `partial` definitions are permitted.
    pub const fn with_allow_partial(mut self, allow: bool) -> Self {
        self.allow_partial = allow;
        self
    }
}

/// Explicit resource and work ceilings for the offline consumer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConsumerBudget {
    /// Maximum total declarations admitted across the capsule.
    pub max_declarations: u32,
    /// Maximum raw, expanded, or presented capsule/artifact payload bytes.
    pub max_payload_bytes: u64,
    /// Explicit memory ceiling bounding decoded buffers, `.olean` object count,
    /// checker environment storage, and term/defeq materialization units.
    pub max_memory_bytes: u64,
    /// Maximum planning, repeat-comparison, inference, and defeq comparison steps.
    pub max_steps: u64,
    /// Maximum WHNF reductions, defeq normalizations, and Nat/String reduction steps.
    pub max_reductions: u64,
    /// Optional monotonic wall-clock time ceiling in milliseconds. When `None`,
    /// the consumer performs no clock calls (zero WASI `clock_time_get` dependency).
    pub max_time_ms: Option<u64>,
}

impl Default for ConsumerBudget {
    fn default() -> Self {
        Self {
            max_declarations: 100_000,
            max_payload_bytes: 64 * 1024 * 1024,
            max_memory_bytes: 256 * 1024 * 1024,
            max_steps: 100_000_000,
            max_reductions: 50_000_000,
            max_time_ms: None,
        }
    }
}

/// Statement-identity assertion required by a consumer gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementExpectation {
    pub name: Name,
    pub expected_kind: Option<DeclarationKind>,
    pub expected_statement_digest: Option<Digest>,
}

impl StatementExpectation {
    /// Require that `name` exists in the verified closure.
    pub fn named(name: Name) -> Self {
        Self {
            name,
            expected_kind: None,
            expected_statement_digest: None,
        }
    }

    /// Require exact statement-identity digest match.
    pub const fn with_statement_digest(mut self, digest: Digest) -> Self {
        self.expected_statement_digest = Some(digest);
        self
    }

    /// Require exact declaration kind match.
    pub const fn with_kind(mut self, kind: DeclarationKind) -> Self {
        self.expected_kind = Some(kind);
        self
    }
}

/// Complete offline consumer policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsumerPolicy {
    pub axioms: AxiomPolicy,
    pub budget: ConsumerBudget,
    /// For `.flnpack` capsules, require independently recomputed `LogicalRoot`s
    /// to match the archive manifest `environment_root`, the semantic profile
    /// `base_root`/`result_root`, and every module row's `base_root`/`result_root`.
    pub require_verified_roots: bool,
    /// Optional target statement identities that must be present and match.
    pub required_statements: Vec<StatementExpectation>,
}

impl Default for ConsumerPolicy {
    fn default() -> Self {
        Self::strict_pure()
    }
}

impl ConsumerPolicy {
    /// Fail-closed default: zero axioms, no `unsafe`/`partial`, strict root
    /// verification, default budgets.
    pub fn strict_pure() -> Self {
        Self {
            axioms: AxiomPolicy::pure(),
            budget: ConsumerBudget::default(),
            require_verified_roots: true,
            required_statements: Vec::new(),
        }
    }

    /// Standard Lean math axioms (`propext`, `Quot.sound`, `Classical.choice`),
    /// strict root verification, no `unsafe`/`partial`, default budgets.
    pub fn standard_lean() -> Self {
        Self {
            axioms: AxiomPolicy::standard_lean(),
            budget: ConsumerBudget::default(),
            require_verified_roots: true,
            required_statements: Vec::new(),
        }
    }

    /// Domain-separated semantic policy digest (`Domain::OptionsSet`).
    ///
    /// Deliberately excludes resource budgets (`FL-INV-07`: resource limits are
    /// run bounds, never semantic policy).
    pub fn policy_digest(&self) -> Digest {
        let mut writer = CanonWriter::new();
        writer.str("fln.offline-capsule-policy/1");
        writer.bool(self.axioms.allow_unsafe);
        writer.bool(self.axioms.allow_partial);
        writer.bool(self.require_verified_roots);
        writer.u64(self.axioms.permitted_axioms.len() as u64);
        for axiom in &self.axioms.permitted_axioms {
            axiom.write_body(&mut writer);
        }
        let mut sorted_reqs = self.required_statements.clone();
        sorted_reqs.sort_by(|a, b| {
            a.name
                .cmp(&b.name)
                .then_with(|| a.expected_kind.cmp(&b.expected_kind))
                .then_with(|| {
                    a.expected_statement_digest
                        .cmp(&b.expected_statement_digest)
                })
        });
        writer.u64(sorted_reqs.len() as u64);
        for req in &sorted_reqs {
            req.name.write_body(&mut writer);
            match req.expected_kind {
                Some(kind) => {
                    writer.bool(true);
                    writer.str(kind.as_str());
                }
                None => writer.bool(false),
            }
            match req.expected_statement_digest {
                Some(digest) => {
                    writer.bool(true);
                    writer.digest(&digest);
                }
                None => writer.bool(false),
            }
        }
        hash_domain(Domain::OptionsSet, &writer.into_bytes())
    }
}

/// Strict 4-class offline consumer verdict taxonomy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JudgmentStatus {
    /// Every format, integrity, closure, root, typechecking, axiom, safety, and
    /// statement-identity obligation passed within budget.
    Accept,
    /// Authoritative semantic, structural/cryptographic, closure, root, axiom,
    /// safety, or statement-identity rejection.
    Reject,
    /// Explicit non-acceptance for an unsupported archive/manifest/profile/`.olean`
    /// version, toolchain pin, mode, legacy-only archive, or checker support limit.
    Unsupported,
    /// Non-authoritative resource exhaustion, cancellation, or internal fault
    /// (FL-INV-07: never `Accept`, never `Reject`, never satisfies a gate).
    Inconclusive,
}

impl JudgmentStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accept => "accept",
            Self::Reject => "reject",
            Self::Unsupported => "unsupported",
            Self::Inconclusive => "inconclusive",
        }
    }

    pub const fn satisfies_gate(self) -> bool {
        matches!(self, Self::Accept)
    }

    pub const fn is_authoritative(self) -> bool {
        matches!(self, Self::Accept | Self::Reject)
    }

    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Accept => 0,
            Self::Reject => 1,
            Self::Unsupported => 2,
            Self::Inconclusive => 3,
        }
    }
}

/// Specific rejection reason for [`JudgmentStatus::Reject`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RejectClass {
    ArtifactIntegrity,
    DependencyIntegrity,
    RootMismatch,
    DependencyClosure,
    KernelRejection { declaration: Name },
    DisallowedAxiom { axioms: Vec<Name> },
    DisallowedSafety { declaration: Name },
    StatementMismatch { declaration: Name },
    MalformedInput,
}

impl RejectClass {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::ArtifactIntegrity => "artifact-integrity",
            Self::DependencyIntegrity => "dependency-integrity",
            Self::RootMismatch => "root-mismatch",
            Self::DependencyClosure => "dependency-closure",
            Self::KernelRejection { .. } => "kernel-rejection",
            Self::DisallowedAxiom { .. } => "disallowed-axiom",
            Self::DisallowedSafety { .. } => "disallowed-safety",
            Self::StatementMismatch { .. } => "statement-mismatch",
            Self::MalformedInput => "malformed-input",
        }
    }
}

/// Specific unsupported reason for [`JudgmentStatus::Unsupported`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedClass {
    ArchiveVersion { seen: u16 },
    ManifestVersion { seen: u16 },
    ProfileVersion { seen: u16 },
    OleanVersion { seen: u8 },
    ToolchainPin,
    ModeOrProfile,
    LegacyIntegrityOnly,
    CheckerUnsupported { declaration: Name },
}

impl UnsupportedClass {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::ArchiveVersion { .. } => "archive-version",
            Self::ManifestVersion { .. } => "manifest-version",
            Self::ProfileVersion { .. } => "profile-version",
            Self::OleanVersion { .. } => "olean-version",
            Self::ToolchainPin => "toolchain-pin",
            Self::ModeOrProfile => "mode-or-profile",
            Self::LegacyIntegrityOnly => "legacy-integrity-only",
            Self::CheckerUnsupported { .. } => "checker-unsupported",
        }
    }
}

/// Specific budget/stop class for [`JudgmentStatus::Inconclusive`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BudgetKind {
    Time,
    Memory,
    Reduction,
    Steps,
    Declarations,
    InternalFault,
}

impl BudgetKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Time => "time",
            Self::Memory => "memory",
            Self::Reduction => "reduction",
            Self::Steps => "steps",
            Self::Declarations => "declarations",
            Self::InternalFault => "internal-fault",
        }
    }
}

/// Cryptographic binding to the judged input artifact and its recomputed roots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArtifactBinding {
    pub input_format: &'static str,
    pub artifact_digest: Digest,
    pub artifact_bytes: u64,
    pub archive_digest: Option<Digest>,
    pub manifest_root: Option<Digest>,
    pub receipt_object_id: Option<Digest>,
    pub declared_base_root: Option<Digest>,
    pub declared_result_root: Option<Digest>,
    pub recomputed_base_root: Option<Digest>,
    pub recomputed_result_root: Option<Digest>,
    pub dependency_closure_digest: Option<Digest>,
}

/// Verified module-level dependency and digest binding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleBinding {
    pub name: Name,
    pub imports: Vec<Name>,
    pub public_object_id: Digest,
    pub server_object_id: Option<Digest>,
    pub private_object_id: Option<Digest>,
    pub declaration_count: u64,
    pub recomputed_base_root: Digest,
    pub recomputed_result_root: Digest,
}

/// Verified statement-level cryptographic identity and transitive axiom cone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementBinding {
    pub name: Name,
    pub module: Option<Name>,
    pub kind: DeclarationKind,
    pub is_unsafe: bool,
    pub level_params: Vec<Name>,
    pub statement_digest: Digest,
    pub reading_digest: Digest,
    pub decl_content_digest: Digest,
    pub effective_axioms: Vec<Name>,
}

/// Explicit gate decision derived from an [`OfflineJudgment`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateDecision {
    pub passed: bool,
    pub status: JudgmentStatus,
    pub reason: String,
    pub verdict_binding_digest: Digest,
}

/// Complete, self-describing, cryptographically bound offline capsule judgment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfflineJudgment {
    pub schema: &'static str,
    pub scope: &'static str,
    pub supported_versions: SupportedInputVersions,
    pub status: JudgmentStatus,
    pub policy_digest: Digest,
    pub budget: ConsumerBudget,
    pub artifact: ArtifactBinding,
    pub verdict_binding_digest: Digest,
    pub declarations_verified: u32,
    pub effective_axioms: Vec<Name>,
    pub modules: Vec<ModuleBinding>,
    pub statements: Vec<StatementBinding>,
    pub rejection: Option<RejectClass>,
    pub unsupported: Option<UnsupportedClass>,
    pub budget_exhausted: Option<BudgetKind>,
    pub detail: String,
}

impl OfflineJudgment {
    /// Returns `true` strictly for [`JudgmentStatus::Accept`]. `Reject`,
    /// `Unsupported`, and `Inconclusive` NEVER satisfy a gate (FL-INV-07).
    pub const fn satisfies_gate(&self) -> bool {
        self.status.satisfies_gate()
    }

    pub const fn is_authoritative(&self) -> bool {
        self.status.is_authoritative()
    }

    pub const fn exit_code(&self) -> u8 {
        self.status.exit_code()
    }

    /// Look up one verified statement binding by exact Lean [`Name`].
    pub fn statement(&self, name: &Name) -> Option<&StatementBinding> {
        self.statements.iter().find(|s| &s.name == name)
    }

    /// Evaluate whether this judgment satisfies a formal acceptance gate.
    pub fn evaluate_gate(&self) -> GateDecision {
        GateDecision {
            passed: self.satisfies_gate(),
            status: self.status,
            reason: self.detail.clone(),
            verdict_binding_digest: self.verdict_binding_digest,
        }
    }

    /// Deterministic, zero-dependency JSON rendering under
    /// [`SCHEMA_OFFLINE_CAPSULE_JUDGMENT`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(1024);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, self.schema);
        out.push_str(",\"scope\":");
        push_json_str(&mut out, self.scope);
        out.push_str(",\"status\":");
        push_json_str(&mut out, self.status.as_str());
        let _ = write!(
            out,
            ",\"gate_satisfied\":{},\"authoritative\":{},\"declarations_verified\":{}",
            self.satisfies_gate(),
            self.is_authoritative(),
            self.declarations_verified
        );
        out.push_str(",\"verdict_binding_digest\":");
        push_json_str(&mut out, &hex_bytes(&self.verdict_binding_digest.0));
        out.push_str(",\"policy_digest\":");
        push_json_str(&mut out, &hex_bytes(&self.policy_digest.0));

        // Supported input versions
        out.push_str(",\"supported_versions\":{\"cartridge_archive_schema\":");
        push_json_str(&mut out, self.supported_versions.cartridge_archive_schema);
        let _ = write!(
            out,
            ",\"cartridge_archive_version\":{},\"cartridge_manifest_schema\":",
            self.supported_versions.cartridge_archive_version
        );
        push_json_str(&mut out, self.supported_versions.cartridge_manifest_schema);
        let _ = write!(
            out,
            ",\"cartridge_manifest_version\":{},\"semantic_profile_schema\":",
            self.supported_versions.cartridge_manifest_version
        );
        push_json_str(&mut out, self.supported_versions.semantic_profile_schema);
        let _ = write!(
            out,
            ",\"semantic_profile_version\":{},\"olean_versions\":[{},{}],\"lean_epoch\":{},\"lean_pin_tag\":",
            self.supported_versions.semantic_profile_version,
            self.supported_versions.olean_versions[0],
            self.supported_versions.olean_versions[1],
            self.supported_versions.lean_epoch.get()
        );
        push_json_str(&mut out, self.supported_versions.lean_pin_tag);
        out.push_str(",\"lean_pin_commit\":");
        push_json_str(&mut out, self.supported_versions.lean_pin_commit);
        out.push_str(",\"mode\":");
        push_json_str(&mut out, self.supported_versions.mode);
        out.push_str(",\"reproducibility_profile\":");
        push_json_str(&mut out, self.supported_versions.reproducibility_profile);
        out.push('}');

        // Budgets
        let _ = write!(
            out,
            ",\"budget\":{{\"max_declarations\":{},\"max_payload_bytes\":{},\"max_memory_bytes\":{},\"max_steps\":{},\"max_reductions\":{},\"max_time_ms\":",
            self.budget.max_declarations,
            self.budget.max_payload_bytes,
            self.budget.max_memory_bytes,
            self.budget.max_steps,
            self.budget.max_reductions,
        );
        match self.budget.max_time_ms {
            Some(ms) => {
                let _ = write!(out, "{ms}}}");
            }
            None => out.push_str("null}"),
        }

        // Artifact binding
        out.push_str(",\"artifact\":{\"input_format\":");
        push_json_str(&mut out, self.artifact.input_format);
        out.push_str(",\"artifact_digest\":");
        push_json_str(&mut out, &hex_bytes(&self.artifact.artifact_digest.0));
        let _ = write!(out, ",\"artifact_bytes\":{}", self.artifact.artifact_bytes);
        push_opt_digest(&mut out, "archive_digest", self.artifact.archive_digest);
        push_opt_digest(&mut out, "manifest_root", self.artifact.manifest_root);
        push_opt_digest(
            &mut out,
            "receipt_object_id",
            self.artifact.receipt_object_id,
        );
        push_opt_digest(
            &mut out,
            "declared_base_root",
            self.artifact.declared_base_root,
        );
        push_opt_digest(
            &mut out,
            "declared_result_root",
            self.artifact.declared_result_root,
        );
        push_opt_digest(
            &mut out,
            "recomputed_base_root",
            self.artifact.recomputed_base_root,
        );
        push_opt_digest(
            &mut out,
            "recomputed_result_root",
            self.artifact.recomputed_result_root,
        );
        push_opt_digest(
            &mut out,
            "dependency_closure_digest",
            self.artifact.dependency_closure_digest,
        );
        out.push('}');

        // Effective axioms
        out.push_str(",\"effective_axioms\":[");
        for (i, ax) in self.effective_axioms.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_json_str(&mut out, &ax.to_display_string());
        }
        out.push(']');

        // Modules
        out.push_str(",\"modules\":[");
        for (i, m) in self.modules.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &m.name.to_display_string());
            out.push_str(",\"imports\":[");
            for (j, imp) in m.imports.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &imp.to_display_string());
            }
            out.push_str("],\"public_object_id\":");
            push_json_str(&mut out, &hex_bytes(&m.public_object_id.0));
            push_opt_digest(&mut out, "server_object_id", m.server_object_id);
            push_opt_digest(&mut out, "private_object_id", m.private_object_id);
            let _ = write!(
                out,
                ",\"declaration_count\":{},\"recomputed_base_root\":",
                m.declaration_count
            );
            push_json_str(&mut out, &hex_bytes(&m.recomputed_base_root.0));
            out.push_str(",\"recomputed_result_root\":");
            push_json_str(&mut out, &hex_bytes(&m.recomputed_result_root.0));
            out.push('}');
        }
        out.push(']');

        // Statements
        out.push_str(",\"statements\":[");
        for (i, s) in self.statements.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &s.name.to_display_string());
            out.push_str(",\"module\":");
            match &s.module {
                Some(m) => push_json_str(&mut out, &m.to_display_string()),
                None => out.push_str("null"),
            }
            out.push_str(",\"kind\":");
            push_json_str(&mut out, s.kind.as_str());
            let _ = write!(out, ",\"is_unsafe\":{},\"level_params\":[", s.is_unsafe);
            for (j, lp) in s.level_params.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &lp.to_display_string());
            }
            out.push_str("],\"statement_digest\":");
            push_json_str(&mut out, &hex_bytes(&s.statement_digest.0));
            out.push_str(",\"reading_digest\":");
            push_json_str(&mut out, &hex_bytes(&s.reading_digest.0));
            out.push_str(",\"decl_content_digest\":");
            push_json_str(&mut out, &hex_bytes(&s.decl_content_digest.0));
            out.push_str(",\"effective_axioms\":[");
            for (j, ax) in s.effective_axioms.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &ax.to_display_string());
            }
            out.push_str("]}");
        }
        out.push(']');

        // Status-specific classification
        if let Some(ref rejection) = self.rejection {
            out.push_str(",\"rejection_class\":");
            push_json_str(&mut out, rejection.as_str());
            match rejection {
                RejectClass::KernelRejection { declaration }
                | RejectClass::DisallowedSafety { declaration }
                | RejectClass::StatementMismatch { declaration } => {
                    out.push_str(",\"declaration\":");
                    push_json_str(&mut out, &declaration.to_display_string());
                }
                RejectClass::DisallowedAxiom { axioms } => {
                    out.push_str(",\"disallowed_axioms\":[");
                    for (i, ax) in axioms.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_json_str(&mut out, &ax.to_display_string());
                    }
                    out.push(']');
                }
                RejectClass::ArtifactIntegrity
                | RejectClass::DependencyIntegrity
                | RejectClass::RootMismatch
                | RejectClass::DependencyClosure
                | RejectClass::MalformedInput => {}
            }
        }
        if let Some(ref unsupported) = self.unsupported {
            out.push_str(",\"unsupported_class\":");
            push_json_str(&mut out, unsupported.as_str());
            match unsupported {
                UnsupportedClass::ArchiveVersion { seen }
                | UnsupportedClass::ManifestVersion { seen }
                | UnsupportedClass::ProfileVersion { seen } => {
                    let _ = write!(out, ",\"seen_version\":{seen}");
                }
                UnsupportedClass::OleanVersion { seen } => {
                    let _ = write!(out, ",\"seen_version\":{seen}");
                }
                UnsupportedClass::CheckerUnsupported { declaration } => {
                    out.push_str(",\"declaration\":");
                    push_json_str(&mut out, &declaration.to_display_string());
                }
                UnsupportedClass::ToolchainPin
                | UnsupportedClass::ModeOrProfile
                | UnsupportedClass::LegacyIntegrityOnly => {}
            }
        }
        if let Some(kind) = self.budget_exhausted {
            out.push_str(",\"budget_exhausted\":");
            push_json_str(&mut out, kind.as_str());
        }

        out.push_str(",\"detail\":");
        push_json_str(&mut out, &self.detail);
        out.push('}');
        out
    }
}

impl fmt::Display for OfflineJudgment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (gate_satisfied={}, declarations={}): {}",
            self.status.as_str(),
            self.satisfies_gate(),
            self.declarations_verified,
            self.detail
        )
    }
}

fn push_opt_digest(out: &mut String, field: &str, value: Option<Digest>) {
    out.push(',');
    push_json_str(out, field);
    out.push(':');
    match value {
        Some(d) => push_json_str(out, &hex_bytes(&d.0)),
        None => out.push_str("null"),
    }
}

// ---------------------------------------------------------------------------
// Public entry points (native library & Wasm — identical code path)
// ---------------------------------------------------------------------------

/// Judge a sealed `.flnpack` proof capsule offline under `policy`.
pub fn judge_flnpack_capsule(bytes: &[u8], policy: &ConsumerPolicy) -> OfflineJudgment {
    judge_flnpack_capsule_with_cancel(bytes, policy, || false)
}

/// Judge a sealed `.flnpack` proof capsule offline under `policy` and emit
/// canonical [`SCHEMA_OFFLINE_CAPSULE_JUDGMENT`] JSON.
pub fn judge_flnpack_capsule_json(bytes: &[u8], policy: &ConsumerPolicy) -> String {
    judge_flnpack_capsule(bytes, policy).to_json()
}

/// Judge a sealed `.flnpack` proof capsule offline under `policy` with an
/// explicit caller-supplied cancellation probe (invoked alongside any
/// configured `policy.budget.max_time_ms` deadline).
pub fn judge_flnpack_capsule_with_cancel(
    bytes: &[u8],
    policy: &ConsumerPolicy,
    cancelled: impl FnMut() -> bool,
) -> OfflineJudgment {
    let mut guard = TimeAndCancelGuard::new(policy.budget.max_time_ms, cancelled);
    let mut artifact = ArtifactBinding {
        input_format: "flnpack",
        artifact_digest: artifact_input_digest("flnpack", &[bytes]),
        artifact_bytes: bytes.len() as u64,
        archive_digest: Some(hash_domain(Domain::Receipt, bytes)),
        manifest_root: None,
        receipt_object_id: None,
        declared_base_root: None,
        declared_result_root: None,
        recomputed_base_root: None,
        recomputed_result_root: None,
        dependency_closure_digest: None,
    };

    let mut memory = MemoryTracker::new(policy.budget.max_memory_bytes);
    if let Some(fail) =
        check_time_and_input_limits(bytes.len() as u64, policy, &mut memory, &mut guard)
    {
        return build_judgment_from_failure(policy, artifact, 0, Vec::new(), Vec::new(), fail);
    }

    let decoded =
        match decode_flnpack_for_consumer(bytes, policy, &mut artifact, &mut memory, &mut guard) {
            Ok(decoded) => decoded,
            Err(fail) => {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    0,
                    Vec::new(),
                    Vec::new(),
                    fail,
                );
            }
        };

    judge_decoded_capsule(decoded, policy, artifact, &mut memory, &mut guard)
}

/// Judge a standalone `.olean` part chain (`[M.olean]` or `[M.olean, M.olean.server,
/// M.olean.private]`) offline under `policy`.
pub fn judge_olean_parts(parts: &[&[u8]], policy: &ConsumerPolicy) -> OfflineJudgment {
    judge_olean_parts_with_cancel(parts, policy, || false)
}

/// Judge a standalone `.olean` part chain offline under `policy` and emit
/// canonical [`SCHEMA_OFFLINE_CAPSULE_JUDGMENT`] JSON.
pub fn judge_olean_parts_json(parts: &[&[u8]], policy: &ConsumerPolicy) -> String {
    judge_olean_parts(parts, policy).to_json()
}

/// Judge a standalone `.olean` part chain offline under `policy` with an
/// explicit caller-supplied cancellation probe.
pub fn judge_olean_parts_with_cancel(
    parts: &[&[u8]],
    policy: &ConsumerPolicy,
    cancelled: impl FnMut() -> bool,
) -> OfflineJudgment {
    let input_format = if parts.len() == 3 {
        "olean-parts"
    } else {
        "olean"
    };
    let total_bytes: u64 = parts
        .iter()
        .fold(0u64, |acc, part| acc.saturating_add(part.len() as u64));
    let mut guard = TimeAndCancelGuard::new(policy.budget.max_time_ms, cancelled);
    let mut artifact = ArtifactBinding {
        input_format,
        artifact_digest: artifact_input_digest(input_format, parts),
        artifact_bytes: total_bytes,
        archive_digest: None,
        manifest_root: None,
        receipt_object_id: None,
        declared_base_root: None,
        declared_result_root: None,
        recomputed_base_root: None,
        recomputed_result_root: None,
        dependency_closure_digest: None,
    };

    let mut memory = MemoryTracker::new(policy.budget.max_memory_bytes);
    if let Some(fail) = check_time_and_input_limits(total_bytes, policy, &mut memory, &mut guard) {
        return build_judgment_from_failure(policy, artifact, 0, Vec::new(), Vec::new(), fail);
    }

    let max_objects = memory_object_limit(policy.budget);
    let reading = match decode_olean_parts_for_consumer(parts, max_objects, &mut guard) {
        Ok(reading) => reading,
        Err(fail) => {
            return build_judgment_from_failure(policy, artifact, 0, Vec::new(), Vec::new(), fail);
        }
    };
    if let Err(fail) = charge_constants_memory(&mut memory, &reading.constants) {
        return build_judgment_from_failure(policy, artifact, 0, Vec::new(), Vec::new(), fail);
    }
    if let Some(import) = reading.imports.first() {
        return build_judgment_from_failure(
            policy,
            artifact,
            0,
            Vec::new(),
            Vec::new(),
            ConsumerFailure::Reject {
                class: RejectClass::DependencyClosure,
                detail: format!(
                    "standalone artifact requires unbundled import {}",
                    wire_name_to_core(&import.module).to_display_string()
                ),
            },
        );
    }

    let mut env = ConstantEnvironment::empty();
    let (admission_budget, env_budget) = consumer_checker_budgets(policy.budget);
    let verified = match check_constant_stream_for_consumer(
        &reading.constants,
        policy.budget,
        admission_budget,
        env_budget,
        &mut env,
        0,
        &mut guard,
    ) {
        Ok(v) => v,
        Err((verified_so_far, fail)) => {
            return build_judgment_from_failure(
                policy,
                artifact,
                verified_so_far,
                Vec::new(),
                Vec::new(),
                fail,
            );
        }
    };

    let options = KVMap::new();
    let empty_root = recompute_logical_root(&BTreeMap::new(), &options);
    let mut decl_digests = BTreeMap::new();
    for entry in &reading.constants {
        if guard.is_cancelled() {
            return build_judgment_from_failure(
                policy,
                artifact,
                verified,
                Vec::new(),
                Vec::new(),
                ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Time,
                    detail: "time or cancellation budget exhausted while binding statements"
                        .to_owned(),
                },
            );
        }
        let name = wire_name_to_core(entry.name());
        decl_digests.insert(name, decl_content_digest_from_checker(entry));
    }
    let result_root = recompute_logical_root(&decl_digests, &options);
    artifact.recomputed_base_root = Some(empty_root.0);
    artifact.recomputed_result_root = Some(result_root.0);

    let owned_modules = vec![ModuleCheckedSlice {
        module: None,
        entries: &reading.constants,
    }];
    let (statements, effective_axioms) =
        match build_statements_and_enforce_policy(&owned_modules, &env, policy, &mut guard) {
            Ok(pair) => pair,
            Err(policy_err) => {
                if !policy_err.statements.is_empty() {
                    artifact.dependency_closure_digest = Some(compute_dependency_closure_digest(
                        &[],
                        &policy_err.statements,
                    ));
                }
                return build_judgment_from_failure_with_axioms(
                    policy,
                    artifact,
                    verified,
                    policy_err.effective_axioms,
                    Vec::new(),
                    policy_err.statements,
                    policy_err.failure,
                );
            }
        };

    artifact.dependency_closure_digest = Some(compute_dependency_closure_digest(&[], &statements));
    build_accept_judgment(
        policy,
        artifact,
        verified,
        effective_axioms,
        Vec::new(),
        statements,
    )
}

// ---------------------------------------------------------------------------
// Independent canonical DeclContent / LogicalRoot / Statement-Identity digests
// ---------------------------------------------------------------------------

const NAME_STR: u8 = 1;
const NAME_NUM: u8 = 2;
const NAME_NUM_OVERFLOW: u8 = 3;

const LEVEL_ZERO: u8 = 0;
const LEVEL_SUCC: u8 = 1;
const LEVEL_MAX: u8 = 2;
const LEVEL_IMAX: u8 = 3;
const LEVEL_PARAM: u8 = 4;
const LEVEL_MVAR: u8 = 5;

const EXPR_BVAR: u8 = 0;
const EXPR_FVAR: u8 = 1;
const EXPR_MVAR: u8 = 2;
const EXPR_SORT: u8 = 3;
const EXPR_CONST: u8 = 4;
const EXPR_APP: u8 = 5;
const EXPR_LAM: u8 = 6;
const EXPR_FORALL: u8 = 7;
const EXPR_LET: u8 = 8;
const EXPR_LIT_NAT: u8 = 9;
const EXPR_LIT_STR: u8 = 10;
const EXPR_MDATA: u8 = 11;
const EXPR_PROJ: u8 = 12;

const DV_STRING: u8 = 0;
const DV_BOOL: u8 = 1;
const DV_NAME: u8 = 2;
const DV_NAT: u8 = 3;
const DV_INT: u8 = 4;
const DV_SYNTAX: u8 = 5;

fn write_wire_name(name: &WireName, w: &mut CanonWriter) {
    let parts = name.parts();
    w.u64(parts.len() as u64);
    for part in parts {
        match part {
            NamePart::Text(s) => {
                w.u8(NAME_STR);
                w.str(s);
            }
            NamePart::Numeric {
                value,
                overflowed: false,
            } => {
                w.u8(NAME_NUM);
                w.u64(*value);
            }
            NamePart::Numeric {
                value,
                overflowed: true,
            } => {
                w.u8(NAME_NUM_OVERFLOW);
                w.u64(*value);
            }
        }
    }
}

fn write_wire_level(expr: &WireExpr, root: LevelId, w: &mut CanonWriter) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let Some(node) = expr.level(id) else {
            w.u8(LEVEL_ZERO);
            continue;
        };
        match node {
            LevelNode::Zero => w.u8(LEVEL_ZERO),
            LevelNode::Succ(inner) => {
                w.u8(LEVEL_SUCC);
                stack.push(*inner);
            }
            LevelNode::Max(a, b) => {
                w.u8(LEVEL_MAX);
                stack.push(*b);
                stack.push(*a);
            }
            LevelNode::IMax(a, b) => {
                w.u8(LEVEL_IMAX);
                stack.push(*b);
                stack.push(*a);
            }
            LevelNode::Parameter(name) => {
                w.u8(LEVEL_PARAM);
                write_wire_name(name, w);
            }
            LevelNode::Meta(name) => {
                w.u8(LEVEL_MVAR);
                write_wire_name(name, w);
            }
        }
    }
}

fn binder_style_tag(style: BinderStyle) -> u8 {
    match style {
        BinderStyle::Default => 0,
        BinderStyle::Implicit => 1,
        BinderStyle::StrictImplicit => 2,
        BinderStyle::InstanceImplicit => 3,
    }
}

/// Compute the exact `Domain::ExprNode` Merkle root of a `WireExpr`, matching
/// `fln_hash::canon::ExprMerkle::root` bit-for-bit without depending on `fln-env`.
fn wire_expr_merkle_root(expr: &WireExpr) -> Digest {
    let nodes = expr.nodes();
    let mut digests = Vec::with_capacity(nodes.len());
    for node in nodes {
        let mut record = CanonHasher::new(Domain::ExprNode);
        match node {
            ExprNode::Bound { index } => {
                record.u8(EXPR_BVAR);
                record.u32(*index);
            }
            ExprNode::Free { name } => {
                record.u8(EXPR_FVAR);
                write_wire_name(name, &mut record);
            }
            ExprNode::Meta { name } => {
                record.u8(EXPR_MVAR);
                write_wire_name(name, &mut record);
            }
            ExprNode::Sort { level } => {
                record.u8(EXPR_SORT);
                write_wire_level(expr, *level, &mut record);
            }
            ExprNode::Constant { name, levels } => {
                record.u8(EXPR_CONST);
                write_wire_name(name, &mut record);
                record.u64(levels.len() as u64);
                for &level in levels.iter() {
                    write_wire_level(expr, level, &mut record);
                }
            }
            ExprNode::Apply { function, argument } => {
                record.u8(EXPR_APP);
                record.digest(&digests[function.index()]);
                record.digest(&digests[argument.index()]);
            }
            ExprNode::Lambda {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                record.u8(EXPR_LAM);
                write_wire_name(binder_name, &mut record);
                record.u8(binder_style_tag(*style));
                record.digest(&digests[binder_type.index()]);
                record.digest(&digests[body.index()]);
            }
            ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                record.u8(EXPR_FORALL);
                write_wire_name(binder_name, &mut record);
                record.u8(binder_style_tag(*style));
                record.digest(&digests[binder_type.index()]);
                record.digest(&digests[body.index()]);
            }
            ExprNode::Let {
                declaration_name,
                type_,
                value,
                body,
                non_dependent,
            } => {
                record.u8(EXPR_LET);
                write_wire_name(declaration_name, &mut record);
                record.bool(*non_dependent);
                record.digest(&digests[type_.index()]);
                record.digest(&digests[value.index()]);
                record.digest(&digests[body.index()]);
            }
            ExprNode::NatLiteral { limbs_le } => {
                record.u8(EXPR_LIT_NAT);
                let mut trimmed = limbs_le.len();
                while trimmed > 0 && limbs_le[trimmed - 1] == 0 {
                    trimmed -= 1;
                }
                record.u64(trimmed as u64);
                for &limb in &limbs_le[..trimmed] {
                    record.u64(limb);
                }
            }
            ExprNode::StringLiteral(text) => {
                record.u8(EXPR_LIT_STR);
                record.str(text);
            }
            ExprNode::Metadata {
                entries,
                expression,
            } => {
                record.u8(EXPR_MDATA);
                record.u64(entries.len() as u64);
                for (key, value) in entries {
                    write_wire_name(key, &mut record);
                    match value {
                        MetadataValue::Text(s) => {
                            record.u8(DV_STRING);
                            record.str(s);
                        }
                        MetadataValue::Bool(b) => {
                            record.u8(DV_BOOL);
                            record.bool(*b);
                        }
                        MetadataValue::Name(n) => {
                            record.u8(DV_NAME);
                            write_wire_name(n, &mut record);
                        }
                        MetadataValue::Nat(v) => {
                            record.u8(DV_NAT);
                            record.u64(*v);
                        }
                        MetadataValue::Int(v) => {
                            record.u8(DV_INT);
                            record.i64(*v);
                        }
                        MetadataValue::Syntax(v) => {
                            record.u8(DV_SYNTAX);
                            record.u64(*v);
                        }
                    }
                }
                record.digest(&digests[expression.index()]);
            }
            ExprNode::Projection {
                structure_name,
                index,
                expression,
            } => {
                record.u8(EXPR_PROJ);
                write_wire_name(structure_name, &mut record);
                record.u64(*index);
                record.digest(&digests[expression.index()]);
            }
        }
        digests.push(record.finish());
    }
    digests
        .get(expr.root().index())
        .copied()
        .unwrap_or(Digest([0u8; 32]))
}

/// Compute the exact `Domain::DeclContent` digest for a checker-decoded
/// declaration, matching `fln_env::Environment::decl_content_digest` bit-for-bit.
pub fn decl_content_digest_from_checker(entry: &ConstantEntry) -> Digest {
    let decl = entry.declaration();
    let kind_name = DeclarationKind::from_checker(decl.kind()).as_str();
    let mut w = CanonHasher::new(Domain::DeclContent);
    w.str(kind_name);
    write_wire_name(entry.name(), &mut w);
    let level_params = decl.level_parameters();
    w.u64(level_params.len() as u64);
    for p in level_params {
        write_wire_name(p, &mut w);
    }
    w.digest(&wire_expr_merkle_root(decl.type_()));
    match decl.kind() {
        ConstantKind::Axiom => w.bool(decl.safety() == ConstantSafety::Unsafe),
        ConstantKind::Definition => {
            if let Some(body) = decl.definition_body() {
                w.digest(&wire_expr_merkle_root(body.value()));
                match body.hint() {
                    ReducibilityHint::Opaque => w.u8(0),
                    ReducibilityHint::Abbrev => w.u8(1),
                    ReducibilityHint::Regular(h) => {
                        w.u8(2);
                        w.u32(h);
                    }
                }
                let safety_tag = match body.safety() {
                    DefinitionSafety::Unsafe => 0u8,
                    DefinitionSafety::Safe => 1u8,
                    DefinitionSafety::Partial => 2u8,
                };
                w.u8(safety_tag);
                let mutual = body.mutual();
                w.u64(mutual.len() as u64);
                for m in mutual {
                    write_wire_name(m, &mut w);
                }
            }
        }
        ConstantKind::Theorem => {
            if let Some(value) = decl.body_value() {
                w.digest(&wire_expr_merkle_root(value));
            }
            let mutual = decl.body_mutual().unwrap_or(&[]);
            w.u64(mutual.len() as u64);
            for m in mutual {
                write_wire_name(m, &mut w);
            }
        }
        ConstantKind::Opaque => {
            if let Some(value) = decl.body_value() {
                w.digest(&wire_expr_merkle_root(value));
            }
            w.bool(decl.safety() == ConstantSafety::Unsafe);
            let mutual = decl.body_mutual().unwrap_or(&[]);
            w.u64(mutual.len() as u64);
            for m in mutual {
                write_wire_name(m, &mut w);
            }
        }
        ConstantKind::Quotient => {
            let tag = match decl.quotient_kind() {
                Some(QuotientKind::Type) => 0u8,
                Some(QuotientKind::Constructor) => 1u8,
                Some(QuotientKind::Lift) => 2u8,
                Some(QuotientKind::Induction) => 3u8,
                None => u8::MAX,
            };
            w.u8(tag);
        }
        ConstantKind::Inductive => {
            if let Some(ind) = decl.inductive_metadata() {
                w.u32(ind.num_parameters());
                w.u32(ind.num_indices());
                w.u32(ind.num_nested());
                w.bool(ind.is_recursive());
                w.bool(decl.safety() == ConstantSafety::Unsafe);
                w.bool(ind.is_reflexive());
                w.u64(ind.constructors().len() as u64);
                for ctor in ind.constructors() {
                    write_wire_name(ctor, &mut w);
                }
                w.u64(ind.mutual().len() as u64);
                for m in ind.mutual() {
                    write_wire_name(m, &mut w);
                }
            }
        }
        ConstantKind::Constructor => {
            if let Some(ctor) = decl.constructor_metadata() {
                write_wire_name(ctor.inductive(), &mut w);
                w.u32(ctor.index());
                w.u32(ctor.num_parameters());
                w.u32(ctor.num_fields());
                w.bool(decl.safety() == ConstantSafety::Unsafe);
            }
        }
        ConstantKind::Recursor => {
            if let Some(rec) = decl.recursor_metadata() {
                w.u32(rec.num_parameters());
                w.u32(rec.num_indices());
                w.u32(rec.num_motives());
                w.u32(rec.num_minors());
                w.bool(rec.k());
                w.bool(decl.safety() == ConstantSafety::Unsafe);
                w.u64(rec.rules().len() as u64);
                for rule in rec.rules() {
                    write_wire_name(rule.constructor(), &mut w);
                    w.u32(rule.num_fields());
                    w.digest(&wire_expr_merkle_root(rule.rhs()));
                }
                w.u64(rec.mutual().len() as u64);
                for m in rec.mutual() {
                    write_wire_name(m, &mut w);
                }
            }
        }
    }
    w.finish()
}

/// Cryptographic statement identity binding name, declaration kind, safety,
/// universe level parameters, and exact declared type Merkle root — independent
/// of proof bodies and producer labels.
pub fn statement_identity_digest(entry: &ConstantEntry) -> Digest {
    let decl = entry.declaration();
    let mut w = CanonHasher::new(Domain::DeclContent);
    w.str("fln.statement-identity/1");
    write_wire_name(entry.name(), &mut w);
    w.str(DeclarationKind::from_checker(decl.kind()).as_str());
    w.bool(decl.safety() == ConstantSafety::Unsafe);
    let def_safety = match decl.definition_body().map(|b| b.safety()) {
        Some(DefinitionSafety::Unsafe) => 1u8,
        Some(DefinitionSafety::Safe) => 2u8,
        Some(DefinitionSafety::Partial) => 3u8,
        None => 0u8,
    };
    w.u8(def_safety);
    let level_params = decl.level_parameters();
    w.u64(level_params.len() as u64);
    for p in level_params {
        write_wire_name(p, &mut w);
    }
    w.digest(&wire_expr_merkle_root(decl.type_()));
    w.finish()
}

fn recompute_logical_root(decls: &BTreeMap<Name, Digest>, options: &KVMap) -> LogicalRoot {
    let mut builder = LogicalRootBuilder::new();
    for (name, digest) in decls {
        builder.add_decl(name, *digest);
    }
    builder.set_options(options);
    builder.finalize()
}

fn artifact_input_digest(format: &str, parts: &[&[u8]]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::ArtifactProduct);
    update_len_prefixed(&mut hasher, b"fln.offline-capsule-input/1");
    update_len_prefixed(&mut hasher, format.as_bytes());
    hasher.update(&(parts.len() as u64).to_le_bytes());
    for part in parts {
        hasher.update(&(part.len() as u64).to_le_bytes());
        hasher.update(part);
    }
    hasher.finalize()
}

fn compute_dependency_closure_digest(
    modules: &[ModuleBinding],
    statements: &[StatementBinding],
) -> Digest {
    let mut hasher = DomainHasher::new(Domain::ArtifactClosure);
    update_len_prefixed(&mut hasher, b"fln.offline-capsule-closure/1");
    hasher.update(&(modules.len() as u64).to_le_bytes());
    for m in modules {
        update_len_prefixed(&mut hasher, &m.name.to_canonical_bytes());
        hasher.update(&(m.imports.len() as u64).to_le_bytes());
        for imp in &m.imports {
            update_len_prefixed(&mut hasher, &imp.to_canonical_bytes());
        }
        hasher.update(&m.public_object_id.0);
        match m.server_object_id {
            Some(d) => {
                hasher.update(&[1]);
                hasher.update(&d.0);
            }
            None => {
                hasher.update(&[0]);
            }
        }
        match m.private_object_id {
            Some(d) => {
                hasher.update(&[1]);
                hasher.update(&d.0);
            }
            None => {
                hasher.update(&[0]);
            }
        }
        hasher.update(&m.declaration_count.to_le_bytes());
        hasher.update(&m.recomputed_base_root.0);
        hasher.update(&m.recomputed_result_root.0);
    }
    hasher.update(&(statements.len() as u64).to_le_bytes());
    for s in statements {
        update_len_prefixed(&mut hasher, &s.name.to_canonical_bytes());
        update_len_prefixed(&mut hasher, s.kind.as_str().as_bytes());
        hasher.update(&[u8::from(s.is_unsafe)]);
        hasher.update(&s.statement_digest.0);
        hasher.update(&s.reading_digest.0);
        hasher.update(&s.decl_content_digest.0);
    }
    hasher.finalize()
}

struct VerdictOutcomeClass<'a> {
    rejection: Option<&'a RejectClass>,
    unsupported: Option<&'a UnsupportedClass>,
    budget_exhausted: Option<BudgetKind>,
}

fn compute_verdict_binding_digest(
    status: JudgmentStatus,
    policy_digest: Digest,
    artifact: &ArtifactBinding,
    effective_axioms: &[Name],
    statements: &[StatementBinding],
    outcome: VerdictOutcomeClass<'_>,
) -> Digest {
    let VerdictOutcomeClass {
        rejection,
        unsupported,
        budget_exhausted,
    } = outcome;
    let mut hasher = DomainHasher::new(Domain::Receipt);
    update_len_prefixed(&mut hasher, SCHEMA_OFFLINE_CAPSULE_JUDGMENT.as_bytes());
    update_len_prefixed(&mut hasher, status.as_str().as_bytes());
    hasher.update(&[u8::from(status.satisfies_gate())]);
    hasher.update(&policy_digest.0);
    hasher.update(&artifact.artifact_digest.0);
    hasher.update(&artifact.artifact_bytes.to_le_bytes());
    for opt in [
        artifact.archive_digest,
        artifact.manifest_root,
        artifact.receipt_object_id,
        artifact.recomputed_base_root,
        artifact.recomputed_result_root,
        artifact.dependency_closure_digest,
    ] {
        match opt {
            Some(d) => {
                hasher.update(&[1]);
                hasher.update(&d.0);
            }
            None => {
                hasher.update(&[0]);
            }
        }
    }
    hasher.update(&(effective_axioms.len() as u64).to_le_bytes());
    for ax in effective_axioms {
        update_len_prefixed(&mut hasher, &ax.to_canonical_bytes());
    }
    hasher.update(&(statements.len() as u64).to_le_bytes());
    for s in statements {
        update_len_prefixed(&mut hasher, &s.name.to_canonical_bytes());
        hasher.update(&s.statement_digest.0);
        hasher.update(&s.decl_content_digest.0);
    }
    match rejection {
        Some(class) => {
            hasher.update(&[1]);
            update_len_prefixed(&mut hasher, class.as_str().as_bytes());
            match class {
                RejectClass::KernelRejection { declaration }
                | RejectClass::DisallowedSafety { declaration }
                | RejectClass::StatementMismatch { declaration } => {
                    hasher.update(&[1]);
                    update_len_prefixed(&mut hasher, &declaration.to_canonical_bytes());
                }
                RejectClass::DisallowedAxiom { axioms } => {
                    hasher.update(&[2]);
                    hasher.update(&(axioms.len() as u64).to_le_bytes());
                    for ax in axioms {
                        update_len_prefixed(&mut hasher, &ax.to_canonical_bytes());
                    }
                }
                RejectClass::ArtifactIntegrity
                | RejectClass::DependencyIntegrity
                | RejectClass::RootMismatch
                | RejectClass::DependencyClosure
                | RejectClass::MalformedInput => {
                    hasher.update(&[0]);
                }
            }
        }
        None => {
            hasher.update(&[0]);
        }
    }
    match unsupported {
        Some(class) => {
            hasher.update(&[1]);
            update_len_prefixed(&mut hasher, class.as_str().as_bytes());
            match class {
                UnsupportedClass::ArchiveVersion { seen }
                | UnsupportedClass::ManifestVersion { seen }
                | UnsupportedClass::ProfileVersion { seen } => {
                    hasher.update(&[1]);
                    hasher.update(&seen.to_le_bytes());
                }
                UnsupportedClass::OleanVersion { seen } => {
                    hasher.update(&[2, *seen]);
                }
                UnsupportedClass::CheckerUnsupported { declaration } => {
                    hasher.update(&[3]);
                    update_len_prefixed(&mut hasher, &declaration.to_canonical_bytes());
                }
                UnsupportedClass::ToolchainPin
                | UnsupportedClass::ModeOrProfile
                | UnsupportedClass::LegacyIntegrityOnly => {
                    hasher.update(&[0]);
                }
            }
        }
        None => {
            hasher.update(&[0]);
        }
    }
    match budget_exhausted {
        Some(kind) => {
            hasher.update(&[1]);
            update_len_prefixed(&mut hasher, kind.as_str().as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
    hasher.finalize()
}

fn update_len_prefixed(hasher: &mut DomainHasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

// ---------------------------------------------------------------------------
// Internal decoding, budget wiring, checking, and policy enforcement
// ---------------------------------------------------------------------------

struct TimeAndCancelGuard<F> {
    deadline: Option<Instant>,
    immediate_timeout: bool,
    triggered: bool,
    cancel: F,
}

impl<F: FnMut() -> bool> TimeAndCancelGuard<F> {
    fn new(max_time_ms: Option<u64>, cancel: F) -> Self {
        match max_time_ms {
            None => Self {
                deadline: None,
                immediate_timeout: false,
                triggered: false,
                cancel,
            },
            Some(0) => Self {
                deadline: None,
                immediate_timeout: true,
                triggered: false,
                cancel,
            },
            Some(ms) => Self {
                deadline: Instant::now().checked_add(Duration::from_millis(ms)),
                immediate_timeout: false,
                triggered: false,
                cancel,
            },
        }
    }

    fn is_cancelled(&mut self) -> bool {
        if self.triggered {
            return true;
        }
        if self.immediate_timeout {
            self.triggered = true;
            return true;
        }
        if let Some(deadline) = self.deadline
            && Instant::now() >= deadline
        {
            self.triggered = true;
            return true;
        }
        if (self.cancel)() {
            self.triggered = true;
            return true;
        }
        false
    }
}

enum ConsumerFailure {
    Reject {
        class: RejectClass,
        detail: String,
    },
    Unsupported {
        class: UnsupportedClass,
        detail: String,
    },
    Inconclusive {
        kind: BudgetKind,
        detail: String,
    },
}

struct MemoryTracker {
    limit_bytes: u64,
    used_bytes: u64,
}

impl MemoryTracker {
    const fn new(limit_bytes: u64) -> Self {
        Self {
            limit_bytes,
            used_bytes: 0,
        }
    }

    fn charge(&mut self, bytes: u64, context: &str) -> Result<(), ConsumerFailure> {
        self.used_bytes = self.used_bytes.saturating_add(bytes);
        if self.limit_bytes == 0 || self.used_bytes > self.limit_bytes {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: format!(
                    "cumulative memory usage {} bytes exceeds budget {} bytes during {context}",
                    self.used_bytes, self.limit_bytes
                ),
            });
        }
        Ok(())
    }
}

fn estimate_expr_bytes(expr: &WireExpr) -> u64 {
    let nodes = (expr.nodes().len() as u64).saturating_mul(48);
    let levels = (expr.levels().len() as u64).saturating_mul(24);
    nodes.saturating_add(levels)
}

fn estimate_constant_entry_bytes(entry: &ConstantEntry) -> u64 {
    let decl = entry.declaration();
    let mut bytes = 128u64;
    bytes = bytes.saturating_add(estimate_expr_bytes(decl.type_()));
    if let Some(body) = decl.body_value() {
        bytes = bytes.saturating_add(estimate_expr_bytes(body));
    }
    if let Some(rec) = decl.recursor_metadata() {
        for rule in rec.rules() {
            bytes = bytes.saturating_add(estimate_expr_bytes(rule.rhs()));
        }
    }
    bytes
}

fn charge_constants_memory(
    memory: &mut MemoryTracker,
    constants: &[ConstantEntry],
) -> Result<(), ConsumerFailure> {
    for entry in constants {
        memory.charge(
            estimate_constant_entry_bytes(entry),
            "decoded declaration AST",
        )?;
    }
    Ok(())
}

fn check_time_and_input_limits<F: FnMut() -> bool>(
    input_bytes: u64,
    policy: &ConsumerPolicy,
    memory: &mut MemoryTracker,
    guard: &mut TimeAndCancelGuard<F>,
) -> Option<ConsumerFailure> {
    if guard.is_cancelled() {
        return Some(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Time,
            detail: "time or cancellation budget exhausted before decoding".to_owned(),
        });
    }
    if policy.budget.max_memory_bytes == 0 || input_bytes > policy.budget.max_memory_bytes {
        return Some(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Memory,
            detail: format!(
                "input size {input_bytes} exceeds memory budget {}",
                policy.budget.max_memory_bytes
            ),
        });
    }
    if input_bytes > policy.budget.max_payload_bytes {
        return Some(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Memory,
            detail: format!(
                "input size {input_bytes} exceeds payload byte budget {}",
                policy.budget.max_payload_bytes
            ),
        });
    }
    if let Err(fail) = memory.charge(input_bytes, "input buffer") {
        return Some(fail);
    }
    None
}

fn memory_object_limit(budget: ConsumerBudget) -> u64 {
    budget
        .max_memory_bytes
        .min(budget.max_payload_bytes)
        .checked_div(8)
        .unwrap_or(0)
        .max(1)
}

fn consumer_checker_budgets(budget: ConsumerBudget) -> (AdmissionBudget, EnvironmentBudget) {
    let steps = budget.max_steps;
    let reductions = budget.max_reductions;
    let mem_units = (budget.max_memory_bytes / 16).max(1);
    let arena_nodes = (budget.max_memory_bytes / 32).max(1);
    let memo_nodes = usize::try_from(arena_nodes).unwrap_or(usize::MAX);

    let mut admission = AdmissionBudget::unlimited();
    admission.inference.max_steps = steps;
    admission.inference.max_level_nodes = arena_nodes;
    admission.inference.max_proof_conversion_memo_nodes = memo_nodes;
    admission.inference.inspection.max_steps = steps;
    admission.inference.inspection.max_output_units = mem_units;
    admission.inference.inspection.max_arena_nodes = arena_nodes;
    admission.inference.materialization.max_steps = steps;
    admission.inference.materialization.max_output_units = mem_units;
    admission.inference.materialization.max_arena_nodes = arena_nodes;

    admission.inference.whnf.max_steps = steps;
    admission.inference.whnf.max_reductions = reductions;
    admission.inference.whnf.materialization.max_steps = steps;
    admission.inference.whnf.materialization.max_output_units = mem_units;
    admission.inference.whnf.materialization.max_arena_nodes = arena_nodes;
    admission.inference.whnf.string.max_steps = reductions;
    admission.inference.whnf.string.max_arena_nodes = arena_nodes;
    admission.inference.whnf.string.max_owned_units = mem_units;

    admission.inference.defeq.max_slow_comparisons = steps;
    admission.inference.defeq.max_normalizations = reductions;
    admission.inference.defeq.max_materialized_arena_nodes = arena_nodes;
    admission.inference.defeq.max_materialized_owned_units = mem_units;
    admission.inference.defeq.quick.max_comparisons = steps;
    admission.inference.defeq.quick.max_level_arena_nodes = arena_nodes;
    admission.inference.defeq.whnf.max_steps = steps;
    admission.inference.defeq.whnf.max_reductions = reductions;
    admission.inference.defeq.whnf.materialization.max_steps = steps;
    admission
        .inference
        .defeq
        .whnf
        .materialization
        .max_output_units = mem_units;
    admission
        .inference
        .defeq
        .whnf
        .materialization
        .max_arena_nodes = arena_nodes;
    admission.inference.defeq.nat.max_steps = reductions;
    admission.inference.defeq.nat.max_materialized_arena_nodes = arena_nodes;
    admission.inference.defeq.nat.max_materialized_owned_units = mem_units;
    admission.inference.defeq.nat.max_output_units = mem_units;
    admission.inference.defeq.nat.whnf.max_steps = steps;
    admission.inference.defeq.nat.whnf.max_reductions = reductions;
    admission.inference.defeq.string.max_steps = reductions;
    admission.inference.defeq.string.max_arena_nodes = arena_nodes;
    admission.inference.defeq.string.max_owned_units = mem_units;

    admission.sort_whnf = admission.inference.whnf;
    admission.conversion = admission.inference.defeq;

    let mut env_budget = EnvironmentBudget::unlimited();
    env_budget.max_steps = steps;
    env_budget.max_constants = u64::from(budget.max_declarations).max(1);
    env_budget.max_arena_nodes = arena_nodes;
    env_budget.max_owned_units = mem_units;
    (admission, env_budget)
}

struct ConsumerDecodedProfile {
    options: KVMap,
    base_root: Digest,
    result_root: Digest,
    modules: Vec<ConsumerModuleRow>,
}

struct ConsumerModuleRow {
    name: Name,
    public: CartridgeObjectIdV1,
    companions: Option<(CartridgeObjectIdV1, CartridgeObjectIdV1)>,
    base_root: Digest,
    result_root: Digest,
    declarations: u64,
}

impl ConsumerModuleRow {
    fn objects(&self) -> impl Iterator<Item = CartridgeObjectIdV1> {
        std::iter::once(self.public).chain(
            self.companions
                .into_iter()
                .flat_map(|(server, private)| [server, private]),
        )
    }
}

struct ConsumerDecodedModule {
    name: Name,
    imports: Vec<Name>,
    public: CartridgeObjectIdV1,
    companions: Option<(CartridgeObjectIdV1, CartridgeObjectIdV1)>,
    base_root: Digest,
    result_root: Digest,
    constants: Vec<ConstantEntry>,
}

struct ConsumerDecodedCapsule {
    manifest_environment_root: Digest,
    options: KVMap,
    base_root: Digest,
    result_root: Digest,
    modules: Vec<ConsumerDecodedModule>,
}

fn read_digest(reader: &mut CanonReader<'_>) -> Result<Digest, ()> {
    let mut bytes = [0u8; 32];
    for b in &mut bytes {
        *b = reader.u8().map_err(|_| ())?;
    }
    Ok(Digest(bytes))
}

fn decode_profile_for_consumer(
    bytes: &[u8],
    max_profile_bytes: u64,
) -> Result<ConsumerDecodedProfile, ConsumerFailure> {
    let decode_nodes = max_profile_bytes.saturating_mul(2).max(4_096);
    let mut reader =
        CanonReader::with_budget(bytes, DecodeBudget::new(max_profile_bytes, decode_nodes));

    let read_err = |reader: &CanonReader<'_>, detail: &str| -> ConsumerFailure {
        if reader.exhausted().is_some() {
            ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: "semantic profile decode budget exhausted".to_owned(),
            }
        } else {
            ConsumerFailure::Reject {
                class: RejectClass::MalformedInput,
                detail: detail.to_owned(),
            }
        }
    };

    let schema_name = reader
        .str()
        .map_err(|_| read_err(&reader, "malformed semantic profile schema name"))?;
    if schema_name != SCHEMA_OLEAN_CAPSULE.name {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::MalformedInput,
            detail: format!("unexpected semantic profile schema `{schema_name}`"),
        });
    }
    let version = reader
        .u16()
        .map_err(|_| read_err(&reader, "truncated semantic profile version"))?;
    if version != SCHEMA_OLEAN_CAPSULE.version {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::ProfileVersion { seen: version },
            detail: format!(
                "unsupported semantic profile version {version}; supported version is {}",
                SCHEMA_OLEAN_CAPSULE.version
            ),
        });
    }
    let low = u128::from(
        reader
            .u64()
            .map_err(|_| read_err(&reader, "truncated profile epoch low"))?,
    );
    let high = u128::from(
        reader
            .u64()
            .map_err(|_| read_err(&reader, "truncated profile epoch high"))?,
    );
    let epoch = EpochId::new(low | (high << 64));
    if epoch != PINNED_EPOCH {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::ToolchainPin,
            detail: format!(
                "unsupported capsule epoch {}; expected {}",
                epoch.get(),
                PINNED_EPOCH.get()
            ),
        });
    }
    let mode_tag = reader
        .u8()
        .map_err(|_| read_err(&reader, "truncated profile mode"))?;
    let repro_tag = reader
        .u8()
        .map_err(|_| read_err(&reader, "truncated profile reproducibility tag"))?;
    if mode_tag != Mode::Sound.tag() || repro_tag != ReproducibilityProfile::Standard.tag() {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::ModeOrProfile,
            detail: format!(
                "unsupported mode ({mode_tag}) or reproducibility profile ({repro_tag})"
            ),
        });
    }
    let pin_tag = reader
        .str()
        .map_err(|_| read_err(&reader, "truncated profile pin_tag"))?;
    let pin_commit = reader
        .str()
        .map_err(|_| read_err(&reader, "truncated profile pin_commit"))?;
    if pin_tag != PIN_TAG || pin_commit != PIN_COMMIT {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::ToolchainPin,
            detail: format!(
                "unsupported toolchain pin ({pin_tag} / {pin_commit}); expected {PIN_TAG} / {PIN_COMMIT}"
            ),
        });
    }
    let options = KVMap::read_body(&mut reader)
        .map_err(|_| read_err(&reader, "malformed profile options"))?;
    let base_root =
        read_digest(&mut reader).map_err(|_| read_err(&reader, "truncated base_root"))?;
    let result_root =
        read_digest(&mut reader).map_err(|_| read_err(&reader, "truncated result_root"))?;
    let count = reader
        .u64()
        .map_err(|_| read_err(&reader, "truncated module count"))?;
    if count == 0 || count > (bytes.len() / 113) as u64 {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::MalformedInput,
            detail: format!("empty or impossible module count {count}"),
        });
    }
    let mut modules: Vec<ConsumerModuleRow> = Vec::new();
    if modules.try_reserve_exact(count as usize).is_err() {
        return Err(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Memory,
            detail: "failed to reserve module table".to_owned(),
        });
    }
    for _ in 0..count {
        let name =
            Name::read_body(&mut reader).map_err(|_| read_err(&reader, "malformed module name"))?;
        if name.is_anonymous() || modules.last().is_some_and(|row| row.name >= name) {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::MalformedInput,
                detail: "module names must be nonempty, unique, and strictly sorted".to_owned(),
            });
        }
        let public = CartridgeObjectIdV1::new(
            read_digest(&mut reader)
                .map_err(|_| read_err(&reader, "truncated public object id"))?,
        );
        let has_companions = reader
            .bool()
            .map_err(|_| read_err(&reader, "truncated companion flag"))?;
        let companions = if has_companions {
            let server = CartridgeObjectIdV1::new(
                read_digest(&mut reader)
                    .map_err(|_| read_err(&reader, "truncated server object id"))?,
            );
            let private = CartridgeObjectIdV1::new(
                read_digest(&mut reader)
                    .map_err(|_| read_err(&reader, "truncated private object id"))?,
            );
            Some((server, private))
        } else {
            None
        };
        let mod_base = read_digest(&mut reader)
            .map_err(|_| read_err(&reader, "truncated module base_root"))?;
        let mod_result = read_digest(&mut reader)
            .map_err(|_| read_err(&reader, "truncated module result_root"))?;
        let declarations = reader
            .u64()
            .map_err(|_| read_err(&reader, "truncated module declaration count"))?;
        modules.push(ConsumerModuleRow {
            name,
            public,
            companions,
            base_root: mod_base,
            result_root: mod_result,
            declarations,
        });
    }
    let exhausted = reader.exhausted().is_some();
    if reader.finish().is_err() {
        return Err(if exhausted {
            ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: "semantic profile decode budget exhausted".to_owned(),
            }
        } else {
            ConsumerFailure::Reject {
                class: RejectClass::MalformedInput,
                detail: "trailing unconsumed bytes in semantic profile".to_owned(),
            }
        });
    }
    Ok(ConsumerDecodedProfile {
        options,
        base_root,
        result_root,
        modules,
    })
}

fn decode_olean_parts_for_consumer<F: FnMut() -> bool>(
    parts: &[&[u8]],
    max_objects: u64,
    guard: &mut TimeAndCancelGuard<F>,
) -> Result<OleanReading, ConsumerFailure> {
    if !matches!(parts.len(), 1 | 3) {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::MalformedInput,
            detail: format!("expected 1 or 3 .olean parts, got {}", parts.len()),
        });
    }
    let mut decode_slice = |slice: &[&[u8]]| -> Result<OleanReading, ConsumerFailure> {
        if guard.is_cancelled() {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Time,
                detail: "time or cancellation budget exhausted while decoding .olean".to_owned(),
            });
        }
        let map_err = |err: OleanReadError| match err {
            OleanReadError::Budget { visited } => ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: format!("olean decode object budget exhausted after {visited} objects"),
            },
            OleanReadError::UnsupportedVersion(seen) => ConsumerFailure::Unsupported {
                class: UnsupportedClass::OleanVersion { seen },
                detail: format!(
                    "unsupported .olean framing version {seen}; supported versions are {:?}",
                    SUPPORTED_OLEAN_VERSIONS
                ),
            },
            other => ConsumerFailure::Reject {
                class: RejectClass::MalformedInput,
                detail: format!("malformed .olean artifact: {other}"),
            },
        };
        let reader = OleanReader::new(slice, max_objects).map_err(map_err)?;
        if !reader.headers_match(1, PIN_TAG.trim_start_matches('v'), PIN_COMMIT) {
            return Err(ConsumerFailure::Unsupported {
                class: UnsupportedClass::ToolchainPin,
                detail: format!(
                    ".olean header flags/version/githash do not match pinned {PIN_TAG} ({PIN_COMMIT})"
                ),
            });
        }
        reader.constants().map_err(map_err)
    };

    let public = decode_slice(&parts[..1])?;
    if public.is_module != (parts.len() == 3) {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyIntegrity,
            detail: "module-system .olean requires exact public/server/private companion triplet"
                .to_owned(),
        });
    }
    if parts.len() == 1 {
        return Ok(public);
    }

    let server = decode_slice(&parts[..2])?;
    let private = decode_slice(parts)?;
    if !server.is_module || !private.is_module {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyIntegrity,
            detail: "companion server/private parts must carry module-system flag".to_owned(),
        });
    }
    if server.imports != public.imports || private.imports != public.imports {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyClosure,
            detail: "companion imports differ from the exported module".to_owned(),
        });
    }
    let mut private_by_name = BTreeMap::new();
    for entry in &private.constants {
        if private_by_name.insert(entry.name(), entry).is_some() {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::DependencyIntegrity,
                detail: format!(
                    "duplicate private declaration {}",
                    wire_name_to_core(entry.name()).to_display_string()
                ),
            });
        }
    }
    for (part_name, view) in [("public", public), ("server", server)] {
        let mut seen = BTreeSet::new();
        for entry in &view.constants {
            if !seen.insert(entry.name()) {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "duplicate {part_name} declaration {}",
                        wire_name_to_core(entry.name()).to_display_string()
                    ),
                });
            }
            let Some(checked) = private_by_name.get(entry.name()) else {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "{part_name} declaration {} is absent from the private part",
                        wire_name_to_core(entry.name()).to_display_string()
                    ),
                });
            };
            if !agrees_with_private(entry, checked) {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "{part_name} declaration {} differs from the private declaration",
                        wire_name_to_core(entry.name()).to_display_string()
                    ),
                });
            }
        }
    }
    Ok(private)
}

fn decode_flnpack_for_consumer<F: FnMut() -> bool>(
    bytes: &[u8],
    policy: &ConsumerPolicy,
    artifact: &mut ArtifactBinding,
    memory: &mut MemoryTracker,
    guard: &mut TimeAndCancelGuard<F>,
) -> Result<ConsumerDecodedCapsule, ConsumerFailure> {
    let byte_cap = policy
        .budget
        .max_payload_bytes
        .min(policy.budget.max_memory_bytes);
    let decode_nodes = byte_cap.saturating_mul(2).max(4_096);
    let decode_budget = DecodeBudget::new(byte_cap, decode_nodes);

    let archive = match CartridgeArchiveV1::from_canonical_bytes_budgeted(
        bytes,
        CartridgeDecodeBudgetsV1 {
            archive: decode_budget,
            manifest: decode_budget,
        },
    ) {
        Outcome::Complete(Ok(archive)) => archive,
        Outcome::Complete(Err(CartridgeRefusalV1::UnsupportedVersion { schema, seen })) => {
            let class = if schema == SCHEMA_CARTRIDGE_MANIFEST.name {
                UnsupportedClass::ManifestVersion { seen }
            } else {
                UnsupportedClass::ArchiveVersion { seen }
            };
            return Err(ConsumerFailure::Unsupported {
                class,
                detail: format!("unsupported {schema} schema version {seen}"),
            });
        }
        Outcome::Complete(Err(_)) => {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::ArtifactIntegrity,
                detail: "cartridge archive verification failed".to_owned(),
            });
        }
        Outcome::Inconclusive(_) => {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: "archive decode memory budget exhausted".to_owned(),
            });
        }
        Outcome::InternalFault(_) => {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::InternalFault,
                detail: "archive decode internal fault".to_owned(),
            });
        }
    };

    if guard.is_cancelled() {
        return Err(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Time,
            detail: "time or cancellation budget exhausted after archive decode".to_owned(),
        });
    }

    if let Ok(root) = archive.manifest_root() {
        artifact.manifest_root = Some(root);
    }

    if !matches!(
        archive.transport_state(),
        CartridgeTransportStateV1::Complete | CartridgeTransportStateV1::Sealed { .. }
    ) {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::ArtifactIntegrity,
            detail: "incomplete cartridge transport state".to_owned(),
        });
    }

    let expanded: u64 = archive
        .manifest
        .objects
        .iter()
        .fold(0u64, |acc, obj| acc.saturating_add(obj.len));
    if expanded > byte_cap {
        return Err(ConsumerFailure::Inconclusive {
            kind: BudgetKind::Memory,
            detail: format!("expanded capsule size {expanded} exceeds budget {byte_cap}"),
        });
    }

    let mut marker = CanonWriter::new();
    marker.str(SCHEMA_OLEAN_CAPSULE.name);
    let marker = marker.into_bytes();
    let mut candidate = None;
    for object in &archive.manifest.objects {
        if object_starts_with(&archive, object, &marker) && candidate.replace(object.id).is_some() {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::MalformedInput,
                detail: "capsule contains multiple semantic receipts".to_owned(),
            });
        }
    }
    let Some(receipt_id) = candidate else {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::LegacyIntegrityOnly,
            detail:
                "legacy integrity-only cartridge has no fln.capsule.olean-replay/1 semantic profile"
                    .to_owned(),
        });
    };
    artifact.receipt_object_id = Some(receipt_id.digest());

    let max_profile_bytes = byte_cap.min(8 * 1024 * 1024);
    let profile_bytes = match archive.assemble_object(receipt_id, max_profile_bytes) {
        Outcome::Complete(Ok(Some(b))) => b,
        Outcome::Complete(Ok(None)) => {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::ArtifactIntegrity,
                detail: "semantic profile receipt object is missing".to_owned(),
            });
        }
        Outcome::Complete(Err(_)) => {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::ArtifactIntegrity,
                detail: "semantic profile object integrity failure".to_owned(),
            });
        }
        Outcome::Inconclusive(_) => {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Memory,
                detail: "profile assembly memory budget exhausted".to_owned(),
            });
        }
        Outcome::InternalFault(_) => {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::InternalFault,
                detail: "profile assembly internal fault".to_owned(),
            });
        }
    };
    memory.charge(profile_bytes.len() as u64, "assembled semantic profile")?;

    let profile = decode_profile_for_consumer(&profile_bytes, max_profile_bytes)?;
    artifact.declared_base_root = Some(profile.base_root);
    artifact.declared_result_root = Some(profile.result_root);

    if archive.manifest.epoch != PINNED_EPOCH {
        return Err(ConsumerFailure::Unsupported {
            class: UnsupportedClass::ToolchainPin,
            detail: format!(
                "unsupported archive epoch {}; expected {}",
                archive.manifest.epoch.get(),
                PINNED_EPOCH.get()
            ),
        });
    }
    if archive.manifest.root_receipts.as_slice() != [receipt_id] {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyIntegrity,
            detail: "semantic receipt must be the unique root receipt".to_owned(),
        });
    }
    let Some(receipt) = archive.manifest.object(receipt_id) else {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyIntegrity,
            detail: "semantic receipt missing from manifest".to_owned(),
        });
    };
    if receipt.kind != CartridgeObjectKindV1::Receipt
        || receipt.requirement != ObjectRequirementV1::Required
        || receipt.portability != ObjectPortabilityV1::EpochBound
    {
        return Err(ConsumerFailure::Reject {
            class: RejectClass::DependencyIntegrity,
            detail: "semantic receipt object has invalid kind, requirement, or portability"
                .to_owned(),
        });
    }

    let mut bound = BTreeSet::from([receipt_id]);
    let mut presented_bytes = 0u64;
    let mut declared_count = 0u64;
    for row in &profile.modules {
        declared_count = declared_count.saturating_add(row.declarations);
        if declared_count > u64::from(policy.budget.max_declarations) {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Declarations,
                detail: format!(
                    "declaration count {declared_count} exceeds budget {}",
                    policy.budget.max_declarations
                ),
            });
        }
        for obj_id in row.objects() {
            let Some(meta) = archive.manifest.object(obj_id) else {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "module {} references missing dependency object digest {}",
                        row.name.to_display_string(),
                        hex_bytes(&obj_id.digest().0)
                    ),
                });
            };
            if meta.kind != CartridgeObjectKindV1::Declaration
                || meta.requirement != ObjectRequirementV1::Required
                || meta.portability != ObjectPortabilityV1::EpochBound
            {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "bound module object for {} has invalid kind, requirement, or portability",
                        row.name.to_display_string()
                    ),
                });
            }
            presented_bytes = presented_bytes.saturating_add(meta.len);
            if presented_bytes > byte_cap {
                return Err(ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Memory,
                    detail: format!(
                        "module input size {presented_bytes} exceeds byte/memory budget {byte_cap}"
                    ),
                });
            }
            bound.insert(obj_id);
        }
    }

    let mut assembled_objects: BTreeMap<CartridgeObjectIdV1, Vec<u8>> = BTreeMap::new();
    for object in &archive.manifest.objects {
        if guard.is_cancelled() {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Time,
                detail: "time or cancellation budget exhausted while assembling objects".to_owned(),
            });
        }
        if !bound.contains(&object.id)
            && (object.requirement == ObjectRequirementV1::Required
                || matches!(
                    object.kind,
                    CartridgeObjectKindV1::Declaration
                        | CartridgeObjectKindV1::Dependency
                        | CartridgeObjectKindV1::Receipt
                ))
        {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::DependencyIntegrity,
                detail: "capsule contains unbound semantic or required object".to_owned(),
            });
        }
        if object.id == receipt_id {
            continue;
        }
        match archive.assemble_object(object.id, byte_cap) {
            Outcome::Complete(Ok(Some(data))) => {
                if bound.contains(&object.id) {
                    memory.charge(data.len() as u64, "assembled module object")?;
                    assembled_objects.insert(object.id, data);
                }
            }
            Outcome::Complete(Ok(None)) => {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::ArtifactIntegrity,
                    detail: "manifested object is absent during assembly".to_owned(),
                });
            }
            Outcome::Complete(Err(_)) => {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::ArtifactIntegrity,
                    detail: "object integrity check failed".to_owned(),
                });
            }
            Outcome::Inconclusive(_) => {
                return Err(ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Memory,
                    detail: "object assembly memory budget exhausted".to_owned(),
                });
            }
            Outcome::InternalFault(_) => {
                return Err(ConsumerFailure::Inconclusive {
                    kind: BudgetKind::InternalFault,
                    detail: "object assembly internal fault".to_owned(),
                });
            }
        }
    }

    let max_objects = memory_object_limit(policy.budget);
    let mut decoded_modules = Vec::with_capacity(profile.modules.len());
    for row in &profile.modules {
        let Some(public_bytes) = assembled_objects.get(&row.public) else {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::DependencyIntegrity,
                detail: format!(
                    "missing public .olean object for {}",
                    row.name.to_display_string()
                ),
            });
        };
        let mut parts: Vec<&[u8]> = vec![public_bytes.as_slice()];
        if let Some((server_id, private_id)) = row.companions {
            let (Some(s), Some(p)) = (
                assembled_objects.get(&server_id),
                assembled_objects.get(&private_id),
            ) else {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DependencyIntegrity,
                    detail: format!(
                        "missing companion .olean objects for {}",
                        row.name.to_display_string()
                    ),
                });
            };
            parts.push(s.as_slice());
            parts.push(p.as_slice());
        }
        let reading = decode_olean_parts_for_consumer(&parts, max_objects, guard)?;
        charge_constants_memory(memory, &reading.constants)?;
        if row.declarations != reading.constants.len() as u64 {
            return Err(ConsumerFailure::Reject {
                class: RejectClass::DependencyIntegrity,
                detail: format!(
                    "module {} claimed {} declarations but decoded {}",
                    row.name.to_display_string(),
                    row.declarations,
                    reading.constants.len()
                ),
            });
        }
        decoded_modules.push(ConsumerDecodedModule {
            name: row.name.clone(),
            imports: reading
                .imports
                .iter()
                .map(|import| wire_name_to_core(&import.module))
                .collect(),
            public: row.public,
            companions: row.companions,
            base_root: row.base_root,
            result_root: row.result_root,
            constants: reading.constants,
        });
    }

    Ok(ConsumerDecodedCapsule {
        manifest_environment_root: Digest(archive.manifest.environment_root.bytes()),
        options: profile.options,
        base_root: profile.base_root,
        result_root: profile.result_root,
        modules: decoded_modules,
    })
}

fn judge_decoded_capsule<F: FnMut() -> bool>(
    decoded: ConsumerDecodedCapsule,
    policy: &ConsumerPolicy,
    mut artifact: ArtifactBinding,
    memory: &mut MemoryTracker,
    guard: &mut TimeAndCancelGuard<F>,
) -> OfflineJudgment {
    // 1. Cross-module compatibility precheck.
    let mut global_names: BTreeMap<_, (&ConstantEntry, Digest)> = BTreeMap::new();
    for module in &decoded.modules {
        let mut comparison_work = policy.budget.max_steps;
        for entry in &module.constants {
            if guard.is_cancelled() {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    0,
                    Vec::new(),
                    Vec::new(),
                    ConsumerFailure::Inconclusive {
                        kind: BudgetKind::Time,
                        detail: "time or cancellation budget exhausted during conflict scan"
                            .to_owned(),
                    },
                );
            }
            let digest = entry.reading_digest();
            if let Some((previous, previous_digest)) = global_names.get(entry.name()) {
                if *previous_digest != digest {
                    match import_repeats::compatible(previous, entry, &mut comparison_work) {
                        Ok(true) => {}
                        Ok(false) => {
                            return build_judgment_from_failure(
                                policy,
                                artifact,
                                0,
                                Vec::new(),
                                Vec::new(),
                                ConsumerFailure::Reject {
                                    class: RejectClass::DependencyClosure,
                                    detail: format!(
                                        "conflicting declaration {} across capsule modules",
                                        wire_name_to_core(entry.name()).to_display_string()
                                    ),
                                },
                            );
                        }
                        Err(reason) => {
                            return build_judgment_from_failure(
                                policy,
                                artifact,
                                0,
                                Vec::new(),
                                Vec::new(),
                                ConsumerFailure::Inconclusive {
                                    kind: BudgetKind::Steps,
                                    detail: reason.to_owned(),
                                },
                            );
                        }
                    }
                }
            } else {
                global_names.insert(entry.name(), (entry, digest));
            }
        }
    }

    // 2. Resolve complete topological import graph (canonical Name tie-break).
    let by_name: BTreeMap<_, _> = decoded
        .modules
        .iter()
        .enumerate()
        .map(|(index, module)| (&module.name, index))
        .collect();
    let mut dependencies = Vec::with_capacity(decoded.modules.len());
    let mut dependants = vec![Vec::new(); decoded.modules.len()];
    let mut pending = Vec::with_capacity(decoded.modules.len());
    let mut ready = BTreeSet::new();
    for (index, module) in decoded.modules.iter().enumerate() {
        let mut imports = BTreeSet::new();
        for name in &module.imports {
            let Some(&dependency) = by_name.get(name) else {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    0,
                    Vec::new(),
                    Vec::new(),
                    ConsumerFailure::Reject {
                        class: RejectClass::DependencyClosure,
                        detail: format!(
                            "{} imports missing module {}",
                            module.name.to_display_string(),
                            name.to_display_string()
                        ),
                    },
                );
            };
            if imports.insert(dependency) {
                dependants[dependency].push(index);
            }
        }
        pending.push(imports.len());
        if imports.is_empty() {
            ready.insert(index);
        }
        dependencies.push(imports);
    }
    let mut order = Vec::with_capacity(decoded.modules.len());
    while let Some(index) = ready.pop_first() {
        order.push(index);
        for &dependent in &dependants[index] {
            pending[dependent] -= 1;
            if pending[dependent] == 0 {
                ready.insert(dependent);
            }
        }
    }
    if order.len() != decoded.modules.len() {
        return build_judgment_from_failure(
            policy,
            artifact,
            0,
            Vec::new(),
            Vec::new(),
            ConsumerFailure::Reject {
                class: RejectClass::DependencyClosure,
                detail: "module import cycle detected".to_owned(),
            },
        );
    }

    // 3. Check each module against its exact checked import closure and track
    //    cumulative `LogicalRoot` progression matching `fln::capsule::seal_olean_capsule`.
    let (admission_budget, env_budget) = consumer_checker_budgets(policy.budget);
    let mut verified = 0u32;
    let mut import_work = 0u64;
    let import_work_cap = policy
        .budget
        .max_payload_bytes
        .min(policy.budget.max_memory_bytes);
    let mut admitted: Vec<Option<ConstantEnvironment>> = vec![None; decoded.modules.len()];
    let mut cumulative_env = ConstantEnvironment::empty();
    let mut cumulative_decls: BTreeMap<Name, Digest> = BTreeMap::new();
    let empty_logical_root = recompute_logical_root(&cumulative_decls, &decoded.options);
    let mut cumulative_root = empty_logical_root;
    let mut module_bindings: Vec<ModuleBinding> = Vec::with_capacity(decoded.modules.len());

    for &index in &order {
        if guard.is_cancelled() {
            return build_judgment_from_failure(
                policy,
                artifact,
                verified,
                Vec::new(),
                Vec::new(),
                ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Time,
                    detail: "time or cancellation budget exhausted between modules".to_owned(),
                },
            );
        }
        let mut comparison_work = policy.budget.max_steps;
        let base = dependencies[index]
            .iter()
            .copied()
            .max_by_key(|&dependency| {
                admitted[dependency]
                    .as_ref()
                    .map_or(0, ConstantEnvironment::len)
            });
        let mut env = match base {
            Some(dependency) => match &admitted[dependency] {
                Some(environment) => environment.clone(),
                None => {
                    return build_judgment_from_failure(
                        policy,
                        artifact,
                        verified,
                        Vec::new(),
                        Vec::new(),
                        ConsumerFailure::Inconclusive {
                            kind: BudgetKind::InternalFault,
                            detail: "topological import missing checked snapshot".to_owned(),
                        },
                    );
                }
            },
            None => ConstantEnvironment::empty(),
        };
        for &dependency in &dependencies[index] {
            if Some(dependency) == base {
                continue;
            }
            let Some(imported) = &admitted[dependency] else {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    verified,
                    Vec::new(),
                    Vec::new(),
                    ConsumerFailure::Inconclusive {
                        kind: BudgetKind::InternalFault,
                        detail: "topological import missing checked snapshot".to_owned(),
                    },
                );
            };
            for (name, declaration) in imported.constants() {
                import_work = import_work.saturating_add(1);
                if import_work > import_work_cap {
                    return build_judgment_from_failure(
                        policy,
                        artifact,
                        verified,
                        Vec::new(),
                        Vec::new(),
                        ConsumerFailure::Inconclusive {
                            kind: BudgetKind::Memory,
                            detail: "import environment presentation budget exhausted".to_owned(),
                        },
                    );
                }
                if let Some(existing) = env.find(name) {
                    if existing != declaration {
                        let previous = ConstantEntry::new(name.clone(), existing.clone());
                        let entry = ConstantEntry::new(name.clone(), declaration.clone());
                        if previous.reading_digest() != entry.reading_digest() {
                            match import_repeats::compatible(
                                &previous,
                                &entry,
                                &mut comparison_work,
                            ) {
                                Ok(true) => {}
                                Ok(false) => {
                                    return build_judgment_from_failure(
                                        policy,
                                        artifact,
                                        verified,
                                        Vec::new(),
                                        Vec::new(),
                                        ConsumerFailure::Reject {
                                            class: RejectClass::DependencyClosure,
                                            detail: format!(
                                                "conflicting declaration {} across imports",
                                                wire_name_to_core(name).to_display_string()
                                            ),
                                        },
                                    );
                                }
                                Err(reason) => {
                                    return build_judgment_from_failure(
                                        policy,
                                        artifact,
                                        verified,
                                        Vec::new(),
                                        Vec::new(),
                                        ConsumerFailure::Inconclusive {
                                            kind: BudgetKind::Steps,
                                            detail: reason.to_owned(),
                                        },
                                    );
                                }
                            }
                        }
                    }
                } else {
                    let entry = ConstantEntry::new(name.clone(), declaration.clone());
                    env = match extend_env_for_consumer(&env, &entry, env_budget, guard) {
                        Ok(next) => next,
                        Err(fail) => {
                            return build_judgment_from_failure(
                                policy,
                                artifact,
                                verified,
                                Vec::new(),
                                Vec::new(),
                                fail,
                            );
                        }
                    };
                }
            }
        }

        let module = &decoded.modules[index];
        verified = match check_constant_stream_for_consumer(
            &module.constants,
            policy.budget,
            admission_budget,
            env_budget,
            &mut env,
            verified,
            guard,
        ) {
            Ok(v) => v,
            Err((verified_so_far, fail)) => {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    verified_so_far,
                    Vec::new(),
                    Vec::new(),
                    fail,
                );
            }
        };

        let module_base_root = cumulative_root;
        let mut module_added_any = false;
        for entry in &module.constants {
            if let Err(fail) = memory.charge(
                estimate_constant_entry_bytes(entry),
                "cumulative environment",
            ) {
                return build_judgment_from_failure(
                    policy,
                    artifact,
                    verified,
                    module_bindings,
                    Vec::new(),
                    fail,
                );
            }
            let core_name = wire_name_to_core(entry.name());
            if let std::collections::btree_map::Entry::Vacant(slot) =
                cumulative_decls.entry(core_name)
            {
                slot.insert(decl_content_digest_from_checker(entry));
                module_added_any = true;
            }
            if cumulative_env.find(entry.name()).is_none() {
                cumulative_env =
                    match extend_env_for_consumer(&cumulative_env, entry, env_budget, guard) {
                        Ok(next) => next,
                        Err(fail) => {
                            return build_judgment_from_failure(
                                policy,
                                artifact,
                                verified,
                                Vec::new(),
                                Vec::new(),
                                fail,
                            );
                        }
                    };
            }
        }
        let module_result_root = if module_added_any {
            recompute_logical_root(&cumulative_decls, &decoded.options)
        } else {
            module_base_root
        };
        cumulative_root = module_result_root;

        let mut sorted_imports = module.imports.clone();
        sorted_imports.sort();
        sorted_imports.dedup();
        module_bindings.push(ModuleBinding {
            name: module.name.clone(),
            imports: sorted_imports,
            public_object_id: module.public.digest(),
            server_object_id: module.companions.map(|(s, _)| s.digest()),
            private_object_id: module.companions.map(|(_, p)| p.digest()),
            declaration_count: module.constants.len() as u64,
            recomputed_base_root: module_base_root.0,
            recomputed_result_root: module_result_root.0,
        });

        if policy.require_verified_roots
            && (!ct_eq_32(&module_base_root.0.0, &module.base_root.0)
                || !ct_eq_32(&module_result_root.0.0, &module.result_root.0))
        {
            artifact.recomputed_base_root = Some(empty_logical_root.0);
            artifact.recomputed_result_root = Some(cumulative_root.0);
            return build_judgment_from_failure(
                policy,
                artifact,
                verified,
                module_bindings,
                Vec::new(),
                ConsumerFailure::Reject {
                    class: RejectClass::RootMismatch,
                    detail: format!(
                        "module {} claimed logical roots do not match recomputed roots",
                        module.name.to_display_string()
                    ),
                },
            );
        }

        admitted[index] = Some(env);
    }

    module_bindings.sort_by(|a, b| a.name.cmp(&b.name));
    artifact.recomputed_base_root = Some(empty_logical_root.0);
    artifact.recomputed_result_root = Some(cumulative_root.0);

    // 4. Verify outer manifest & profile claimed roots when strict root verification is enabled.
    if policy.require_verified_roots {
        if !ct_eq_32(&empty_logical_root.0.0, &decoded.base_root.0) {
            return build_judgment_from_failure(
                policy,
                artifact,
                verified,
                module_bindings,
                Vec::new(),
                ConsumerFailure::Reject {
                    class: RejectClass::RootMismatch,
                    detail:
                        "claimed capsule base_root does not match recomputed empty environment root"
                            .to_owned(),
                },
            );
        }
        if !ct_eq_32(&cumulative_root.0.0, &decoded.result_root.0)
            || !ct_eq_32(&cumulative_root.0.0, &decoded.manifest_environment_root.0)
        {
            return build_judgment_from_failure(
                policy,
                artifact,
                verified,
                module_bindings,
                Vec::new(),
                ConsumerFailure::Reject {
                    class: RejectClass::RootMismatch,
                    detail: "claimed capsule result_root or manifest environment_root does not match recomputed closure root".to_owned(),
                },
            );
        }
    }

    // 5. Build per-statement identity bindings, compute transitive axiom cones,
    //    and enforce axiom allowlist, safety policy, and required statements.
    let ordered_slices: Vec<ModuleCheckedSlice<'_>> = order
        .iter()
        .map(|&idx| ModuleCheckedSlice {
            module: Some(&decoded.modules[idx].name),
            entries: &decoded.modules[idx].constants,
        })
        .collect();

    let (statements, effective_axioms) = match build_statements_and_enforce_policy(
        &ordered_slices,
        &cumulative_env,
        policy,
        guard,
    ) {
        Ok(pair) => pair,
        Err(policy_err) => {
            if !policy_err.statements.is_empty() {
                artifact.dependency_closure_digest = Some(compute_dependency_closure_digest(
                    &module_bindings,
                    &policy_err.statements,
                ));
            }
            return build_judgment_from_failure_with_axioms(
                policy,
                artifact,
                verified,
                policy_err.effective_axioms,
                module_bindings,
                policy_err.statements,
                policy_err.failure,
            );
        }
    };

    artifact.dependency_closure_digest = Some(compute_dependency_closure_digest(
        &module_bindings,
        &statements,
    ));
    build_accept_judgment(
        policy,
        artifact,
        verified,
        effective_axioms,
        module_bindings,
        statements,
    )
}

struct ModuleCheckedSlice<'a> {
    module: Option<&'a Name>,
    entries: &'a [ConstantEntry],
}

struct PolicyCheckError {
    failure: ConsumerFailure,
    statements: Vec<StatementBinding>,
    effective_axioms: Vec<Name>,
}

impl From<ConsumerFailure> for PolicyCheckError {
    fn from(failure: ConsumerFailure) -> Self {
        Self {
            failure,
            statements: Vec::new(),
            effective_axioms: Vec::new(),
        }
    }
}

fn build_statements_and_enforce_policy<F: FnMut() -> bool>(
    slices: &[ModuleCheckedSlice<'_>],
    _env: &ConstantEnvironment,
    policy: &ConsumerPolicy,
    guard: &mut TimeAndCancelGuard<F>,
) -> Result<(Vec<StatementBinding>, Vec<Name>), PolicyCheckError> {
    struct IndexedDecl<'a> {
        module: Option<Name>,
        entry: &'a ConstantEntry,
        direct_deps: Vec<Name>,
    }

    let mut remaining_work = policy.budget.max_steps;
    let mut indexed: BTreeMap<Name, IndexedDecl<'_>> = BTreeMap::new();
    let mut elided_theorems: BTreeSet<Name> = BTreeSet::new();

    for slice in slices {
        for entry in slice.entries {
            if guard.is_cancelled() {
                return Err(ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Time,
                    detail: "time or cancellation budget exhausted while indexing statements"
                        .to_owned(),
                }
                .into());
            }
            charge_steps(&mut remaining_work, 1)?;
            let decl_name = wire_name_to_core(entry.name());
            let decl = entry.declaration();
            let kind = DeclarationKind::from_checker(decl.kind());
            let is_elided = decl.has_elided_theorem_body();

            if !policy.axioms.allow_unsafe && decl.safety() == ConstantSafety::Unsafe {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DisallowedSafety {
                        declaration: decl_name.clone(),
                    },
                    detail: format!(
                        "unsafe declaration {} is forbidden by consumer policy",
                        decl_name.to_display_string()
                    ),
                }
                .into());
            }
            if !policy.axioms.allow_partial
                && decl
                    .definition_body()
                    .is_some_and(|b| b.safety() == DefinitionSafety::Partial)
            {
                return Err(ConsumerFailure::Reject {
                    class: RejectClass::DisallowedSafety {
                        declaration: decl_name.clone(),
                    },
                    detail: format!(
                        "partial definition {} is forbidden by consumer policy",
                        decl_name.to_display_string()
                    ),
                }
                .into());
            }

            if let Some(existing) = indexed.get(&decl_name) {
                let existing_kind =
                    DeclarationKind::from_checker(existing.entry.declaration().kind());
                let upgrades_erased_axiom =
                    existing_kind == DeclarationKind::Axiom && kind != DeclarationKind::Axiom;
                let upgrades_elided_body =
                    elided_theorems.contains(&decl_name) && decl.body_value().is_some();
                if !upgrades_erased_axiom && !upgrades_elided_body {
                    continue;
                }
            }
            if is_elided {
                elided_theorems.insert(decl_name.clone());
            } else {
                elided_theorems.remove(&decl_name);
            }
            let direct_deps = collect_direct_deps(&decl_name, decl, &mut remaining_work)?;
            indexed.insert(
                decl_name,
                IndexedDecl {
                    module: slice.module.cloned(),
                    entry,
                    direct_deps,
                },
            );
        }
    }

    // Build statement bindings with transitive axiom cones before checking
    // axiom allowlists and statement expectations so even policy rejections
    // remain cryptographically bound to exact observed statements & axioms.
    let mut effective_axioms: Vec<Name> = Vec::new();
    let mut disallowed_axioms: Vec<Name> = Vec::new();
    for (name, item) in &indexed {
        if item.entry.declaration().kind() == ConstantKind::Axiom {
            effective_axioms.push(name.clone());
            if !policy.axioms.permitted_axioms.contains(name) {
                disallowed_axioms.push(name.clone());
            }
        }
    }

    let mut statements = Vec::with_capacity(indexed.len());
    for (name, item) in &indexed {
        if guard.is_cancelled() {
            return Err(ConsumerFailure::Inconclusive {
                kind: BudgetKind::Time,
                detail: "time or cancellation budget exhausted while computing axiom closure"
                    .to_owned(),
            }
            .into());
        }
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        let mut axioms = BTreeSet::new();
        visited.insert(name.clone());
        queue.push_back(name.clone());
        while let Some(cur) = queue.pop_front() {
            charge_steps(&mut remaining_work, 1)?;
            if let Some(node) = indexed.get(&cur) {
                if node.entry.declaration().kind() == ConstantKind::Axiom {
                    axioms.insert(cur.clone());
                }
                for dep in &node.direct_deps {
                    if visited.insert(dep.clone()) {
                        queue.push_back(dep.clone());
                    }
                }
            }
        }
        let decl = item.entry.declaration();
        let level_params = decl
            .level_parameters()
            .iter()
            .map(wire_name_to_core)
            .collect();
        statements.push(StatementBinding {
            name: name.clone(),
            module: item.module.clone(),
            kind: DeclarationKind::from_checker(decl.kind()),
            is_unsafe: decl.safety() == ConstantSafety::Unsafe,
            level_params,
            statement_digest: statement_identity_digest(item.entry),
            reading_digest: item.entry.reading_digest(),
            decl_content_digest: decl_content_digest_from_checker(item.entry),
            effective_axioms: axioms.into_iter().collect(),
        });
    }

    if !disallowed_axioms.is_empty() {
        let rendered: Vec<String> = disallowed_axioms
            .iter()
            .map(Name::to_display_string)
            .collect();
        return Err(PolicyCheckError {
            failure: ConsumerFailure::Reject {
                class: RejectClass::DisallowedAxiom {
                    axioms: disallowed_axioms,
                },
                detail: format!("capsule uses disallowed axioms: {}", rendered.join(", ")),
            },
            statements,
            effective_axioms,
        });
    }

    // Check caller-supplied statement-identity expectations.
    for req in &policy.required_statements {
        let Some(found) = statements.iter().find(|s| s.name == req.name) else {
            return Err(PolicyCheckError {
                failure: ConsumerFailure::Reject {
                    class: RejectClass::StatementMismatch {
                        declaration: req.name.clone(),
                    },
                    detail: format!(
                        "required statement {} is absent from verified capsule",
                        req.name.to_display_string()
                    ),
                },
                statements,
                effective_axioms,
            });
        };
        if let Some(expected_kind) = req.expected_kind
            && found.kind != expected_kind
        {
            return Err(PolicyCheckError {
                failure: ConsumerFailure::Reject {
                    class: RejectClass::StatementMismatch {
                        declaration: req.name.clone(),
                    },
                    detail: format!(
                        "required statement {} has kind {}, expected {}",
                        req.name.to_display_string(),
                        found.kind.as_str(),
                        expected_kind.as_str()
                    ),
                },
                statements,
                effective_axioms,
            });
        }
        if let Some(expected_digest) = req.expected_statement_digest
            && !ct_eq_32(&found.statement_digest.0, &expected_digest.0)
        {
            return Err(PolicyCheckError {
                failure: ConsumerFailure::Reject {
                    class: RejectClass::StatementMismatch {
                        declaration: req.name.clone(),
                    },
                    detail: format!(
                        "required statement {} digest {} does not match expected {}",
                        req.name.to_display_string(),
                        hex_bytes(&found.statement_digest.0),
                        hex_bytes(&expected_digest.0)
                    ),
                },
                statements,
                effective_axioms,
            });
        }
    }

    Ok((statements, effective_axioms))
}

fn collect_direct_deps(
    self_name: &Name,
    decl: &ConstantDeclaration,
    remaining_work: &mut u64,
) -> Result<Vec<Name>, ConsumerFailure> {
    let mut deps = BTreeSet::new();
    collect_expr_deps(decl.type_(), &mut deps, remaining_work)?;
    if let Some(body) = decl.body_value() {
        collect_expr_deps(body, &mut deps, remaining_work)?;
    }
    if let Some(ctor) = decl.constructor_metadata() {
        charge_steps(remaining_work, 1)?;
        deps.insert(wire_name_to_core(ctor.inductive()));
    }
    if let Some(rec) = decl.recursor_metadata() {
        for name in rec.mutual() {
            charge_steps(remaining_work, 1)?;
            deps.insert(wire_name_to_core(name));
        }
        for rule in rec.rules() {
            charge_steps(remaining_work, 1)?;
            deps.insert(wire_name_to_core(rule.constructor()));
            collect_expr_deps(rule.rhs(), &mut deps, remaining_work)?;
        }
    }
    if let Some(ind) = decl.inductive_metadata() {
        for name in ind.mutual() {
            charge_steps(remaining_work, 1)?;
            deps.insert(wire_name_to_core(name));
        }
        for ctor in ind.constructors() {
            charge_steps(remaining_work, 1)?;
            deps.insert(wire_name_to_core(ctor));
        }
    }
    deps.remove(self_name);
    Ok(deps.into_iter().collect())
}

fn collect_expr_deps(
    expr: &WireExpr,
    deps: &mut BTreeSet<Name>,
    remaining_work: &mut u64,
) -> Result<(), ConsumerFailure> {
    charge_steps(remaining_work, expr.nodes().len() as u64)?;
    for node in expr.nodes() {
        match node {
            ExprNode::Constant { name, .. } => {
                deps.insert(wire_name_to_core(name));
            }
            ExprNode::Projection { structure_name, .. } => {
                deps.insert(wire_name_to_core(structure_name));
            }
            _ => {}
        }
    }
    Ok(())
}

fn charge_steps(remaining: &mut u64, cost: u64) -> Result<(), ConsumerFailure> {
    *remaining = remaining
        .checked_sub(cost)
        .ok_or_else(|| ConsumerFailure::Inconclusive {
            kind: BudgetKind::Steps,
            detail: "statement/axiom indexing step budget exhausted".to_owned(),
        })?;
    Ok(())
}

fn extend_env_for_consumer<F: FnMut() -> bool>(
    env: &ConstantEnvironment,
    item: &ConstantEntry,
    env_budget: EnvironmentBudget,
    guard: &mut TimeAndCancelGuard<F>,
) -> Result<ConstantEnvironment, ConsumerFailure> {
    let decl_name = wire_name_to_core(item.name());
    match env.extend_with(item.clone(), env_budget, || guard.is_cancelled()) {
        EnvironmentOutcome::Complete { environment, .. } => Ok(environment),
        EnvironmentOutcome::Inconclusive(stop) => {
            let kind = classify_env_stop(&stop, guard.triggered);
            Err(ConsumerFailure::Inconclusive {
                kind,
                detail: format!(
                    "environment {} budget exhausted while adding {}",
                    kind.as_str(),
                    decl_name.to_display_string()
                ),
            })
        }
        EnvironmentOutcome::Refused { .. } => Err(ConsumerFailure::Reject {
            detail: format!(
                "environment refused declaration {}",
                decl_name.to_display_string()
            ),
            class: RejectClass::KernelRejection {
                declaration: decl_name,
            },
        }),
        EnvironmentOutcome::InternalFault { .. } => Err(ConsumerFailure::Inconclusive {
            kind: BudgetKind::InternalFault,
            detail: format!(
                "environment internal fault while adding {}",
                decl_name.to_display_string()
            ),
        }),
    }
}

fn check_constant_stream_for_consumer<F: FnMut() -> bool>(
    entries: &[ConstantEntry],
    budget: ConsumerBudget,
    admission_budget: AdmissionBudget,
    env_budget: EnvironmentBudget,
    env: &mut ConstantEnvironment,
    already_verified: u32,
    guard: &mut TimeAndCancelGuard<F>,
) -> Result<u32, (u32, ConsumerFailure)> {
    if guard.is_cancelled() {
        return Err((
            already_verified,
            ConsumerFailure::Inconclusive {
                kind: BudgetKind::Time,
                detail: "time or cancellation budget exhausted before module checking".to_owned(),
            },
        ));
    }
    if (entries.len() as u64).saturating_add(u64::from(already_verified))
        > u64::from(budget.max_declarations)
    {
        return Err((
            already_verified,
            ConsumerFailure::Inconclusive {
                kind: BudgetKind::Declarations,
                detail: format!(
                    "declaration count {} exceeds budget {}",
                    entries.len(),
                    budget.max_declarations
                ),
            },
        ));
    }

    let plan = match plan_declarations(entries, env, budget.max_steps) {
        Ok(plan) => plan,
        Err(PlanError::Rejected(name)) => {
            let core_name = wire_name_to_core(&name);
            return Err((
                already_verified,
                ConsumerFailure::Reject {
                    class: RejectClass::KernelRejection {
                        declaration: core_name.clone(),
                    },
                    detail: format!(
                        "declaration planning rejected {}",
                        core_name.to_display_string()
                    ),
                },
            ));
        }
        Err(PlanError::Inconclusive(reason)) => {
            let kind = if reason.contains("allocation") {
                BudgetKind::Memory
            } else if reason.contains("internal fault") {
                BudgetKind::InternalFault
            } else {
                BudgetKind::Steps
            };
            return Err((
                already_verified,
                ConsumerFailure::Inconclusive {
                    kind,
                    detail: reason.to_owned(),
                },
            ));
        }
    };

    let mut verified = already_verified.saturating_add(plan.already_present);
    for index in plan.order {
        if guard.is_cancelled() {
            return Err((
                verified,
                ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Time,
                    detail: "time or cancellation budget exhausted between declarations".to_owned(),
                },
            ));
        }
        let unit = &plan.units[index];
        let entry = &entries[unit.members[0]];
        let decl_name = wire_name_to_core(entry.name());
        let mut grouped = Vec::new();
        let members = if unit.kind == UnitKind::Single {
            std::slice::from_ref(entry)
        } else {
            if grouped.try_reserve_exact(unit.members.len()).is_err() {
                return Err((
                    verified,
                    ConsumerFailure::Inconclusive {
                        kind: BudgetKind::Memory,
                        detail: "declaration unit allocation failed".to_owned(),
                    },
                ));
            }
            grouped.extend(unit.members.iter().map(|&idx| entries[idx].clone()));
            grouped.as_slice()
        };

        match unit.kind {
            UnitKind::Quotient => {
                match admit_quotient_with(env, members, admission_budget, || guard.is_cancelled()) {
                    QuotientVerdict::Admitted(_) => {}
                    QuotientVerdict::Rejected(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Reject {
                                detail: format!(
                                    "quotient declaration {} rejected by independent checker",
                                    decl_name.to_display_string()
                                ),
                                class: RejectClass::KernelRejection {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    QuotientVerdict::Inconclusive(stop) => {
                        let kind = classify_quick_stop(&stop, guard.triggered);
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind,
                                detail: format!(
                                    "quotient admission {} budget exhausted on {}",
                                    kind.as_str(),
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                    QuotientVerdict::InternalFault(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind: BudgetKind::InternalFault,
                                detail: format!(
                                    "quotient admission internal fault on {}",
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                }
            }
            UnitKind::Inductive => {
                match admit_inductive_with(env, members, admission_budget, env_budget, || {
                    guard.is_cancelled()
                }) {
                    InductiveVerdict::Admitted(_) => {}
                    InductiveVerdict::Rejected(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Reject {
                                detail: format!(
                                    "inductive block {} rejected by independent checker",
                                    decl_name.to_display_string()
                                ),
                                class: RejectClass::KernelRejection {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    InductiveVerdict::Deferred(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Unsupported {
                                detail: format!(
                                    "inductive block {} unsupported by bounded offline checker",
                                    decl_name.to_display_string()
                                ),
                                class: UnsupportedClass::CheckerUnsupported {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    InductiveVerdict::Inconclusive(stop) => {
                        let kind = classify_inductive_stop(&stop, guard.triggered);
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind,
                                detail: format!(
                                    "inductive admission {} budget exhausted on {}",
                                    kind.as_str(),
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                    InductiveVerdict::InternalFault(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind: BudgetKind::InternalFault,
                                detail: format!(
                                    "inductive admission internal fault on {}",
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                }
            }
            UnitKind::Mutual => {
                match admit_block_with(env, members, admission_budget, || guard.is_cancelled()) {
                    BlockVerdict::Admitted(_) => {}
                    BlockVerdict::Rejected(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Reject {
                                detail: format!(
                                    "mutual block {} rejected by independent checker",
                                    decl_name.to_display_string()
                                ),
                                class: RejectClass::KernelRejection {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    BlockVerdict::MemberRejected { member, .. } => {
                        let member_name = wire_name_to_core(&member);
                        return Err((
                            verified,
                            ConsumerFailure::Reject {
                                detail: format!(
                                    "mutual declaration {} rejected by independent checker",
                                    member_name.to_display_string()
                                ),
                                class: RejectClass::KernelRejection {
                                    declaration: member_name,
                                },
                            },
                        ));
                    }
                    BlockVerdict::MemberDeferred { member, .. } => {
                        let member_name = wire_name_to_core(&member);
                        return Err((
                            verified,
                            ConsumerFailure::Unsupported {
                                detail: format!(
                                    "mutual declaration {} unsupported by bounded offline checker",
                                    member_name.to_display_string()
                                ),
                                class: UnsupportedClass::CheckerUnsupported {
                                    declaration: member_name,
                                },
                            },
                        ));
                    }
                    BlockVerdict::MemberInconclusive { member, stop } => {
                        let member_name = wire_name_to_core(&member);
                        let kind = classify_admission_stop(&stop, guard.triggered);
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind,
                                detail: format!(
                                    "mutual admission {} budget exhausted on {}",
                                    kind.as_str(),
                                    member_name.to_display_string()
                                ),
                            },
                        ));
                    }
                    BlockVerdict::MemberFault { member, .. } => {
                        let member_name = wire_name_to_core(&member);
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind: BudgetKind::InternalFault,
                                detail: format!(
                                    "mutual admission internal fault on {}",
                                    member_name.to_display_string()
                                ),
                            },
                        ));
                    }
                }
            }
            UnitKind::Single => {
                match admit_with(env, entry, admission_budget, || guard.is_cancelled()) {
                    CheckerVerdict::Admitted(_) => {}
                    CheckerVerdict::Rejected(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Reject {
                                detail: format!(
                                    "declaration {} rejected by independent checker",
                                    decl_name.to_display_string()
                                ),
                                class: RejectClass::KernelRejection {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    CheckerVerdict::Deferred(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Unsupported {
                                detail: format!(
                                    "declaration {} unsupported by bounded offline checker",
                                    decl_name.to_display_string()
                                ),
                                class: UnsupportedClass::CheckerUnsupported {
                                    declaration: decl_name,
                                },
                            },
                        ));
                    }
                    CheckerVerdict::Inconclusive(stop) => {
                        let kind = classify_admission_stop(&stop, guard.triggered);
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind,
                                detail: format!(
                                    "admission {} budget exhausted on {}",
                                    kind.as_str(),
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                    CheckerVerdict::InternalFault(_) => {
                        return Err((
                            verified,
                            ConsumerFailure::Inconclusive {
                                kind: BudgetKind::InternalFault,
                                detail: format!(
                                    "admission internal fault on {}",
                                    decl_name.to_display_string()
                                ),
                            },
                        ));
                    }
                }
            }
        }

        for item in members {
            match extend_env_for_consumer(env, item, env_budget, guard) {
                Ok(next) => *env = next,
                Err(fail) => return Err((verified, fail)),
            }
            verified = verified.saturating_add(1);
        }
    }

    for index in plan.repeats {
        if guard.is_cancelled() {
            return Err((
                verified,
                ConsumerFailure::Inconclusive {
                    kind: BudgetKind::Time,
                    detail: "time or cancellation budget exhausted during repeat checking"
                        .to_owned(),
                },
            ));
        }
        let entry = &entries[index];
        if entry.declaration().kind() == ConstantKind::Theorem {
            let fresh = match import_repeats::fresh_theorem(entry, env, budget.max_steps) {
                Ok(fresh) => fresh,
                Err(reason) => {
                    return Err((
                        verified,
                        ConsumerFailure::Inconclusive {
                            kind: BudgetKind::Steps,
                            detail: reason.to_owned(),
                        },
                    ));
                }
            };
            let decl_name = wire_name_to_core(entry.name());
            match admit_with(env, &fresh, admission_budget, || guard.is_cancelled()) {
                CheckerVerdict::Admitted(_) => {}
                CheckerVerdict::Rejected(_) => {
                    return Err((
                        verified,
                        ConsumerFailure::Reject {
                            detail: format!(
                                "repeated theorem {} rejected by independent checker",
                                decl_name.to_display_string()
                            ),
                            class: RejectClass::KernelRejection {
                                declaration: decl_name,
                            },
                        },
                    ));
                }
                CheckerVerdict::Deferred(_) => {
                    return Err((
                        verified,
                        ConsumerFailure::Unsupported {
                            detail: format!(
                                "repeated theorem {} unsupported by bounded offline checker",
                                decl_name.to_display_string()
                            ),
                            class: UnsupportedClass::CheckerUnsupported {
                                declaration: decl_name,
                            },
                        },
                    ));
                }
                CheckerVerdict::Inconclusive(stop) => {
                    let kind = classify_admission_stop(&stop, guard.triggered);
                    return Err((
                        verified,
                        ConsumerFailure::Inconclusive {
                            kind,
                            detail: format!(
                                "repeated theorem {} budget exhausted on {}",
                                kind.as_str(),
                                decl_name.to_display_string()
                            ),
                        },
                    ));
                }
                CheckerVerdict::InternalFault(_) => {
                    return Err((
                        verified,
                        ConsumerFailure::Inconclusive {
                            kind: BudgetKind::InternalFault,
                            detail: format!(
                                "repeated theorem internal fault on {}",
                                decl_name.to_display_string()
                            ),
                        },
                    ));
                }
            }
        }
        verified = verified.saturating_add(1);
    }

    Ok(verified)
}

fn classify_env_stop(stop: &EnvironmentStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        EnvironmentStop::Cancelled { .. } => BudgetKind::Time,
        EnvironmentStop::Resource { limit, .. } => match limit {
            EnvironmentLimit::Constants => BudgetKind::Declarations,
            EnvironmentLimit::ArenaNodes | EnvironmentLimit::OwnedUnits => BudgetKind::Memory,
            EnvironmentLimit::Steps
            | EnvironmentLimit::LevelParameters
            | EnvironmentLimit::BlockMembers => BudgetKind::Steps,
        },
    }
}

fn classify_term_stop(stop: &TermStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        TermStop::Cancelled { .. } => BudgetKind::Time,
        TermStop::Resource { limit, .. } => match limit {
            TermLimit::OutputUnits | TermLimit::ArenaNodes => BudgetKind::Memory,
            TermLimit::Steps | TermLimit::BoundIndex => BudgetKind::Steps,
        },
    }
}

fn classify_quick_stop(stop: &QuickDefEqStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        QuickDefEqStop::Cancelled { .. } => BudgetKind::Time,
        QuickDefEqStop::Resource { .. } => BudgetKind::Steps,
    }
}

fn classify_whnf_stop(stop: &WhnfStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        WhnfStop::Cancelled { .. } => BudgetKind::Time,
        WhnfStop::Resource { limit, .. } => match limit {
            WhnfLimit::Reductions => BudgetKind::Reduction,
            WhnfLimit::Steps => BudgetKind::Steps,
        },
        WhnfStop::NatReduction { .. } | WhnfStop::StringExpansion { .. } => BudgetKind::Reduction,
        WhnfStop::Materialization { stop, .. } | WhnfStop::DefinitionInstantiation { stop, .. } => {
            classify_term_stop(stop, time_triggered)
        }
        WhnfStop::MissingTheoremBody { .. } => BudgetKind::InternalFault,
    }
}

fn classify_defeq_stop(stop: &DefEqStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        DefEqStop::Cancelled { .. } => BudgetKind::Time,
        DefEqStop::Quick(q) => classify_quick_stop(q, time_triggered),
        DefEqStop::Resource { limit, .. } => match limit {
            DefEqLimit::Normalizations => BudgetKind::Reduction,
            DefEqLimit::MaterializedArenaNodes | DefEqLimit::MaterializedOwnedUnits => {
                BudgetKind::Memory
            }
            DefEqLimit::SlowComparisons | DefEqLimit::BoundIndex => BudgetKind::Steps,
        },
        DefEqStop::Whnf { stop, .. } => classify_whnf_stop(stop, time_triggered),
        DefEqStop::NatReduction { .. } | DefEqStop::StringExpansion { .. } => BudgetKind::Reduction,
    }
}

fn classify_inference_stop(stop: &InferenceStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        InferenceStop::Cancelled { .. } => BudgetKind::Time,
        InferenceStop::Resource { limit, .. } => match limit {
            InferenceLimit::LevelNodes => BudgetKind::Memory,
            InferenceLimit::Steps => BudgetKind::Steps,
        },
        InferenceStop::Inspection { stop, .. } | InferenceStop::Materialization { stop, .. } => {
            classify_term_stop(stop, time_triggered)
        }
        InferenceStop::Whnf { stop, .. } | InferenceStop::SortWhnf { stop, .. } => {
            classify_whnf_stop(stop, time_triggered)
        }
        InferenceStop::DefEq { stop, .. } | InferenceStop::LetValueDefEq { stop, .. } => {
            classify_defeq_stop(stop, time_triggered)
        }
    }
}

fn classify_admission_stop(stop: &AdmissionStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        AdmissionStop::Cancelled { .. } => BudgetKind::Time,
        AdmissionStop::DeclaredTypeInference { stop, .. }
        | AdmissionStop::BodyTypeInference { stop, .. } => {
            classify_inference_stop(stop, time_triggered)
        }
        AdmissionStop::DeclaredTypeSortWhnf { stop, .. } => {
            classify_whnf_stop(stop, time_triggered)
        }
        AdmissionStop::BodyConversion { stop, .. } => classify_defeq_stop(stop, time_triggered),
    }
}

fn classify_inductive_stop(stop: &InductiveStop, time_triggered: bool) -> BudgetKind {
    if time_triggered {
        return BudgetKind::Time;
    }
    match stop {
        InductiveStop::Term(stop) => classify_term_stop(stop, time_triggered),
        InductiveStop::Structural(stop) => classify_quick_stop(stop, time_triggered),
        InductiveStop::MemberPreamble { stop, .. } => classify_admission_stop(stop, time_triggered),
        InductiveStop::Environment { stop, .. } => classify_env_stop(stop, time_triggered),
        InductiveStop::ParameterConversion { stop, .. } => {
            classify_defeq_stop(stop, time_triggered)
        }
        InductiveStop::ParameterProofConversion { stop, .. } => {
            classify_inference_stop(stop, time_triggered)
        }
        InductiveStop::TelescopeWhnf { stop } => classify_whnf_stop(stop, time_triggered),
    }
}

fn build_accept_judgment(
    policy: &ConsumerPolicy,
    artifact: ArtifactBinding,
    declarations_verified: u32,
    effective_axioms: Vec<Name>,
    modules: Vec<ModuleBinding>,
    statements: Vec<StatementBinding>,
) -> OfflineJudgment {
    let policy_digest = policy.policy_digest();
    let verdict_binding_digest = compute_verdict_binding_digest(
        JudgmentStatus::Accept,
        policy_digest,
        &artifact,
        &effective_axioms,
        &statements,
        VerdictOutcomeClass {
            rejection: None,
            unsupported: None,
            budget_exhausted: None,
        },
    );
    OfflineJudgment {
        schema: SCHEMA_OFFLINE_CAPSULE_JUDGMENT,
        scope: CONSUMER_SCOPE_STATEMENT,
        supported_versions: SupportedInputVersions::current(),
        status: JudgmentStatus::Accept,
        policy_digest,
        budget: policy.budget,
        artifact,
        verdict_binding_digest,
        declarations_verified,
        effective_axioms,
        modules,
        statements,
        rejection: None,
        unsupported: None,
        budget_exhausted: None,
        detail: format!("accepted {declarations_verified} declarations within policy and budget"),
    }
}

fn build_judgment_from_failure(
    policy: &ConsumerPolicy,
    artifact: ArtifactBinding,
    declarations_verified: u32,
    modules: Vec<ModuleBinding>,
    statements: Vec<StatementBinding>,
    failure: ConsumerFailure,
) -> OfflineJudgment {
    build_judgment_from_failure_with_axioms(
        policy,
        artifact,
        declarations_verified,
        Vec::new(),
        modules,
        statements,
        failure,
    )
}

fn build_judgment_from_failure_with_axioms(
    policy: &ConsumerPolicy,
    artifact: ArtifactBinding,
    declarations_verified: u32,
    effective_axioms: Vec<Name>,
    modules: Vec<ModuleBinding>,
    statements: Vec<StatementBinding>,
    failure: ConsumerFailure,
) -> OfflineJudgment {
    let (status, rejection, unsupported, budget_exhausted, detail) = match failure {
        ConsumerFailure::Reject { class, detail } => {
            (JudgmentStatus::Reject, Some(class), None, None, detail)
        }
        ConsumerFailure::Unsupported { class, detail } => {
            (JudgmentStatus::Unsupported, None, Some(class), None, detail)
        }
        ConsumerFailure::Inconclusive { kind, detail } => {
            (JudgmentStatus::Inconclusive, None, None, Some(kind), detail)
        }
    };
    let policy_digest = policy.policy_digest();
    let verdict_binding_digest = compute_verdict_binding_digest(
        status,
        policy_digest,
        &artifact,
        &effective_axioms,
        &statements,
        VerdictOutcomeClass {
            rejection: rejection.as_ref(),
            unsupported: unsupported.as_ref(),
            budget_exhausted,
        },
    );
    OfflineJudgment {
        schema: SCHEMA_OFFLINE_CAPSULE_JUDGMENT,
        scope: CONSUMER_SCOPE_STATEMENT,
        supported_versions: SupportedInputVersions::current(),
        status,
        policy_digest,
        budget: policy.budget,
        artifact,
        verdict_binding_digest,
        declarations_verified,
        effective_axioms,
        modules,
        statements,
        rejection,
        unsupported,
        budget_exhausted,
        detail,
    }
}
