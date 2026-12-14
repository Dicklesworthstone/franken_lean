//! **fln** — the embeddable library facade (plan §17.2).
//!
//! The first live surfaces are the typed diagnostic return adapter (bead
//! `franken_lean-wlan`) and a bounded, real engine path (bead `franken_lean-7kc`)
//! from a bounded exact Nat/String/Bool definition, checked scalar intrinsics,
//! pin-precedence scalar infix syntax (including bounded Nat/String `==`), or first-order application
//! source, or from an already-elaborated definition, through Crucible, the compiler's validated
//! FIR and canonical FLBC, and Golem. The source path is deliberately the
//! implemented grammar subset, not a claim of general Lean elaboration or
//! Prelude support. Already-elaborated axioms, definitions, theorems, opaques,
//! non-safe mutual definition blocks, fixed quotient initialization, and a
//! bounded class of nonrecursive `Type` inductives can also advance an immutable
//! engine snapshot through admission and publication without compiling or
//! executing a body. Embedders can also validate and execute an existing canonical FLBC
//! artifact without reaching into the compiler or VM crates, and inspect or
//! re-derive a real pinned-format `.olean` through the codec's audited reader.
//! Verdict's proof-producing `bv_decide` pipeline is also available through an
//! atomic engine transition whose theorem must survive both Verdict's proof
//! replay/K1 path and the facade's independent-checker council. A standalone
//! bounded `#check`, or one terminal check after a closed definition-only source
//! graph, can use those same two checker seats in a discarded scratch successor,
//! returning its checked type without publishing, compiling, or executing the
//! queried term. Lantern's typed
//! LSP diagnostic projection is reachable here as a pure protocol adapter; the
//! long-lived server transport remains a separate, unfinished product surface.

#![forbid(unsafe_code)]
// Bounded runtime Format projection uses fallible boxes for untrusted output.
// (The import frontier's allocation-failure hook moved to `fln-admission`.)
#![feature(allocator_ext)]

pub mod axioms;
pub mod capsule;
pub mod imported_ir;
pub mod imported_macros;
pub mod imported_parsers;
mod olean_imports;
pub mod parallel_elab;
pub mod pretty;
pub mod source_check;
mod source_evaluation;
mod source_execution;
pub mod source_format;
mod source_intrinsics;
pub mod source_main;
#[cfg(test)]
mod source_nat_add_binding_tests;
mod source_records;
pub use source_records::SourceDeclarationAdmission;
mod linters;
#[cfg(test)]
mod source_seed_names;
mod unused_variables;
pub use fln_rt::obj::{CapturedStdout, StdoutCapture, StdoutCaptureError, flush_native_stdout};
pub use source_check::{SourceCheckError, SourceCheckLimits, SourceFileCheck};

pub use fln_checker::admit::{
    AdmissionBudget as CheckerAdmissionBudget, AdmissionGround as CheckerAdmissionGround,
};
use fln_checker::environment::ConstantEnvironment as CheckerConstantEnvironment;
#[cfg(test)]
use fln_checker::environment::ConstantKind as CheckerConstantKind;
pub use fln_checker::environment::EnvironmentBudget as CheckerEnvironmentBudget;
pub use fln_checker::wire::DecodeBudget as CheckerDecodeBudget;
pub use fln_comp::fir::LoweringError;
use fln_comp::fir::ValueType;
use fln_comp::flbc::CallableResultOwnership;
pub use fln_comp::flbc::{CodecError, CodecLimits, ValidatedProgram};
use fln_comp::ingress::{
    FunctionBinding, IngressResource, IntrinsicBinding, LambdaBinding, LambdaRecursion,
};
pub mod ir;
mod runtime;
mod runtime_imports;
pub use fln_comp::ingress::{IngressError, IngressLimits, ScalarConstructorBinding};
pub use fln_core::diag::{
    DiagnosticChannel, DiagnosticColorPolicy, DiagnosticEpoch, DiagnosticFormat,
    DiagnosticFrontend, DiagnosticOrderPolicy, DiagnosticPathPolicy, ExitClass, ProjectionRefusal,
    ProjectionRequest, ProjectionSnapshot, RelatedSpan, Severity, StructuredDiagnostic,
    StructuredInconclusive, StructuredInternalFault,
};
pub use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal, NatLit};
pub use fln_core::level::Level;
pub use fln_core::mode::{
    BuildProfileId, CgsePolicyId, ClosureComponent, ContentRoot, DeterminismClass, EpochId, Mode,
    ReproducibilityProfile, TargetId,
};
pub use fln_core::name::{LeafView, Name};
pub use fln_core::options::{DataValue, KVMap};
pub use fln_core::outcome::{Inconclusive, InternalFault, Outcome};
pub use fln_elab::{
    DefinitionFrontendError, NatDefinitionFrontendError, seed::SeedEnvironmentError,
};
pub use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
pub use fln_env::environment::{DeclarationBudget, Environment};
pub use fln_env::module_apply::{
    AppliedExtensionRangeWitness, AppliedModulePayload, ExtensionPayload, ModuleApplyCheckpoint,
    ModuleApplyPrepareError, ModuleApplyState, ModuleApplyStateError, ModuleApplyTransactionId,
};
pub use fln_env::modules::{CancellationProbe, ModuleEpoch, ModuleGraph, ModuleId};
pub use fln_env::pmap::CollisionBudget;
pub use fln_hash::canon::CanonError as FlbcProductSidecarCodecError;
use fln_hash::canon::{CanonWriter, Canonical};
pub use fln_hash::product::{
    ClosureMaterialV1, FlbcProductSidecarV1, ProductSidecarBuildRefusal, ProductSidecarRefusal,
    StandardProductCoordinatesV1, flbc_product_root,
};
pub use fln_hash::root::LogicalRoot;
pub use fln_kernel::Declaration;
pub use fln_kernel::verdict::{Budget, EngineId, RejectClass};
pub use fln_olean::artifact::{
    ArtifactByteHash, ArtifactError, ArtifactIdentityPlane, ArtifactLimits, ArtifactMemberInput,
    ArtifactMemberRecord, ArtifactPointer, ArtifactPublication, ArtifactResource,
    ArtifactSemanticHash, ArtifactSetManifest, ArtifactSetRoot, ArtifactStore,
    ArtifactStoreDirectory, AtomicCreateError, AtomicCreateStep, BoundArtifactSet, InjectedIoError,
    PublicationControl, PublicationIoPoint, PublicationPoint, ResolvedArtifactSet,
    SCHEMA_ARTIFACT_SET_MANIFEST, StagedArtifactSet, artifact_byte_hash, artifact_semantic_hash,
    publish_file_atomic, publish_file_atomic_new,
};
#[cfg(test)]
use fln_olean::decl::DeclDecoder;
pub use fln_olean::decl::DeclError as OleanDeclarationError;
pub use fln_olean::format::{
    ILEAN_VERSION, OLEAN_ACCEPTED_VERSIONS, PIN_COMMIT as OLEAN_PIN_COMMIT,
    PIN_TAG as OLEAN_PIN_TAG, REGION_ALIGN as OLEAN_REGION_ALIGN,
};
pub use fln_olean::ilean::{
    Ilean, IleanBudget, IleanDeclInfo, IleanError, IleanImport, IleanLocation, IleanRefIdent,
    IleanRefInfo, decode_ilean, encode_ilean,
};
pub use fln_olean::ir::{IrDecl, IrDecodeError, IrDecodeLimits, IrModule};
pub use fln_olean::rebuild::RebuildReport as OleanRebuildReport;
use fln_olean::region::OleanView;
pub use fln_olean::region::{
    ModuleDataView as OleanModuleData, ModuleImport as OleanModuleImport, OleanHeader,
    RegionError as OleanRegionError, WalkBudget as OleanWalkBudget, WalkReport as OleanWalkReport,
};
pub use fln_olean::write::{
    EncodedExprRegion as EncodedOleanExprRegion, EncodedModule as EncodedOleanModule,
    ExprWriteReport as OleanExprWriteReport, ModuleWriteInput as OleanModuleWriteInput,
    ModuleWriteReport as OleanModuleWriteReport, OleanWriteHeader, WriteBudget as OleanWriteBudget,
    WriteError as OleanWriteError, WriteResource as OleanWriteResource,
    encode_expr_region as encode_olean_expr_region, encode_module as encode_olean_module,
};
pub use fln_parse::{
    DefinitionParseError, ParsedSourceCommand, PartitionedSourceModule, SourceCommandKind,
    parse_source_command, partition_source_module,
};
pub use fln_server::LspProjection;
pub use fln_verdict as verdict;
pub use fln_verdict::{
    BitblastSymbol, BoolBinaryOp, BoolExpr, BvBinaryOp, BvComparison, BvDecideCandidate,
    BvDecideCounterexample, BvDecideInconclusive, BvDecideInputAssignment, BvDecideInputValue,
    BvDecideInternalFault, BvDecideLimits, BvDecideRefusal, BvDecideRequest, BvDecideTelemetry,
    BvExpr, BvShiftOp, BvUnaryOp, UnsupportedBvOp,
};
use fln_vm::interpreter::{CommandExecutionContext, ExecutionCacheContext, InlineCaches};
pub use fln_vm::interpreter::{
    ExecutionLimits as VmExecutionLimits, ValueKind as VmValueKind, VmExit, nat_decimal,
    value_kind as vm_value_kind,
};
pub use source_evaluation::{
    EvaluationPresentation, EvaluationResultPresentation, IoEvaluationOutcome,
    IoEvaluationProjectionError,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

// The `.olean` import-admission council lives in `fln-admission` (bead
// `fln-import-reuse-composes-4ngt`), a crate that cannot reach the elaborator,
// compiler, VM or runtime. Every name it had here is still `fln::<name>`; the
// result records that carry a successor engine carry an `Engine` here.
use fln_admission::{
    Admitted, ArtifactReadings, ConstantReferenceCollectionError, ReadingCheck,
    collect_constant_references, display_names, merge_frontier_entry, plan_olean_declarations,
};
pub use fln_admission::{
    CHECKER_POLICY_SCHEMA, CheckedOleanModule, CheckerAgreement, CheckerContentDigest,
    CheckerExecutionLimits, CheckerHighRiskForm, CheckerPolicySummary, CheckerPolicyV1,
    CheckerRiskProfile, CheckerSelectionDecision, CheckerSelectionReason,
    DEFAULT_HIGH_RISK_K1_STEPS, DeclarationPolicyOutcome, DecodedOlean, EngineAdmissionError,
    EngineAdmissionLimits, FrontierAdmissionObserver, FrontierEstimateDirection,
    FrontierMemorySample, FrontierMemorySource, FrontierRunHooks, HostAllocationFailure,
    HostProcessMemorySource, IndependentReading, OleanCheckError, OleanCheckLimits,
    OleanCheckedDeclaration, OleanCompanionPart, OleanDecodeError, OleanDecodeLimits,
    OleanDecodeMemoryRetry, OleanFrontierEvent, OleanFrontierJobs, OleanFrontierMemoryAttribution,
    OleanFrontierMemoryRetry, OleanFrontierRow, OleanModuleInput, OleanModulePart,
    OleanModuleVerdict, PerDeclarationModuleCheck, PerDeclarationModuleOutcome, ProvisionalCounts,
    ProvisionalDeclarationUnit, ProvisionalDeclarationVerdict, ProvisionalEnvironment,
    ProvisionalFrontierRow, ProvisionalModuleVerdict, ProvisionalRootSummary, VerificationPolicy,
    check_decoded_olean_per_declaration, classify_blocked_eligibility, classify_declaration_risks,
    compute_root_dominators, declaration_content_digest, decode_olean_artifact,
    decode_olean_module_artifacts, decode_olean_module_input, install_host_allocation_failure_hook,
    olean_module_imports,
};
// Council internals that `fln`'s own unit tests still drive through an `Engine`.
#[cfg(test)]
use fln_admission::{
    ArtifactReadingsError, CheckerReading, FrontierAccepted, FrontierDone, FrontierEngines,
    FrontierJob, FrontierRetained, ReadingObjection, checked_olean_declaration, checker_name_text,
    decode_checker_name, decode_olean_module_input_with, decode_olean_module_inputs_using,
    frontier_base_of, frontier_error_verdict, frontier_guarded, olean_host_memory_refusal,
};

/// Authoritative result of checking every decoded declaration in one
/// standalone `.olean` ([`fln_admission::CheckedOlean`]).
pub type CheckedOlean = fln_admission::CheckedOlean<Engine>;
/// Atomic result of checking a closed set of named `.olean` modules
/// ([`fln_admission::CheckedOleanSet`]).
pub type CheckedOleanSet = fln_admission::CheckedOleanSet<Engine>;
/// Per-module result of checking a closed `.olean` set
/// ([`fln_admission::OleanFrontier`]).
pub type OleanFrontier<E = Engine> = fln_admission::OleanFrontier<E>;
/// Provisional Phase-1 + Phase-2 result of checking a closed `.olean` set past
/// inconclusive imports ([`fln_admission::ProvisionalFrontier`]).
pub type ProvisionalFrontier<E = Engine> = fln_admission::ProvisionalFrontier<E>;
/// The authoritative outputs of one completed admission-only transition
/// ([`fln_admission::DeclarationAdmission`]).
pub type DeclarationAdmission = fln_admission::DeclarationAdmission<Engine>;
/// One admission without its root transition ([`fln_admission::UnrootedAdmission`]).
type UnrootedAdmission = fln_admission::UnrootedAdmission<Engine>;

/// The checker's reading of `parts` (`[X.olean]`, or the module-system chain
/// `[X.olean, X.olean.server, X.olean.private]`), from their bytes alone:
/// [`fln_admission::independent_reading`], the reading the import council consults.
///
/// This stays a function of `fln`, not a re-export, because it is the root the linker
/// measures: `fln-conformance`'s `checker-reader-probe` references nothing else, and its
/// test refuses any `fln-core`, `fln-olean`, `fln-env`, `fln-rt` or `fln-kernel` function
/// the linker keeps reachable from here.
pub fn independent_reading(parts: &[&[u8]], limits: OleanDecodeLimits) -> IndependentReading {
    fln_admission::independent_reading(parts, limits)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibraryProjection {
    pub request: ProjectionRequest,
    pub disposition: ExitClass,
    pub semantic: ProjectionSnapshot,
}

pub fn project_diagnostics(
    request: ProjectionRequest,
    snapshot: &ProjectionSnapshot,
) -> Result<LibraryProjection, ProjectionRefusal> {
    request
        .validated_product_class()
        .map_err(ProjectionRefusal::Mode)?;
    if request.frontend != DiagnosticFrontend::Library {
        return Err(ProjectionRefusal::Frontend {
            expected: DiagnosticFrontend::Library,
            actual: request.frontend,
        });
    }
    if request.format != DiagnosticFormat::Typed {
        return Err(ProjectionRefusal::UnsupportedFormat {
            frontend: request.frontend,
            format: request.format,
        });
    }
    if request.channel != DiagnosticChannel::ReturnValue {
        return Err(ProjectionRefusal::UnsupportedChannel {
            frontend: request.frontend,
            channel: request.channel,
        });
    }
    if request.color != DiagnosticColorPolicy::Never {
        return Err(ProjectionRefusal::UnsupportedColor {
            frontend: request.frontend,
            color: request.color,
        });
    }
    Ok(LibraryProjection {
        request,
        disposition: snapshot.exit_class(),
        semantic: snapshot.clone(),
    })
}

/// Project one typed diagnostic snapshot to canonical LSP notifications.
///
/// This exposes Lantern's existing diagnostic adapter through the embeddable
/// product facade. It is a pure protocol projection, not a long-lived server,
/// transport loop, request parser, or claim that the broader LSP surface is
/// complete. Inconclusive and internal-fault snapshots remain on the distinct
/// `$/lean/diagnosticOutcome` channel defined by `fln-server`.
pub fn project_lsp_diagnostics(
    request: ProjectionRequest,
    snapshot: &ProjectionSnapshot,
) -> Result<LspProjection, ProjectionRefusal> {
    fln_server::project(request, snapshot)
}

/// Independent resource ceilings for canonical FLBC decoding and execution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FlbcExecutionLimits {
    pub codec: CodecLimits,
    pub vm: VmExecutionLimits,
}

/// Owned projection of the simple closed values supported by the current
/// source facade.
///
/// A scalar is intentionally not labeled `Nat` here: canonical FLBC can carry
/// other scalar conventions, while the source frontend is what proves its own
/// result type. A nonnegative mpz is projected to exact decimal text without
/// assuming whether its source type was `Nat` or `Int`, so an
/// arbitrary-precision source `Nat` is not narrowed through `usize`. Heap
/// values other than positive mpz and `String` are outside this projection and
/// return `Ok(None)` from [`closed_vm_value`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedVmValue {
    Scalar(usize),
    NonnegativeMpz(String),
    String(String),
}

/// A returned runtime value claimed to be a `String` but violated Marrow's
/// public String representation, or a non-returning exit sent to the value
/// projector.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedVmValueError {
    NonReturningExit,
    InconsistentStringHeader,
    StringMissingTrailingNul,
    StringSizeExceedsBuffer { size: usize, buffer: usize },
    StringPayloadIsNotUtf8,
    InvalidFloatRepresentation { source_type: &'static str },
}

impl fmt::Display for ClosedVmValueError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonReturningExit => {
                formatter.write_str("non-returning VM exit has no closed return value")
            }
            Self::InconsistentStringHeader => {
                formatter.write_str("returned String header is inconsistent")
            }
            Self::StringMissingTrailingNul => {
                formatter.write_str("returned String did not contain its required trailing NUL")
            }
            Self::StringSizeExceedsBuffer { size, buffer } => write!(
                formatter,
                "returned String size {size} exceeded its {buffer}-byte runtime buffer"
            ),
            Self::StringPayloadIsNotUtf8 => {
                formatter.write_str("returned String payload was not UTF-8")
            }
            Self::InvalidFloatRepresentation { source_type } => write!(
                formatter,
                "returned {source_type} did not use its boxed scalar representation"
            ),
        }
    }
}

impl std::error::Error for ClosedVmValueError {}

/// The exact bits of a typed source floating-point result. Keeping the bits
/// preserves signed zero and allows stable equality even for NaN results.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosedFloatValue {
    Float(u64),
    Float32(u32),
}

impl fmt::Display for ClosedFloatValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let value = match *self {
            Self::Float(bits) => f64::from_bits(bits),
            Self::Float32(bits) => f64::from(f32::from_bits(bits)),
        };
        if value.is_nan() {
            formatter.write_str("NaN")
        } else {
            write!(formatter, "{value:.6}")
        }
    }
}

/// Project a floating-point result using its checked source runtime type.
///
/// Float boxes share their physical layout with other scalar boxes; the
/// untyped [`closed_vm_value`] therefore deliberately does not guess their
/// type. Pass the `runtime_type` carried by a source execution here. Unknown
/// types return `Ok(None)` and malformed boxes return a typed error.
pub fn closed_float_value(
    runtime_type: &Expr,
    exit: &VmExit,
) -> Result<Option<ClosedFloatValue>, ClosedVmValueError> {
    let ExprNode::Const { name, levels } = runtime_type.node() else {
        return Ok(None);
    };
    if !levels.is_empty() {
        return Ok(None);
    }
    let width = if name == &Name::from_components(["Float"]) {
        FloatWidth::Binary64
    } else if name == &Name::from_components(["Float32"]) {
        FloatWidth::Binary32
    } else {
        return Ok(None);
    };
    width.project(exit).map(Some)
}

#[derive(Debug, Clone, Copy)]
enum FloatWidth {
    Binary32,
    Binary64,
}

impl FloatWidth {
    fn project(self, exit: &VmExit) -> Result<ClosedFloatValue, ClosedVmValueError> {
        let VmExit::Returned(returned) = exit else {
            return Err(ClosedVmValueError::NonReturningExit);
        };
        let value = &returned.value;
        let error = ClosedVmValueError::InvalidFloatRepresentation {
            source_type: match self {
                Self::Binary32 => "Float32",
                Self::Binary64 => "Float",
            },
        };
        if value.is_scalar() || value.header().tag != 0 || value.header().other != 0 {
            return Err(error);
        }
        match self {
            Self::Binary32 => value.try_ctor_scalar_u32(0).map(ClosedFloatValue::Float32),
            Self::Binary64 => value.try_ctor_scalar_u64(0).map(ClosedFloatValue::Float),
        }
        .ok_or(error)
    }
}

/// Copy one returned scalar, nonnegative mpz, or String out of Marrow's runtime
/// representation.
///
/// This is the value-level companion to [`execute_flbc_artifact`]. It keeps
/// embedders from depending on the ABI String header and trailing-NUL rules.
/// Other valid runtime object kinds return `Ok(None)` and remain available via
/// the original [`VmExit`] for callers with a richer domain decoder.
pub fn closed_vm_value(exit: &VmExit) -> Result<Option<ClosedVmValue>, ClosedVmValueError> {
    let VmExit::Returned(returned) = exit else {
        return Err(ClosedVmValueError::NonReturningExit);
    };
    closed_obj_value(&returned.value)
}

/// [`closed_vm_value`] for one runtime object, returned or nested in one.
fn closed_obj_value(value: &fln_rt::obj::Obj) -> Result<Option<ClosedVmValue>, ClosedVmValueError> {
    if value.is_scalar() {
        return Ok(Some(ClosedVmValue::Scalar(value.unbox())));
    }
    if vm_value_kind(value) == VmValueKind::Mpz {
        return Ok(nat_decimal(value).map(ClosedVmValue::NonnegativeMpz));
    }
    if vm_value_kind(value) != VmValueKind::String {
        return Ok(None);
    }

    // `string_view` asserts. This door is embedder-facing: a hostile
    // header must be a typed `ClosedVmValueError`, never a process death.
    let Some((size, _, _, bytes)) = value.try_string_view() else {
        return Err(ClosedVmValueError::InconsistentStringHeader);
    };
    let Some(content_size) = size.checked_sub(1) else {
        return Err(ClosedVmValueError::StringMissingTrailingNul);
    };
    if size > bytes.len() {
        return Err(ClosedVmValueError::StringSizeExceedsBuffer {
            size,
            buffer: bytes.len(),
        });
    }
    if bytes.get(content_size) != Some(&0) {
        return Err(ClosedVmValueError::StringMissingTrailingNul);
    }
    let content = std::str::from_utf8(&bytes[..content_size])
        .map_err(|_| ClosedVmValueError::StringPayloadIsNotUtf8)?;
    Ok(Some(ClosedVmValue::String(content.to_owned())))
}

/// How a closed result is read, decided by its source type: `Nat`, `String`, `Bool`, or a
/// `List` of one of these, nested to any depth. A list cannot be read without its type, since
/// `List.nil` and the `Nat` zero are the same boxed scalar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedValueShape {
    Nat,
    String,
    Bool,
    List(Box<ClosedValueShape>),
}

/// A closed result read under a [`ClosedValueShape`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedShapedValue {
    /// Exact decimal digits.
    Nat(String),
    String(String),
    Bool(bool),
    List(Vec<ClosedShapedValue>),
}

/// Why a returned value could not be read under its shape. Distinct from
/// [`ClosedVmValueError`], whose String rules the leaves still apply.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedShapedValueError {
    Value(ClosedVmValueError),
    /// The value is not the shape's runtime representation: for example a `List` cell that is
    /// neither the boxed `List.nil` nor a two-field `List.cons` constructor, or a `Bool` scalar
    /// other than 0 or 1.
    Representation {
        expected: &'static str,
    },
    /// More cells and leaves than the caller allows.
    TooLarge {
        limit: usize,
    },
}

impl fmt::Display for ClosedShapedValueError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value(error) => error.fmt(formatter),
            Self::Representation { expected } => {
                write!(formatter, "returned value is not a runtime {expected}")
            }
            Self::TooLarge { limit } => {
                write!(
                    formatter,
                    "returned value has more than {limit} cells and leaves"
                )
            }
        }
    }
}

impl std::error::Error for ClosedShapedValueError {}

/// Read a returned value under `shape`, visiting at most `max_nodes` list cells and leaves.
/// Iterative: neither a long list nor a deeply nested one recurses on the host stack.
/// `List.nil` is the boxed scalar 0 (the Marrow ABI's form) or a fieldless constructor object
/// with tag 0 (the form Golem's compiled code builds, measured 2026-10-06), and `List.cons h t`
/// a constructor object with tag 1 and exactly the two object fields `h` and `t`; anything else
/// is a typed refusal.
pub fn closed_vm_shaped_value(
    exit: &VmExit,
    shape: &ClosedValueShape,
    max_nodes: usize,
) -> Result<ClosedShapedValue, ClosedShapedValueError> {
    enum Task<'a> {
        Read(fln_rt::obj::Obj, &'a ClosedValueShape),
        Collect(usize),
    }
    let VmExit::Returned(returned) = exit else {
        return Err(ClosedShapedValueError::Value(
            ClosedVmValueError::NonReturningExit,
        ));
    };
    let mut budget = max_nodes;
    let mut spend = || {
        budget = budget
            .checked_sub(1)
            .ok_or(ClosedShapedValueError::TooLarge { limit: max_nodes })?;
        Ok::<(), ClosedShapedValueError>(())
    };
    let mut tasks = vec![Task::Read(returned.value.clone_ref(), shape)];
    let mut values: Vec<ClosedShapedValue> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Read(value, ClosedValueShape::List(element)) => {
                let mut heads = Vec::new();
                let mut cell = value;
                loop {
                    spend()?;
                    if cell.is_scalar() {
                        if cell.unbox() != 0 {
                            return Err(ClosedShapedValueError::Representation {
                                expected: "List",
                            });
                        }
                        break;
                    }
                    // Golem's compiled code also builds `List.nil` as a fieldless tag-0 object.
                    if vm_value_kind(&cell) == VmValueKind::Ctor(0) && cell.header().other == 0 {
                        break;
                    }
                    let cons = vm_value_kind(&cell) == VmValueKind::Ctor(1)
                        && cell.try_ctor_child(2).is_none();
                    let (Some(head), Some(tail), true) =
                        (cell.try_ctor_child(0), cell.try_ctor_child(1), cons)
                    else {
                        return Err(ClosedShapedValueError::Representation { expected: "List" });
                    };
                    heads.push(head);
                    cell = tail;
                }
                tasks.push(Task::Collect(heads.len()));
                for head in heads.into_iter().rev() {
                    tasks.push(Task::Read(head, element));
                }
            }
            Task::Read(value, leaf) => {
                spend()?;
                let read = closed_obj_value(&value).map_err(ClosedShapedValueError::Value)?;
                values.push(match (leaf, read) {
                    (ClosedValueShape::Nat, Some(ClosedVmValue::Scalar(n))) => {
                        ClosedShapedValue::Nat(n.to_string())
                    }
                    (ClosedValueShape::Nat, Some(ClosedVmValue::NonnegativeMpz(digits))) => {
                        ClosedShapedValue::Nat(digits)
                    }
                    (ClosedValueShape::String, Some(ClosedVmValue::String(text))) => {
                        ClosedShapedValue::String(text)
                    }
                    (ClosedValueShape::Bool, Some(ClosedVmValue::Scalar(0))) => {
                        ClosedShapedValue::Bool(false)
                    }
                    (ClosedValueShape::Bool, Some(ClosedVmValue::Scalar(1))) => {
                        ClosedShapedValue::Bool(true)
                    }
                    (ClosedValueShape::Nat, _) => {
                        return Err(ClosedShapedValueError::Representation { expected: "Nat" });
                    }
                    (ClosedValueShape::String, _) => {
                        return Err(ClosedShapedValueError::Representation { expected: "String" });
                    }
                    (ClosedValueShape::Bool, _) => {
                        return Err(ClosedShapedValueError::Representation { expected: "Bool" });
                    }
                    // List shapes are read by the arm above; this one only completes the match.
                    (ClosedValueShape::List(_), _) => {
                        return Err(ClosedShapedValueError::Representation { expected: "List" });
                    }
                });
            }
            Task::Collect(count) => {
                let start = values
                    .len()
                    .checked_sub(count)
                    .ok_or(ClosedShapedValueError::Representation { expected: "List" })?;
                let items = values.split_off(start);
                values.push(ClosedShapedValue::List(items));
            }
        }
    }
    match (values.pop(), values.is_empty()) {
        (Some(value), true) => Ok(value),
        _ => Err(ClosedShapedValueError::Representation {
            expected: "closed value",
        }),
    }
}

/// Validates and executes one canonical FLBC artifact through Golem.
///
/// Malformed or over-budget bytes are refused before execution. A valid
/// artifact that exhausts a VM resource returns a typed non-answer. This door
/// executes code only: it does not admit declarations, prove compiler
/// provenance, or advance an [`Engine`] snapshot.
pub fn execute_flbc_artifact(
    artifact: &[u8],
    options: &KVMap,
    limits: FlbcExecutionLimits,
) -> Result<Outcome<VmExit>, CodecError> {
    let executable = fln_comp::flbc::decode_canonical(artifact, limits.codec)?;
    Ok(execute_golem_with_options(&executable, options, limits.vm))
}

/// Canonical bytes of one already-built FLBC product sidecar.
pub fn encode_flbc_product_sidecar(sidecar: &FlbcProductSidecarV1) -> Vec<u8> {
    sidecar.to_canonical_bytes()
}

/// Decode and structurally validate one FLBC product sidecar.
pub fn decode_flbc_product_sidecar(
    bytes: &[u8],
) -> Result<FlbcProductSidecarV1, FlbcProductSidecarCodecError> {
    FlbcProductSidecarV1::from_canonical_bytes(bytes)
}

/// Failure to derive the current bounded source runner's standard product closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceRunSidecarBuildError {
    EmptyExecutionBatch,
    SourceProgramInputs { reason: &'static str },
    UnsupportedTarget { target: String },
    Closure(ProductSidecarBuildRefusal),
}

impl std::fmt::Display for SourceRunSidecarBuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyExecutionBatch => {
                f.write_str("cannot bind a sidecar to an empty execution batch")
            }
            Self::SourceProgramInputs { reason } => {
                write!(f, "cannot bind the source program inputs: {reason}")
            }
            Self::UnsupportedTarget { target } => {
                write!(
                    f,
                    "the source-run product sidecar has no registered target for {target}"
                )
            }
            Self::Closure(refusal) => refusal.fmt(f),
        }
    }
}

/// Failure to bind a sidecar to actual bytes and the current bounded source runner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceRunSidecarVerificationError {
    Codec(FlbcProductSidecarCodecError),
    UnsupportedTarget { target: String },
    Binding(ProductSidecarRefusal),
}

impl std::fmt::Display for SourceRunSidecarVerificationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Codec(error) => error.fmt(f),
            Self::UnsupportedTarget { target } => {
                write!(
                    f,
                    "the source-run product sidecar has no registered target for {target}"
                )
            }
            Self::Binding(refusal) => refusal.fmt(f),
        }
    }
}

/// Typed refusal from the public pinned `.olean` rebuild path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OleanRebuildError {
    /// The artifact, or a module chain's parts together, exceed the byte bound.
    ArtifactTooLarge { bytes: usize, limit: usize },
    /// A standalone artifact refused by the region rebuild.
    Region(OleanRegionError),
    /// One part of a module chain refused by the region rebuild, in the
    /// address space of the parts loaded before it.
    PartRegion {
        part: OleanModulePart,
        error: OleanRegionError,
    },
    /// `part` was supplied without `missing`, a part the Reference loads
    /// before it. A companion stores pointers into its predecessors, so it
    /// cannot be rebuilt without them.
    MissingPredecessor {
        part: OleanModulePart,
        missing: OleanModulePart,
    },
    /// `part`'s fixed header is not the pinned toolchain's: its `flags`,
    /// `githash` or `lean_version` differ (bead `fln-fur.1`). A standalone
    /// artifact is named [`OleanModulePart::Exported`]. The rebuild re-derives
    /// these fields from their parsed values, so without this a forged header
    /// rebuilds byte-identically and is reported as verified.
    HeaderNotPinned {
        part: OleanModulePart,
        mismatch: fln_olean::pin::HeaderPinMismatch,
    },
}

/// Refuse a part the pinned toolchain did not write before re-deriving it, in
/// the order every pinned decode door uses: the envelope first, so a malformed
/// file is still refused as itself, then the header. `region` maps an envelope
/// refusal to the caller's error shape.
fn require_pinned_rebuild_header(
    bytes: &[u8],
    part: OleanModulePart,
    region: impl FnOnce(OleanRegionError) -> OleanRebuildError,
) -> Result<(), OleanRebuildError> {
    OleanView::parse(bytes).map_err(region)?;
    fln_olean::pin::check_pinned_header(bytes)
        .map_err(|mismatch| OleanRebuildError::HeaderNotPinned { part, mismatch })
}

impl fmt::Display for OleanRebuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ArtifactTooLarge { bytes, limit } => {
                write!(f, ".olean artifact has {bytes} bytes; limit is {limit}")
            }
            Self::Region(error) => write!(f, ".olean rebuild: {error}"),
            Self::PartRegion { part, error } => write!(f, "{part} rebuild: {error}"),
            Self::MissingPredecessor { part, missing } => write!(
                f,
                "{part} cannot be rebuilt without its predecessor {missing}, the part \
                 it was compacted after"
            ),
            Self::HeaderNotPinned { part, mismatch } => {
                write!(f, "incompatible {part} header: {mismatch}")
            }
        }
    }
}

impl std::error::Error for OleanRebuildError {}

impl OleanRebuildError {
    /// Whether this refusal is solely an explicit byte/object budget rather
    /// than malformed or incomplete input.
    pub const fn is_resource_exhaustion(&self) -> bool {
        matches!(
            self,
            Self::ArtifactTooLarge { .. }
                | Self::Region(
                    OleanRegionError::BudgetExhausted { .. }
                        | OleanRegionError::PayloadBudgetExhausted { .. }
                )
                | Self::PartRegion {
                    error: OleanRegionError::BudgetExhausted { .. }
                        | OleanRegionError::PayloadBudgetExhausted { .. },
                    ..
                }
        )
    }
}

impl From<OleanRegionError> for OleanRebuildError {
    fn from(error: OleanRegionError) -> Self {
        Self::Region(error)
    }
}

/// Re-derive a pinned `.olean` artifact from its parsed object graph.
///
/// This is the bounded embeddable door over Grimoire's read-to-rebuild lane.
/// It reconstructs every understood structural byte from semantic fields and
/// copies only declared content classes. Callers compare the returned bytes to
/// the input and inspect the accounting report. It is not fresh `.olean`
/// emission and does not resolve imports or kernel-check declarations.
///
/// The artifact must be a standalone region. A module-system companion
/// (`.olean.server`, `.olean.private`) points into the parts written before
/// it and is refused here; rebuild it with [`rebuild_olean_module_artifacts`].
///
/// A header the pinned toolchain did not write is refused as
/// [`OleanRebuildError::HeaderNotPinned`] before anything is rebuilt.
pub fn rebuild_olean_artifact(
    artifact: &[u8],
    max_bytes: usize,
) -> Result<(Vec<u8>, OleanRebuildReport), OleanRebuildError> {
    if artifact.len() > max_bytes {
        return Err(OleanRebuildError::ArtifactTooLarge {
            bytes: artifact.len(),
            limit: max_bytes,
        });
    }
    require_pinned_rebuild_header(
        artifact,
        OleanModulePart::Exported,
        OleanRebuildError::Region,
    )?;
    fln_olean::rebuild::rebuild(artifact).map_err(OleanRebuildError::from)
}

/// The physical parts of one module image handed to
/// [`rebuild_olean_module_artifacts`]. The exported `.olean` is required; a
/// companion is supplied only when the caller has it.
#[derive(Debug, Clone, Copy)]
pub struct OleanModuleParts<'a> {
    pub exported: &'a [u8],
    pub server: Option<&'a [u8]>,
    pub private: Option<&'a [u8]>,
}

/// One re-derived physical part of a module image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OleanPartRebuild {
    pub part: OleanModulePart,
    pub bytes: Vec<u8>,
    pub report: OleanRebuildReport,
}

/// Re-derive every supplied part of one module image, in load order.
///
/// This is [`rebuild_olean_artifact`]'s door for module-system chains. Each
/// part is rebuilt in the address space the Reference loads it in: the
/// exported part alone, `.olean.server` against the exported part, and
/// `.olean.private` against both. Bytes a part owns are re-derived exactly as
/// for a standalone image; a pointer into an earlier part is re-derived from
/// its validated address there, and the object it names is left to the part
/// that owns it. The result has one entry per supplied part, in load order, and
/// the caller compares each entry's bytes with that part's input.
///
/// Supplied parts must be a load-order prefix, the shape the Reference's
/// `readModuleDataParts` accepts: a private part without the server part is
/// [`OleanRebuildError::MissingPredecessor`]. `max_bytes` bounds the supplied
/// parts together and is checked before any parsing. A region refusal names
/// the part it came from, and the first refusal in load order stops the
/// rebuild. Like [`rebuild_olean_artifact`], this is not fresh emission, does
/// not resolve imports or kernel-check declarations, and does not establish
/// that the parts came from one build. Every part's header is held to the pin
/// before that part is rebuilt, and a refusal names the part
/// ([`OleanRebuildError::HeaderNotPinned`]).
pub fn rebuild_olean_module_artifacts(
    parts: OleanModuleParts<'_>,
    max_bytes: usize,
) -> Result<Vec<OleanPartRebuild>, OleanRebuildError> {
    if parts.private.is_some() && parts.server.is_none() {
        return Err(OleanRebuildError::MissingPredecessor {
            part: OleanModulePart::Private,
            missing: OleanModulePart::Server,
        });
    }
    let supplied: Vec<(OleanModulePart, &[u8])> = [
        (OleanModulePart::Exported, Some(parts.exported)),
        (OleanModulePart::Server, parts.server),
        (OleanModulePart::Private, parts.private),
    ]
    .into_iter()
    .filter_map(|(part, bytes)| bytes.map(|bytes| (part, bytes)))
    .collect();
    let bytes = supplied
        .iter()
        .try_fold(0_usize, |total, (_, bytes)| total.checked_add(bytes.len()))
        .ok_or(OleanRebuildError::ArtifactTooLarge {
            bytes: usize::MAX,
            limit: max_bytes,
        })?;
    if bytes > max_bytes {
        return Err(OleanRebuildError::ArtifactTooLarge {
            bytes,
            limit: max_bytes,
        });
    }
    // Each part sees exactly the parts loaded before it, never itself or a
    // later one.
    let mut loaded: Vec<&[u8]> = Vec::with_capacity(supplied.len());
    let mut rebuilt = Vec::with_capacity(supplied.len());
    for (part, bytes) in supplied {
        require_pinned_rebuild_header(bytes, part, |error| OleanRebuildError::PartRegion {
            part,
            error,
        })?;
        let (part_bytes, report) = fln_olean::rebuild::rebuild_with_dependencies(bytes, &loaded)
            .map_err(|error| OleanRebuildError::PartRegion { part, error })?;
        rebuilt.push(OleanPartRebuild {
            part,
            bytes: part_bytes,
            report,
        });
        loaded.push(bytes);
    }
    Ok(rebuilt)
}

/// Why a pinned-format `.ir` file could not be read as IR declarations.
#[derive(Debug)]
pub enum IrArtifactError {
    /// The compacted region or its extension entries could not be opened.
    Container {
        phase: &'static str,
        error: OleanRegionError,
    },
    /// The container opened and an entry is not a well-formed declaration.
    Decode(IrDecodeError),
}

impl IrArtifactError {
    /// A budget ran out. This says nothing about whether the file is well formed.
    pub fn is_resource(&self) -> bool {
        match self {
            Self::Container {
                error:
                    OleanRegionError::BudgetExhausted { .. }
                    | OleanRegionError::PayloadBudgetExhausted { .. },
                ..
            } => true,
            Self::Container { .. } => false,
            Self::Decode(error) => error.is_resource(),
        }
    }
}

impl std::fmt::Display for IrArtifactError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Container { phase, error } => write!(formatter, "{phase}: {error}"),
            Self::Decode(error) => write!(formatter, "decode: {error}"),
        }
    }
}

impl std::error::Error for IrArtifactError {}

/// Decode the compiled declarations stored in one `.ir` file of the pinned
/// Reference epoch: the file a module's compiled code is written to beside its
/// `.olean`.
///
/// `max_bytes` is the caller's allowance for the file. Each declaration is
/// captured as a standalone region, so a graph two declarations share is
/// counted once for each; the cumulative capture allowance is therefore 64
/// times `max_bytes`, and still a bound.
///
/// This reads. It executes nothing, admits nothing, and does not establish that
/// any declaration it returns can be run.
pub fn decode_ir_artifact(artifact: &[u8], max_bytes: usize) -> Result<IrModule, IrArtifactError> {
    let capture = max_bytes.saturating_mul(64);
    let view = OleanView::parse(artifact).map_err(|error| IrArtifactError::Container {
        phase: "container",
        error,
    })?;
    let blocks = view
        .extension_payloads(OleanWalkBudget::default(), capture)
        .map_err(|error| IrArtifactError::Container {
            phase: "entries",
            error,
        })?;
    fln_olean::ir::decode_ir(
        &blocks,
        IrDecodeLimits {
            max_bytes: capture,
            ..IrDecodeLimits::default()
        },
    )
    .map_err(IrArtifactError::Decode)
}

/// Caller-supplied bounds for one proof-producing bitvector decision and its
/// publication into an immutable [`Engine`] successor.
///
/// Verdict and the facade council have separate kernel budgets because the
/// exact reflected theorem is deliberately checked on both authority paths.
/// [`Self::new`] initializes both from one calibrated native-stack budget;
/// callers can then tighten either phase independently.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EngineBvDecideLimits {
    pub verdict: BvDecideLimits,
    pub admission: EngineAdmissionLimits,
}

impl EngineBvDecideLimits {
    pub fn new(kernel: Budget) -> Self {
        let mut verdict = BvDecideLimits::default();
        verdict.reflection.kernel = kernel;
        Self {
            verdict,
            admission: EngineAdmissionLimits::new(kernel),
        }
    }
}

/// A completed theorem publication that survived Verdict's proof replay and
/// the embeddable facade's independent-checker council.
#[derive(Debug)]
pub struct EngineBvDecidePublication {
    pub engine: Engine,
    pub verdict: BvDecideCandidate,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    pub checker: CheckerAgreement,
}

/// A resource or cancellation stop in either authority path. It is never a
/// negative theorem verdict and carries no successor engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineBvDecideInconclusive {
    Verdict(BvDecideInconclusive),
    Admission(Inconclusive),
}

/// An invariant failure in either authority path. It carries no successor
/// engine or partially reviewed publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineBvDecideInternalFault {
    Verdict(BvDecideInternalFault),
    Admission(InternalFault),
}

/// Disjoint terminal classes for the embeddable `bv_decide` door.
///
/// Only [`Self::Proved`] contains an engine successor. In particular, a SAT
/// counterexample is a completed negative answer about the proposition but has
/// no declaration-publication authority.
#[derive(Debug)]
#[must_use]
pub enum EngineBvDecideOutcome {
    Proved(Box<EngineBvDecidePublication>),
    Counterexample(Box<BvDecideCounterexample>),
    Refused(BvDecideRefusal),
    Inconclusive(EngineBvDecideInconclusive),
    InternalFault(EngineBvDecideInternalFault),
}

impl EngineBvDecideOutcome {
    pub const fn publication(&self) -> Option<&EngineBvDecidePublication> {
        match self {
            Self::Proved(publication) => Some(publication),
            Self::Counterexample(_)
            | Self::Refused(_)
            | Self::Inconclusive(_)
            | Self::InternalFault(_) => None,
        }
    }

    pub const fn counterexample(&self) -> Option<&BvDecideCounterexample> {
        match self {
            Self::Counterexample(counterexample) => Some(counterexample),
            Self::Proved(_) | Self::Refused(_) | Self::Inconclusive(_) | Self::InternalFault(_) => {
                None
            }
        }
    }
}

/// A completed integration refusal. Verdict's domain refusals remain inside
/// [`EngineBvDecideOutcome`]; these variants mean its non-authoritative
/// candidate could not pass the facade publication door.
#[derive(Debug)]
pub enum EngineBvDecideError {
    CandidateTheoremMismatch { expected: Name, actual: Name },
    Admission(EngineAdmissionError),
}

impl fmt::Display for EngineBvDecideError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CandidateTheoremMismatch { expected, actual } => write!(
                formatter,
                "Verdict returned candidate {} for requested theorem {}",
                actual.to_display_string(),
                expected.to_display_string()
            ),
            Self::Admission(error) => {
                write!(
                    formatter,
                    "facade council refused Verdict publication: {error}"
                )
            }
        }
    }
}

impl std::error::Error for EngineBvDecideError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Admission(error) => Some(error),
            Self::CandidateTheoremMismatch { .. } => None,
        }
    }
}

/// One immutable embeddable engine snapshot.
///
/// The live source constructors seed only the declarations needed by their
/// bounded frontends: opaque `Nat : Sort 1`, or exact Nat/String type rows plus
/// the pin-shaped Bool block and checked scalar extern signatures. Neither seed
/// is the real Prelude. Successful admission or execution returns a new
/// `Engine` snapshot containing the published declaration; the receiver is
/// never mutated.
/// Configurable builder for embeddable [`Engine`] sessions (plan §17.2).
///
/// Follows bead `franken_lean-7kc`: toolchain epoch, semantic mode,
/// reproducibility profile, options, and admission/execution limits are explicit
/// configuration inputs.
#[derive(Debug, Clone, PartialEq)]
pub struct EngineBuilder {
    epoch: ModuleEpoch,
    mode: Mode,
    reproducibility: ReproducibilityProfile,
    options: KVMap,
    admission_limits: Option<EngineAdmissionLimits>,
    execution_limits: Option<EngineExecutionLimits>,
}

impl EngineBuilder {
    /// Create a new builder configured with the toolchain's pinned epoch,
    /// standard sound mode, standard reproducibility, and empty options.
    pub fn new() -> Self {
        Self {
            epoch: ModuleEpoch::new(OLEAN_PIN_TAG, OLEAN_PIN_COMMIT),
            mode: Mode::DEFAULT,
            reproducibility: ReproducibilityProfile::Standard,
            options: KVMap::new(),
            admission_limits: None,
            execution_limits: None,
        }
    }

    /// Set the toolchain epoch against which modules and artifacts are validated.
    pub fn toolchain_epoch(mut self, epoch: ModuleEpoch) -> Self {
        self.epoch = epoch;
        self
    }

    /// Set the semantic mode (Faithful, Sound, or Frontier).
    pub fn mode(mut self, mode: Mode) -> Self {
        self.mode = mode;
        self
    }

    /// Set the reproducibility profile (Standard or Certified).
    pub fn reproducibility(mut self, profile: ReproducibilityProfile) -> Self {
        self.reproducibility = profile;
        self
    }

    /// Set the options participating in the environment's logical root.
    pub fn options(mut self, options: KVMap) -> Self {
        self.options = options;
        self
    }

    /// Set caller-supplied admission bounds.
    pub fn admission_limits(mut self, limits: EngineAdmissionLimits) -> Self {
        self.admission_limits = Some(limits);
        self
    }

    /// Set caller-supplied execution bounds.
    pub fn execution_limits(mut self, limits: EngineExecutionLimits) -> Self {
        self.execution_limits = Some(limits);
        self
    }

    /// Set both admission and execution limits from an explicit kernel budget.
    pub fn kernel_budget(mut self, budget: Budget) -> Self {
        self.admission_limits = Some(EngineAdmissionLimits::new(budget));
        self.execution_limits = Some(EngineExecutionLimits::new(budget));
        self
    }

    /// The configured toolchain epoch.
    pub fn epoch(&self) -> &ModuleEpoch {
        &self.epoch
    }

    /// The configured semantic mode.
    pub fn get_mode(&self) -> Mode {
        self.mode
    }

    /// The configured reproducibility profile.
    pub fn get_reproducibility(&self) -> ReproducibilityProfile {
        self.reproducibility
    }

    /// The configured options map.
    pub fn get_options(&self) -> &KVMap {
        &self.options
    }

    /// The configured admission limits, if set.
    pub fn get_admission_limits(&self) -> Option<EngineAdmissionLimits> {
        self.admission_limits
    }

    /// The configured execution limits, if set.
    pub fn get_execution_limits(&self) -> Option<EngineExecutionLimits> {
        self.execution_limits
    }

    /// Construct an empty engine with an empty environment.
    pub fn build_empty(&self) -> Engine {
        Engine {
            environment: Environment::new(),
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            checked_runtime_imports: None,
            imported_module_dependencies: std::sync::Arc::default(),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            epoch: self.epoch.clone(),
            mode: self.mode,
            reproducibility: self.reproducibility,
            options: self.options.clone(),
        }
    }

    /// Attach the configured engine facade to an existing immutable environment.
    pub fn build_from_environment(&self, environment: Environment) -> Engine {
        Engine {
            environment,
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            checked_runtime_imports: None,
            imported_module_dependencies: std::sync::Arc::default(),
            // An environment of unknown provenance runs no opaque value.
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            epoch: self.epoch.clone(),
            mode: self.mode,
            reproducibility: self.reproducibility,
            options: self.options.clone(),
        }
    }

    /// Attach the configured engine facade to an applied module state,
    /// adopting its committed environment, epoch, and options (supplemented by
    /// any non-empty builder options) while preserving the builder's mode and
    /// reproducibility profile.
    pub fn build_from_module_state(&self, state: &ModuleApplyState) -> Engine {
        let mut options = state.options().clone();
        for (k, v) in self.options.entries() {
            options.insert(k.clone(), v.clone());
        }
        Engine {
            environment: state.environment().clone(),
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            checked_runtime_imports: None,
            imported_module_dependencies: std::sync::Arc::default(),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            epoch: state.graph().epoch().clone(),
            mode: self.mode,
            reproducibility: self.reproducibility,
            options,
        }
    }

    /// Construct a bounded Nat-seed engine using the specified admission limits.
    pub fn build_with_nat_seed(
        &self,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Engine>, EngineAdmissionError> {
        self.build_empty()
            .admit_declaration(
                fln_elab::seed::nat_seed_declaration(),
                &self.options,
                limits,
            )
            .map(|outcome| outcome.map_complete(|admission| admission.engine))
    }

    /// Construct a bounded Nat-seed engine using configured or default calibrated limits.
    pub fn build_nat_seed(&self) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let limits = self.admission_limits.unwrap_or_else(|| {
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
        });
        self.build_with_nat_seed(limits)
    }

    /// Construct a bounded source-seed engine using the specified admission limits.
    ///
    /// The seed's constants carry the pin's `protected` marks (bead `fln-8xz8`): a
    /// headerless file is checked against this seed rather than an imported closure,
    /// so without them `open Nat` would make the pin's protected `Nat.add` available
    /// as `add`. The marks are the generated `fln_elab::seed::protected` table, one
    /// journal entry, as one imported module's tags are.
    pub fn build_with_source_seed(
        &self,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let mut engine = match self.build_unmarked_source_seed(limits)? {
            Outcome::Complete(engine) => engine,
            other => return Ok(other),
        };
        let protected = fln_elab::seed::protected::seed_protected_names().map_err(|_| {
            EngineAdmissionError::UnexpectedPublication {
                detail: "source seed protected table is malformed",
            }
        })?;
        engine.environment =
            fln_elab::protected_names::register_module(&engine.environment, &protected).map_err(
                |_| EngineAdmissionError::UnexpectedPublication {
                    detail: "source seed protected registration failed",
                },
            )?;
        Ok(Outcome::Complete(engine))
    }

    /// The source seed's constants and registrations, without the `protected` marks:
    /// what `scripts/extract/gen_seed_protected.sh` asks the pin about, so a seed that
    /// gained or lost constants can still be listed for regeneration.
    fn build_unmarked_source_seed(
        &self,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let mut engine = self.build_empty();
        for declaration in fln_elab::seed::source_seed_declarations() {
            let admission = engine.admit_declaration(declaration, &self.options, limits)?;
            match admission {
                Outcome::Complete(admission) => engine = admission.engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        // The function dictionaries are instance-reducible. The pin's
        // generated recursion helpers are reducible, except the
        // matcher and Nat.add itself, which are implicit_reducible. Their
        // Abbrev hints alone must not override the effective source status.
        for (name, status) in [
            (
                "Nat.casesOn",
                fln_elab::reducibility::Reducibility::Reducible,
            ),
            ("Nat.below", fln_elab::reducibility::Reducibility::Reducible),
            (
                "Nat.brecOn.go",
                fln_elab::reducibility::Reducibility::Reducible,
            ),
            (
                "Nat.brecOn",
                fln_elab::reducibility::Reducibility::Reducible,
            ),
            (
                "Nat.add.match_1",
                fln_elab::reducibility::Reducibility::InstanceReducible,
            ),
            (
                "Nat.add._f",
                fln_elab::reducibility::Reducibility::Reducible,
            ),
            (
                "Nat.add",
                fln_elab::reducibility::Reducibility::InstanceReducible,
            ),
            (
                "instInhabitedForall",
                fln_elab::reducibility::Reducibility::InstanceReducible,
            ),
            (
                "Pi.instInhabited",
                fln_elab::reducibility::Reducibility::InstanceReducible,
            ),
        ] {
            engine.environment = fln_elab::reducibility::register(
                &engine.environment,
                &Name::from_components(name.split('.')),
                status,
            )
            .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                detail: "Nat recursion source reducibility registration failed",
            })?;
        }
        // These are the seed's already checked generated definitions. The
        // helper `Nat.brecOn.go` deliberately has no tag of its own, matching
        // the pin's auxRecExt; it is identified through its tagged parent.
        let auxiliary_names = ["Nat.casesOn", "Nat.below", "Nat.brecOn"]
            .map(|name| Name::from_components(name.split('.')));
        engine.environment =
            fln_elab::aux_recursors::register_module(&engine.environment, &auxiliary_names)
                .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                    detail: "source seed auxiliary-recursion registration failed",
                })?;
        for class in ["Inhabited", "Decidable"] {
            engine.environment = fln_elab::instances::register_class(
                &engine.environment,
                &Name::from_components([class]),
            )
            .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                detail: "source class registration failed",
            })?;
        }
        for name in [
            "instInhabitedNat",
            "String.instInhabited",
            "instInhabitedBool",
            "instInhabitedForall",
            "Pi.instInhabited",
            "instDecidableTrue",
            "instDecidableFalse",
            "instDecidableNot",
            "instDecidableAnd",
            "instDecidableOr",
            "instDecidableForall",
            "instDecidableIff",
            "instDecidableEqBool",
            "instDecidableEqNat",
        ] {
            engine.environment = fln_elab::instances::register_instance(
                &engine.environment,
                &Name::from_components(name.split('.')),
                1000,
            )
            .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                detail: "source instance registration failed",
            })?;
        }
        let numeric = fln_elab::seed::float_numeric_seed().map_err(|_| {
            EngineAdmissionError::UnexpectedPublication {
                detail: "numeric source seed construction failed",
            }
        })?;
        engine = match engine.admit_declarations(&numeric.declarations, &self.options, limits)? {
            Outcome::Complete(batch) => batch.engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        engine.register_seed_structures(
            ["And", "Iff", "Inhabited", "PProd"]
                .map(|name| Name::from_components([name]))
                .into_iter()
                .chain(numeric.classes.iter().cloned()),
        )?;
        for name in numeric.classes {
            engine.environment = fln_elab::instances::register_class(&engine.environment, &name)
                .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                    detail: "numeric source class registration failed",
                })?;
        }
        for name in numeric.instances {
            let priority = numeric
                .priorities
                .iter()
                .find_map(|(candidate, priority)| (candidate == &name).then_some(*priority))
                .unwrap_or(1000);
            engine.environment =
                fln_elab::instances::register_instance(&engine.environment, &name, priority)
                    .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                        detail: "numeric source instance registration failed",
                    })?;
        }
        for (name, priority) in numeric.defaults {
            engine.environment =
                fln_elab::instances::defaults::register(&engine.environment, &name, priority)
                    .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                        detail: "numeric source default registration failed",
                    })?;
        }
        for class in ["CoeDep", "CoeT"] {
            engine.register_seed_coercion(Name::from_components([class]))?;
        }
        Ok(Outcome::Complete(engine))
    }

    /// Construct a bounded source-seed engine using configured or default calibrated limits.
    pub fn build_source_seed(&self) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let limits = self.admission_limits.unwrap_or_else(|| {
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
        });
        self.build_with_source_seed(limits)
    }
}

impl Default for EngineBuilder {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct Engine {
    environment: Environment,
    checker_environment: Option<CheckerConstantEnvironment>,
    /// Modules whose `.olean` declarations this engine's environment admitted
    /// through [`Engine::check_olean_modules`]; source imports of them are
    /// satisfied by the base rather than by a source module.
    imported_modules: std::sync::Arc<BTreeSet<Name>>,
    /// Exact environment produced solely by independently checked, named
    /// imports. Later admission preserves this snapshot so artifact production
    /// can detect any ambient declarations or extension changes.
    imported_environment: Option<Environment>,
    /// Complete checked import bodies used only by executable preparation.
    checked_runtime_imports: Option<std::sync::Arc<runtime_imports::CheckedRuntimeImports>>,
    /// Direct import edges retained from each checked module's decoded header.
    imported_module_dependencies: std::sync::Arc<BTreeMap<Name, Vec<Name>>>,
    /// Admitted opaques whose stored values have executable meaning: handed
    /// declarations, or imported declarations whose complete private metadata
    /// excludes a named initializer. Externs and companions still take precedence.
    executable_opaques: std::sync::Arc<BTreeSet<Name>>,
    /// Imported globals whose regular or builtin initializer supplies the runtime
    /// value. Their stored values and recursive companions are placeholders,
    /// never executable fallbacks. Import records rebuild this from artifact data.
    runtime_initializers: std::sync::Arc<BTreeSet<Name>>,
    epoch: ModuleEpoch,
    mode: Mode,
    reproducibility: ReproducibilityProfile,
    options: KVMap,
}

fn bounded_source_module_name_depth(
    module: &Name,
    limit: usize,
) -> Result<usize, EngineExecutionError> {
    let mut cursor = module.clone();
    let mut depth = 0_usize;
    while !cursor.is_anonymous() {
        match cursor.leaf_view() {
            LeafView::Str(component) if !component.is_empty() => {}
            LeafView::Anonymous | LeafView::Num(_) | LeafView::Str(_) => {
                return Err(EngineExecutionError::InvalidSourceModuleName {
                    module: module.clone(),
                });
            }
        }
        depth =
            depth
                .checked_add(1)
                .ok_or_else(|| EngineExecutionError::SourceModuleNameLimit {
                    module: module.clone(),
                    observed: usize::MAX,
                    limit,
                })?;
        if depth > limit {
            return Err(EngineExecutionError::SourceModuleNameLimit {
                module: module.clone(),
                observed: depth,
                limit,
            });
        }
        cursor = cursor.parent();
    }
    if depth == 0 {
        return Err(EngineExecutionError::InvalidSourceModuleName {
            module: module.clone(),
        });
    }
    Ok(depth)
}

/// Generate a fresh anonymous-numeric name that does not collide with any
/// existing constant in the environment. The convention is `_root_.<N>` where
/// N begins at `command_index` and increments until a free slot is found.
///
/// This is the same algorithm the bounded source runner uses for synthesized
/// `#eval` and `#check` command declarations. Embedding consumers that batch
/// their own declarations can call this to stay collision-free.
pub fn fresh_generated_command_name(
    environment: &Environment,
    command_index: usize,
) -> Result<Name, EngineExecutionError> {
    let start =
        u64::try_from(command_index).map_err(|_| EngineExecutionError::AllocationFailure {
            resource: "generated source command name space",
            requested: command_index,
        })?;
    for offset in 0..=environment.len() {
        let offset =
            u64::try_from(offset).map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "generated source command name space",
                requested: offset,
            })?;
        let Some(component) = start.checked_add(offset) else {
            break;
        };
        let candidate = Name::num(Name::anonymous(), component);
        if !environment.contains(&candidate) {
            return Ok(candidate);
        }
    }
    Err(EngineExecutionError::UnexpectedPublication {
        detail: "bounded source command could not derive a fresh generated name",
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SourceModuleCommandPolicy {
    ExecutableOnly,
    DefinitionPrefix,
    MixedPrefix,
}

impl SourceModuleCommandPolicy {
    fn require_entry_command(self) -> bool {
        matches!(self, Self::ExecutableOnly)
    }

    fn allow_empty_batch(self) -> bool {
        !matches!(self, Self::ExecutableOnly)
    }

    fn allow_scratch_checks(self) -> bool {
        matches!(self, Self::MixedPrefix)
    }
}

struct PlannedSourceModuleExecution {
    batch: DefinitionBatchExecution,
    command_count: usize,
    execution_command_indices: Option<Vec<usize>>,
}

struct SourceModuleVisibilitySubjects<'a> {
    execution_owners: &'a [usize],
    command_owners: &'a [usize],
    completed: &'a DefinitionBatchExecution,
    check_owners: &'a [usize],
    checks: &'a [SourceCheck],
}

fn verify_source_module_visibility(
    modules: &[SourceModuleInput<'_>],
    dependencies: &[Vec<usize>],
    order: &[usize],
    subjects: SourceModuleVisibilitySubjects<'_>,
    limit: usize,
) -> Result<(), EngineExecutionError> {
    if subjects.execution_owners.len() != subjects.completed.executions.len() {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "source command ownership does not cover every completed execution",
        });
    }
    if subjects.check_owners.len() != subjects.checks.len() {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "source command ownership does not cover every completed scratch check",
        });
    }
    if subjects
        .execution_owners
        .iter()
        .chain(subjects.check_owners)
        .any(|owner| *owner >= modules.len())
    {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "source command ownership names an unknown module",
        });
    }

    let words = modules.len().div_ceil(u64::BITS as usize);
    let cells =
        modules
            .len()
            .checked_mul(words)
            .ok_or(EngineExecutionError::AllocationFailure {
                resource: "source module visibility matrix",
                requested: usize::MAX,
            })?;
    let mut visible = Vec::new();
    visible
        .try_reserve_exact(cells)
        .map_err(|_| EngineExecutionError::AllocationFailure {
            resource: "source module visibility matrix",
            requested: cells,
        })?;
    visible.resize(cells, 0_u64);
    for &module in order {
        let row = module
            .checked_mul(words)
            .ok_or(EngineExecutionError::UnexpectedPublication {
                detail: "source module visibility row overflowed",
            })?;
        visible[row + module / u64::BITS as usize] |= 1_u64 << (module % u64::BITS as usize);
        for &dependency in &dependencies[module] {
            let dependency_row = dependency.checked_mul(words).ok_or(
                EngineExecutionError::UnexpectedPublication {
                    detail: "source dependency visibility row overflowed",
                },
            )?;
            for word in 0..words {
                visible[row + word] |= visible[dependency_row + word];
            }
        }
    }

    source_execution::verify_declarations(modules, subjects, &visible, words, limit)
}

impl Engine {
    /// Construct a new [`EngineBuilder`] configured with the toolchain's pinned
    /// epoch, default mode, standard reproducibility, and empty options.
    pub fn builder() -> EngineBuilder {
        EngineBuilder::new()
    }

    /// The pinned toolchain epoch constant.
    pub fn pinned_epoch() -> ModuleEpoch {
        ModuleEpoch::new(OLEAN_PIN_TAG, OLEAN_PIN_COMMIT)
    }

    /// Attach the embeddable facade to an existing immutable environment
    /// produced by an importer, module transaction, or earlier engine session.
    /// This performs no admission and grants no new authority. The independent
    /// checker projection is constructed lazily on the first admission or
    /// execution because this constructor intentionally accepts no resource
    /// budget.
    pub fn from_environment(environment: Environment) -> Self {
        Self {
            environment,
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            checked_runtime_imports: None,
            imported_module_dependencies: std::sync::Arc::default(),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            epoch: Self::pinned_epoch(),
            mode: Mode::DEFAULT,
            reproducibility: ReproducibilityProfile::Standard,
            options: KVMap::new(),
        }
    }
}

impl fln_admission::reuse::CheckedEnvironment for Engine {
    fn environment_ref(&self) -> &Environment {
        &self.environment
    }
}

impl Engine {
    /// Construct an engine directly from an applied module state, adopting its
    /// committed environment, epoch, and options while preserving standard mode
    /// and reproducibility.
    pub fn from_module_apply_state(state: &ModuleApplyState) -> Self {
        Self::builder().build_from_module_state(state)
    }

    /// Advance this engine's environment and epoch from a newly committed
    /// module state, retaining this engine's mode and reproducibility profile.
    pub fn apply_module_state(&self, state: &ModuleApplyState) -> Self {
        Self {
            environment: state.environment().clone(),
            checker_environment: None,
            imported_modules: std::sync::Arc::default(),
            imported_environment: None,
            checked_runtime_imports: None,
            imported_module_dependencies: std::sync::Arc::default(),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            epoch: state.graph().epoch().clone(),
            mode: self.mode,
            reproducibility: self.reproducibility,
            options: state.options().clone(),
        }
    }

    /// The toolchain epoch associated with this engine session.
    pub fn toolchain_epoch(&self) -> &ModuleEpoch {
        &self.epoch
    }

    /// The semantic product mode (Faithful, Sound, or Frontier).
    pub fn mode(&self) -> Mode {
        self.mode
    }

    /// The scope a source command starts in outside any lexical scope: empty, with
    /// this mode's code generation permission (bead `franken_lean-z8j.1.6.6`).
    fn base_source_scope(&self) -> fln_elab::source::scope::SourceScope {
        fln_elab::source::scope::SourceScope {
            frontier_recursors: self.mode.permits_frontier(),
            computability: self.computability_provider(),
            arithmetic: Some(fln_elab::arithmetic::ArithmeticProvider(
                if self.mode.permits_frontier() {
                    fln_anvil::omega::solve_with_integer_search
                } else {
                    fln_anvil::omega::solve
                },
            )),
            ..fln_elab::source::scope::SourceScope::default()
        }
    }

    /// Each source entry starts with the caller's options. Lexical overrides
    /// belong to that command or file and must not affect the next one.
    fn source_scope_with_options(&self, options: &KVMap) -> fln_elab::source::scope::SourceScope {
        fln_elab::source::scope::SourceScope {
            options: options.clone(),
            ..self.base_source_scope()
        }
    }

    /// The reproducibility profile (Standard or Certified).
    pub fn reproducibility(&self) -> ReproducibilityProfile {
        self.reproducibility
    }

    /// The active options contributing to the logical root.
    pub fn options(&self) -> &KVMap {
        &self.options
    }

    /// Construct the bounded natural-definition engine through the same K1 and
    /// independent-checker council used for ordinary declarations.
    ///
    /// The completed successor retains the checker's one-row projection, so a
    /// later admission need not reconstruct the seed under the candidate's
    /// resource budget. Kernel resource stops remain typed non-answers and an
    /// independent-checker non-answer halts the council without exposing a
    /// successor.
    pub fn with_nat_seed(
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Self>, EngineAdmissionError> {
        Self::builder().build_with_nat_seed(limits)
    }

    /// Construct the bounded Nat/String/Bool source engine through the ordinary K1
    /// and independent-checker council, retaining every checker projection.
    ///
    /// Opaque Nat/String type names plus the exact Bool inductive block check
    /// literals, Bool comparison results, and exact first-order signatures.
    /// The remaining declarations are an exact allowlist of checked Nat
    /// operations with scalar-or-mpz results plus String operations recognized
    /// by the compiler's generated-row bridge. This is not a Prelude substitute:
    /// only Bool's two nullary constructors are live, without source pattern or
    /// recursor elaboration.
    pub fn with_source_seed(
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Self>, EngineAdmissionError> {
        Self::builder().build_with_source_seed(limits)
    }

    /// Admit one declaration using this engine's active options.
    pub fn admit_decl(
        &self,
        declaration: Declaration,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationAdmission>, EngineAdmissionError> {
        self.admit_declaration(declaration, &self.options, limits)
    }

    /// The immutable environment snapshot against which the next declaration
    /// will be checked.
    pub fn environment(&self) -> &Environment {
        &self.environment
    }

    /// Modules admitted from `.olean` artifacts into this engine's environment.
    pub fn imported_modules(&self) -> &BTreeSet<Name> {
        &self.imported_modules
    }

    /// The environment the named imports alone produced, when they were admitted over an
    /// empty base: a constant it holds came from an `.olean`, not from source.
    pub fn imported_environment(&self) -> Option<&Environment> {
        self.imported_environment.as_ref()
    }

    /// The deterministic identity of this snapshot under the caller's exact
    /// elaboration-relevant options.
    pub fn logical_root(&self, options: &KVMap) -> LogicalRoot {
        self.environment.logical_root(options)
    }

    /// Prove or refute one supported Boolean/bitvector proposition through
    /// Verdict, then expose a successor engine only after the exact reflected
    /// theorem completes the facade's independent-checker council.
    ///
    /// Verdict first bitblasts the negated proposition, deterministically solves
    /// it, independently replays an UNSAT proof, and asks K1 to check a candidate
    /// without publishing it. The facade then moves that exact theorem through
    /// [`Self::admit_declaration`]. The independent-checker council is therefore
    /// the only environment publication door.
    pub fn decide_bv(
        &self,
        request: BvDecideRequest,
        options: &KVMap,
        limits: EngineBvDecideLimits,
    ) -> Result<EngineBvDecideOutcome, EngineBvDecideError> {
        self.decide_bv_with_cancel(request, options, limits, None)
    }

    /// Cancellation-aware form of [`Self::decide_bv`]. Cancellation is sampled
    /// throughout Verdict and once more before the facade council. The existing
    /// admission council itself remains bounded but is not yet cooperatively
    /// cancellable.
    pub fn decide_bv_with_cancel(
        &self,
        request: BvDecideRequest,
        options: &KVMap,
        limits: EngineBvDecideLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<EngineBvDecideOutcome, EngineBvDecideError> {
        let theorem_name = request.theorem_name().clone();
        let verdict = fln_verdict::bv_decide_with_cancel(
            &self.environment,
            request,
            limits.verdict,
            cancellation,
        );
        let candidate = match verdict {
            fln_verdict::BvDecideOutcome::Candidate(candidate) => candidate,
            fln_verdict::BvDecideOutcome::Counterexample(counterexample) => {
                return Ok(EngineBvDecideOutcome::Counterexample(counterexample));
            }
            fln_verdict::BvDecideOutcome::Refused(refusal) => {
                return Ok(EngineBvDecideOutcome::Refused(refusal));
            }
            fln_verdict::BvDecideOutcome::Inconclusive(inconclusive) => {
                return Ok(EngineBvDecideOutcome::Inconclusive(
                    EngineBvDecideInconclusive::Verdict(inconclusive),
                ));
            }
            fln_verdict::BvDecideOutcome::InternalFault(fault) => {
                return Ok(EngineBvDecideOutcome::InternalFault(
                    EngineBvDecideInternalFault::Verdict(fault),
                ));
            }
        };

        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(EngineBvDecideOutcome::Inconclusive(
                EngineBvDecideInconclusive::Admission(Inconclusive::cancelled(
                    "engine-bv-decide/before-facade-council",
                )),
            ));
        }

        let theorem = candidate.reflection().theorem().clone();
        if theorem.base.name != theorem_name {
            return Err(EngineBvDecideError::CandidateTheoremMismatch {
                expected: theorem_name,
                actual: theorem.base.name,
            });
        }
        let admission = self
            .admit_declaration(Declaration::Thm(theorem), options, limits.admission)
            .map_err(EngineBvDecideError::Admission)?;
        let admission = match admission {
            Outcome::Complete(admission) => admission,
            Outcome::Inconclusive(inconclusive) => {
                return Ok(EngineBvDecideOutcome::Inconclusive(
                    EngineBvDecideInconclusive::Admission(inconclusive),
                ));
            }
            Outcome::InternalFault(fault) => {
                return Ok(EngineBvDecideOutcome::InternalFault(
                    EngineBvDecideInternalFault::Admission(fault),
                ));
            }
        };
        Ok(EngineBvDecideOutcome::Proved(Box::new(
            EngineBvDecidePublication {
                engine: admission.engine,
                verdict: *candidate,
                base_logical_root: admission.base_logical_root,
                result_logical_root: admission.result_logical_root,
                checker: admission.checker,
            },
        )))
    }

    /// The council's view of this snapshot: the fields admission reads and writes.
    fn admitted(&self) -> Admitted {
        Admitted {
            environment: self.environment.clone(),
            checker_environment: self.checker_environment.clone(),
            imported_modules: std::sync::Arc::clone(&self.imported_modules),
            imported_environment: self.imported_environment.clone(),
            imported_module_dependencies: std::sync::Arc::clone(&self.imported_module_dependencies),
            executable_opaques: std::sync::Arc::clone(&self.executable_opaques),
            runtime_initializers: std::sync::Arc::clone(&self.runtime_initializers),
            options: self.options.clone(),
        }
    }

    /// A council successor of this engine. The fields the council does not hold
    /// are copied from `self`, exactly as the council's own successor literals
    /// copied them before it moved to `fln-admission`.
    fn with_admitted(&self, admitted: Admitted) -> Engine {
        Engine {
            environment: admitted.environment,
            checker_environment: admitted.checker_environment,
            imported_modules: admitted.imported_modules,
            imported_environment: admitted.imported_environment,
            checked_runtime_imports: self.checked_runtime_imports.clone(),
            imported_module_dependencies: admitted.imported_module_dependencies,
            executable_opaques: admitted.executable_opaques,
            runtime_initializers: admitted.runtime_initializers,
            epoch: self.epoch.clone(),
            mode: self.mode,
            reproducibility: self.reproducibility,
            options: admitted.options,
        }
    }

    /// Decode and atomically check every declaration in one standalone
    /// pinned-format `.olean`: [`Admitted::check_olean_artifact`] on this engine.
    pub fn check_olean_artifact(
        &self,
        artifact: &[u8],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        self.admitted()
            .check_olean_artifact(artifact, options, limits)
            .map(|outcome| {
                outcome
                    .map_complete(|checked| checked.map_engine(|engine| self.with_admitted(engine)))
            })
    }

    /// Decode and atomically check one standalone or complete module-system
    /// pinned-format `.olean` artifact: [`Admitted::check_olean_artifact_parts`]
    /// on this engine.
    pub fn check_olean_artifact_parts(
        &self,
        artifact: &[u8],
        server_artifact: Option<&[u8]>,
        private_artifact: Option<&[u8]>,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        self.admitted()
            .check_olean_artifact_parts(
                artifact,
                server_artifact,
                private_artifact,
                options,
                limits,
            )
            .map(|outcome| {
                outcome
                    .map_complete(|checked| checked.map_engine(|engine| self.with_admitted(engine)))
            })
    }

    /// Decode and atomically check a closed set of named `.olean` modules:
    /// [`Admitted::check_olean_modules`] on this engine.
    pub fn check_olean_modules(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        self.admitted()
            .check_olean_modules(modules, options, limits)
            .map(|outcome| {
                outcome
                    .map_complete(|checked| checked.map_engine(|engine| self.with_admitted(engine)))
            })
    }

    /// Check a closed set of named `.olean` modules module by module, reporting a
    /// verdict for every one: [`Admitted::check_olean_frontier`] on this engine.
    pub fn check_olean_frontier(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier(modules, options, limits)
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// [`Engine::check_olean_frontier`], reporting each [`OleanFrontierEvent`] as it
    /// happens: [`Admitted::check_olean_frontier_observed`] on this engine.
    pub fn check_olean_frontier_observed(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_observed(modules, options, limits, on_event)
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// [`Engine::check_olean_frontier_observed`] over `jobs.threads` modules at once:
    /// [`Admitted::check_olean_frontier_scheduled`] on this engine.
    pub fn check_olean_frontier_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_scheduled(modules, options, limits, jobs, on_event)
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// Memory-bounded streaming frontier check that reports rows without retaining
    /// a merged union engine: [`Admitted::check_olean_frontier_rows_scheduled`].
    pub fn check_olean_frontier_rows_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        observer: Option<&FrontierAdmissionObserver<'_>>,
    ) -> Result<OleanFrontier<()>, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_rows_scheduled(modules, options, limits, jobs, on_event, observer)
    }

    /// Check a closed `.olean` set with Phase-2 provisional exploration past
    /// inconclusive imports (`--continue --provisional`, bead
    /// `fln-provisional-frontier-vf32`).
    pub fn check_olean_frontier_provisional(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<ProvisionalFrontier, OleanCheckError> {
        self.check_olean_frontier_provisional_scheduled(
            modules,
            options,
            limits,
            OleanFrontierJobs::SERIAL,
            None,
            &mut |_| {},
        )
    }

    /// [`Engine::check_olean_frontier_provisional`] over `jobs.threads` modules
    /// at once, with optional cancellation probe and Phase-1 observer.
    pub fn check_olean_frontier_provisional_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
    ) -> Result<ProvisionalFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_provisional_scheduled(
                modules,
                options,
                limits,
                jobs,
                cancellation,
                on_event,
            )
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// Like [`Self::check_olean_frontier_provisional_scheduled`], also reporting
    /// each Phase-2 module row as it finishes.
    #[allow(clippy::too_many_arguments)]
    pub fn check_olean_frontier_provisional_scheduled_with_progress(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        on_phase2: Option<fln_admission::provisional::Phase2ProgressCallback<'_>>,
    ) -> Result<ProvisionalFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_provisional_scheduled_with_progress(
                modules,
                options,
                limits,
                jobs,
                cancellation,
                on_event,
                on_phase2,
            )
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// Memory-bounded streaming provisional frontier check that reports Phase-1
    /// and Phase-2 rows without retaining a merged Phase-1 union engine.
    #[allow(clippy::too_many_arguments)]
    pub fn check_olean_frontier_provisional_rows_scheduled_with_progress(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: impl Into<fln_admission::provisional::ProvisionalFrontierJobs>,
        cancellation: Option<&dyn CancellationProbe>,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        on_phase2: Option<fln_admission::provisional::Phase2ProgressCallback<'_>>,
    ) -> Result<ProvisionalFrontier<()>, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_provisional_rows_scheduled_with_progress(
                modules,
                options,
                limits,
                jobs,
                cancellation,
                on_event,
                on_phase2,
            )
    }

    /// Hookable provisional frontier entry point for deterministic unit/fault tests.
    pub fn check_olean_frontier_provisional_using(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        hooks: FrontierRunHooks<'_>,
    ) -> Result<ProvisionalFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_provisional_using(
                modules,
                limits,
                jobs,
                cancellation,
                on_event,
                hooks,
            )
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// [`Engine::check_olean_modules`] over `jobs.threads` modules at once:
    /// [`Admitted::check_olean_modules_scheduled`] on this engine.
    pub fn check_olean_modules_scheduled(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        self.admitted()
            .check_olean_modules_scheduled(modules, options, limits, jobs, cancellation)
            .map(|outcome| {
                outcome
                    .map_complete(|checked| checked.map_engine(|engine| self.with_admitted(engine)))
            })
    }

    /// Check one decoded `.olean` against this engine's environment:
    /// [`Admitted::check_decoded_olean`] on this engine.
    pub fn check_decoded_olean(
        &self,
        decoded: DecodedOlean,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> Result<Outcome<CheckedOlean>, OleanCheckError> {
        self.admitted()
            .check_decoded_olean(decoded, options, limits)
            .map(|outcome| {
                outcome
                    .map_complete(|checked| checked.map_engine(|engine| self.with_admitted(engine)))
            })
    }

    /// Admit and publish one declaration without compiling or executing it:
    /// [`Admitted::admit_declaration`] on this engine.
    ///
    /// Success returns a new immutable engine snapshot. A rejection,
    /// independent-checker non-answer, duplicate, resource stop, or internal
    /// fault exposes no successor and leaves `self` unchanged.
    pub fn admit_declaration(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationAdmission>, EngineAdmissionError> {
        self.admitted()
            .admit_declaration(declaration, options, limits)
            .map(|outcome| {
                outcome.map_complete(|admission| {
                    admission.map_engine(|engine| self.with_admitted(engine))
                })
            })
    }

    /// [`Admitted::admit_declaration_unrooted`] on this engine.
    fn admit_declaration_unrooted(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<UnrootedAdmission>, EngineAdmissionError> {
        self.admitted()
            .admit_declaration_unrooted(declaration, options, limits, reading)
            .map(|outcome| {
                outcome.map_complete(|admission| {
                    admission.map_engine(|engine| self.with_admitted(engine))
                })
            })
    }

    /// [`Admitted::check_olean_frontier_using`] on this engine, for the scheduler's
    /// fault tests.
    #[cfg(test)]
    fn check_olean_frontier_using(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        check: &(dyn Fn(FrontierJob) -> FrontierDone + Sync),
        decode: &(dyn Fn(usize) -> Result<DecodedOlean, OleanCheckError> + Sync),
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_using(modules, limits, jobs, on_event, check, decode)
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    #[cfg(test)]
    fn check_olean_frontier_using_with_memory(
        &self,
        modules: &[OleanModuleInput<'_>],
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        on_event: &mut dyn FnMut(OleanFrontierEvent<'_>),
        hooks: FrontierRunHooks<'_>,
    ) -> Result<OleanFrontier, OleanCheckError> {
        self.admitted()
            .check_olean_frontier_using_with_memory(modules, limits, jobs, on_event, hooks)
            .map(|frontier| frontier.map_engine(|engine| self.with_admitted(engine)))
    }

    /// [`Admitted::frontier_check_module`] on this engine.
    #[cfg(test)]
    fn frontier_check_module(
        &self,
        job: FrontierJob,
        options: &KVMap,
        limits: OleanCheckLimits,
    ) -> FrontierDone {
        self.admitted().frontier_check_module(job, options, limits)
    }

    /// [`Admitted::frontier_union_engine`] on this engine.
    #[cfg(test)]
    fn frontier_union_engine<'a>(
        &self,
        accepted: impl IntoIterator<Item = &'a FrontierAccepted>,
    ) -> Result<Engine, OleanCheckError> {
        self.admitted()
            .frontier_union_engine(accepted)
            .map(|engine| self.with_admitted(engine))
    }

    /// [`Admitted::recheck_subsumed_repeats`] on this engine.
    #[cfg(test)]
    fn recheck_subsumed_repeats(
        &self,
        repeats: Vec<ConstantInfo>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<Vec<OleanCheckedDeclaration>>, OleanCheckError> {
        self.admitted()
            .recheck_subsumed_repeats(repeats, options, limits, reading)
    }

    /// [`Admitted::admit_declarations_unrooted`] on this engine.
    #[cfg(test)]
    fn admit_declarations_unrooted(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        reading: ReadingCheck<'_>,
    ) -> Result<Outcome<(Engine, Vec<DeclarationPolicyOutcome>)>, EngineAdmissionError> {
        self.admitted()
            .admit_declarations_unrooted(declarations, options, limits, reading)
            .map(|outcome| {
                outcome.map_complete(|(engine, checkers)| (self.with_admitted(engine), checkers))
            })
    }

    /// Admit and publish a nonempty declaration sequence atomically.
    ///
    /// Each declaration observes the immutable successor of its predecessor.
    /// Any error or non-answer returns no batch successor, so callers can retain
    /// only the original engine. Completed results carry every root transition
    /// for direct continuity checks.
    pub fn admit_declarations(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineAdmissionError> {
        if declarations.is_empty() {
            return Err(EngineAdmissionError::EmptyBatch);
        }
        let mut admissions = Vec::new();
        admissions
            .try_reserve_exact(declarations.len())
            .map_err(|_| EngineAdmissionError::AllocationFailure {
                resource: "declaration batch results",
                requested: declarations.len(),
            })?;
        let base_logical_root = self.logical_root(options);
        let mut engine = self.clone();
        for (index, declaration) in declarations.iter().cloned().enumerate() {
            let admission = match engine.admit_declaration(declaration, options, limits) {
                Ok(Outcome::Complete(admission)) => admission,
                Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                Err(error) => {
                    return Err(EngineAdmissionError::BatchDeclaration {
                        index,
                        error: Box::new(error),
                    });
                }
            };
            engine = admission.engine.clone();
            admissions.push(admission);
        }
        let result_logical_root = engine.logical_root(options);
        Ok(Outcome::Complete(DeclarationBatchAdmission {
            engine,
            base_logical_root,
            result_logical_root,
            admissions,
            local_instance: None,
            local_symm: Vec::new(),
            local_ext: Vec::new(),
            local_custom_eliminators: Vec::new(),
            local_named_simp: Vec::new(),
        }))
    }

    /// Parse, elaborate and dual-check one source definition or theorem without
    /// attempting to compile or execute a proof. Publication remains the same
    /// immutable K1-plus-independent-checker transition as `admit_declaration`.
    /// Kernel nonanswers during elaboration use the same `Outcome` arms as
    /// admission; semantic frontend errors remain in the `Err` channel.
    pub fn admit_source_declaration(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<SourceDeclarationAdmission>, EngineExecutionError> {
        // Under an entered grammar (`source_check::grammar`) the file's notations expand first,
        // as `source_records::parse_scoped_command` expands them.
        let parsed = fln_parse::parse_definition(source)
            .and_then(fln_parse::ParsedDefinition::expanded)
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        self.admit_source_syntax(source, parsed.syntax(), options, limits)
    }

    /// The shared admission path for parsed source and imported macro output.
    /// Syntax stays untrusted: elaboration, both admission seats, declaration
    /// attributes and separately checked local helpers are unchanged.
    fn admit_source_syntax(
        &self,
        source: &[u8],
        syntax: &fln_syntax::tree::Syntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<SourceDeclarationAdmission>, EngineExecutionError> {
        let mut scope = self.source_scope_with_options(options);
        scope.source_site = Some(source_check::source_site(source)?);
        let elaborated = match source_records::elaboration_outcome(
            fln_elab::elaborate_definition_with_effects_in_scope_with_budget(
                syntax,
                self.environment(),
                limits.kernel,
                &scope,
            ),
        )? {
            Outcome::Complete(declaration) => declaration,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let default_priorities = fln_elab::source::default_instance_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let registration = fln_elab::source::instance_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let instance_namespace = fln_elab::source::instance_registration_is_scoped(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .then(|| self.base_source_scope().namespace);
        let local = fln_elab::source::instance_registration_is_local(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let simp = fln_elab::source::scope::simp::registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let named_simp = fln_elab::source::scope::simp::named::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let reducibility = fln_elab::source::scope::simp::reducibility(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let macro_inline = fln_elab::source::scope::simp::macro_inline(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let executable = fln_elab::source::scope::executable::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let symm = fln_elab::source::scope::symm::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let ext = fln_elab::source::scope::ext::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let grind = fln_elab::source::scope::grind::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let eliminators = fln_elab::source::scope::eliminators::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let noncomputable = fln_elab::source::noncomputable_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let protected = fln_elab::source::protected_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .map(|name| fln_elab::source::scope::SourceScope::default().declaration_name(&name))
            .transpose()
            .map_err(|error| {
                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::NameScope(error),
                    ),
                ))
            })?;
        let matched = if elaborated.matchers.is_empty() {
            None
        } else {
            match self.admit_matchers(&elaborated.matchers, options, limits)? {
                Outcome::Complete(matched) => matched,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let after_matchers = matched.as_ref().map_or(self, |batch| &batch.engine);
        let auxiliaries = if elaborated.auxiliary_declarations.is_empty() {
            None
        } else {
            match after_matchers.admit_declarations(
                &elaborated.auxiliary_declarations,
                options,
                limits,
            )? {
                Outcome::Complete(admitted) => Some(admitted),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let predecessor = auxiliaries
            .as_ref()
            .map_or(after_matchers, |batch| &batch.engine);
        let result = predecessor
            .admit_declaration(elaborated.declaration, options, limits)
            .map_err(EngineExecutionError::from)?;
        Ok(match result {
            Outcome::Complete(mut admitted) => {
                source_records::apply_admission_effects(
                    &mut admitted,
                    registration.is_some(),
                    elaborated.irreducible,
                    elaborated.equation_info.as_ref(),
                    options,
                )?;
                if fln_elab::source::scope::simp::defeq::direct_rfl(syntax) {
                    let name = match &admitted.declaration {
                        Declaration::Thm(theorem) => Some(&theorem.base.name),
                        Declaration::Defn(definition) => Some(&definition.base.name),
                        _ => None,
                    };
                    if let Some(name) = name {
                        admitted.engine.environment = fln_elab::source::scope::simp::defeq::infer(
                            admitted.engine.environment(),
                            name,
                            limits.kernel,
                        )
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?;
                        admitted.result_logical_root = admitted.engine.logical_root(options);
                    }
                }
                if let Some((name, priority)) = registration {
                    // A proof instance is admitted as a theorem. Both it and
                    // a data definition register the actual completed name,
                    // including names generated for anonymous instances.
                    let declared = match &admitted.declaration {
                        Declaration::Defn(definition) => &definition.base.name,
                        Declaration::Thm(theorem) => &theorem.base.name,
                        _ => {
                            return Err(EngineExecutionError::NotImplemented {
                                feature: "an instance command must admit a definition or theorem",
                            });
                        }
                    };
                    let name = if name.is_anonymous() {
                        declared.clone()
                    } else {
                        self.base_source_scope()
                            .declaration_name(&name)
                            .map_err(|error| {
                                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                    fln_elab::NatDefinitionElabError::Inference(
                                        fln_elab::source::SourceInferenceError::NameScope(error),
                                    ),
                                ))
                            })?
                    };
                    if &name != declared {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "instance metadata must name the completed checked declaration",
                        });
                    }
                    admitted.engine = match admitted.engine.register_checked_source_instance(
                        &name,
                        priority,
                        instance_namespace.as_ref(),
                        local,
                        limits.kernel,
                    )? {
                        Outcome::Complete(engine) => engine,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if !default_priorities.is_empty() {
                    admitted.engine = admitted.engine.register_checked_source_defaults(
                        &admitted.declaration,
                        &default_priorities,
                    )?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                // Reducibility attributes run after type checking in the pin,
                // before simp's after-compilation registration captures keys.
                if let Some((name, status)) = reducibility {
                    let name = fln_elab::source::scope::SourceScope::default()
                        .declaration_name(&name)
                        .map_err(|error| {
                            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                fln_elab::NatDefinitionElabError::Inference(
                                    fln_elab::source::SourceInferenceError::NameScope(error),
                                ),
                            ))
                        })?;
                    admitted.engine.environment =
                        source_records::set_reducibility(&admitted.engine, &name, status)?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if let Some(name) = noncomputable {
                    admitted.engine.environment = source_records::tag_noncomputable(
                        &admitted.engine,
                        &admitted.declaration,
                        &name,
                        &self.base_source_scope(),
                    )?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if let Some(name) = protected {
                    admitted.engine.environment =
                        source_records::tag_protected(&admitted.engine, &name)?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if macro_inline {
                    admitted.engine.environment =
                        source_records::tag_macro_inline(&admitted.engine, &admitted.declaration)?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if !executable.is_empty() {
                    admitted.engine.environment = source_records::tag_executable(
                        &admitted.engine,
                        &admitted.declaration,
                        &scope,
                        &executable,
                    )?;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if !symm.is_empty() {
                    let (environment, _) = match source_records::tag_symm(
                        &admitted.engine,
                        &admitted.declaration,
                        &scope,
                        &symm,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    admitted.engine.environment = environment;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                let mut grind_scope = scope.clone();
                if !ext.is_empty() {
                    let (environment, local_ext) = match source_records::tag_ext(
                        &admitted.engine,
                        &admitted.declaration,
                        &scope,
                        &ext,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    admitted.engine.environment = environment;
                    for lemma in local_ext {
                        let _ = grind_scope
                            .ext_scopes
                            .register_local(admitted.engine.environment(), lemma);
                    }
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if !grind.is_empty() {
                    let environment = match source_records::tag_grind(
                        &admitted.engine,
                        &admitted.declaration,
                        &grind_scope,
                        &grind,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    admitted.engine.environment = environment;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if !eliminators.is_empty() {
                    let (environment, _) = match source_records::tag_eliminators(
                        &admitted.engine,
                        &admitted.declaration,
                        &scope,
                        &eliminators,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    admitted.engine.environment = environment;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                if let Some(declared) =
                    source_records::declared_name(&admitted.declaration).cloned()
                    && let Some(environment) = source_records::tag_deprecated(
                        &admitted.engine,
                        syntax,
                        &declared,
                        &self.base_source_scope(),
                        limits.kernel,
                    )?
                {
                    admitted.engine.environment = environment;
                    admitted.result_logical_root = admitted.engine.logical_root(options);
                }
                let admitted = match self.finish_local_function_admission(
                    admitted,
                    &elaborated.local_functions,
                    &elaborated.local_function_reducibilities,
                    options,
                    limits,
                )? {
                    Outcome::Complete(admitted) => admitted,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let scope = scope
                    .for_declaration(syntax)
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?;
                let result = self.finish_source_simp_admission(
                    admitted,
                    simp,
                    &named_simp,
                    &scope,
                    options,
                    limits,
                )?;
                return Ok(result.map_complete(|mut admitted| {
                    // Owner-specific attributes and helpers are already complete.
                    // Retain every real predecessor receipt in dependency order.
                    if let Some(auxiliaries) = auxiliaries {
                        admitted.base_logical_root = auxiliaries.base_logical_root;
                        admitted.admissions.splice(0..0, auxiliaries.admissions);
                    }
                    if let Some(matched) = matched {
                        admitted.base_logical_root = matched.base_logical_root;
                        admitted.admissions.splice(0..0, matched.admissions);
                    }
                    admitted
                }));
            }
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        })
    }

    /// Parse, elaborate, admit, publish, compile, canonically encode/decode,
    /// and execute one bounded Nat-valued definition command. The declaration
    /// may have explicit `Nat` parameters; its body may be a natural literal, a
    /// reference, or a saturated identifier-headed application of those atom
    /// forms, optionally under a chain of non-recursive local `Nat` lets.
    ///
    /// The independent `fln-checker` must agree with K1 before the publication
    /// capability survives the council. A disagreement or checker non-answer
    /// halts publication. Kernel and VM non-answers remain
    /// [`Outcome::Inconclusive`] or [`Outcome::InternalFault`]; they are never
    /// collapsed into rejection.
    pub fn execute_nat_definition(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let parsed = fln_parse::parse_nat_definition(source)
            .map_err(NatDefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        self.execute_parsed_nat_definition(parsed, options, limits)
    }

    fn execute_parsed_nat_definition(
        &self,
        parsed: fln_parse::ParsedNatDefinition,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let declaration = match source_records::elaboration_outcome(
            fln_elab::elaborate_nat_definition_in(parsed.syntax(), self.environment()),
        )? {
            Outcome::Complete(declaration) => declaration,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        Ok(
            match self.execute_definition(declaration, options, limits)? {
                Outcome::Complete(mut execution) => {
                    execution.engine = match execution.engine.freeze_source_equation_policy(
                        &execution.declaration,
                        &self.base_source_scope(),
                        options,
                        limits.kernel,
                    )? {
                        Outcome::Complete(engine) => engine,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    execution.result_logical_root = execution.engine.logical_root(options);
                    Outcome::Complete(execution)
                }
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    /// Parse, elaborate, admit, publish, compile, canonically encode/decode,
    /// and execute one definition in the bounded exact Nat/String/Bool source slice.
    ///
    /// Every declaration still crosses K1 and the retained independent checker;
    /// accepting String syntax does not add a second publication authority.
    pub fn execute_source_definition(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let parsed = fln_parse::parse_definition(source)
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        self.execute_parsed_source_definition(parsed, options, limits)
    }

    /// Elaborate and dual-check one standalone bounded `#check` command.
    ///
    /// The inferred type is validated by admitting an unspellable generated
    /// definition into a scratch successor through K1 and the independent
    /// checker. The successor is discarded before this method returns: the
    /// queried engine remains unchanged, and neither compiler ingress nor Golem
    /// executes the term.
    pub fn check_source_command(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<SourceCheck>, EngineExecutionError> {
        let parsed = fln_parse::parse_source_command(source)
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        if parsed.kind() != fln_parse::SourceCommandKind::Check {
            return Err(EngineExecutionError::StandaloneCheckRequired);
        }
        self.check_parsed_source_command(parsed, options, limits, 0)
    }

    fn check_parsed_source_command(
        &self,
        parsed: ParsedSourceCommand,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        command_index: usize,
    ) -> Result<Outcome<SourceCheck>, EngineExecutionError> {
        self.check_parsed_source_command_in_scope(
            parsed,
            options,
            limits,
            command_index,
            &self.source_scope_with_options(options),
        )
    }

    fn check_parsed_source_command_in_scope(
        &self,
        parsed: ParsedSourceCommand,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        command_index: usize,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<SourceCheck>, EngineExecutionError> {
        use fln_elab::source::ElaboratedCheck;

        let mut scope = scope.clone();
        if scope.source_site.is_none() {
            scope.source_site = Some(source_check::source_site(&parsed.reconstruct_original())?);
        }
        let scope = &scope;
        let name = fresh_generated_command_name(self.environment(), command_index)?;
        let elaborated = source_records::elaboration_outcome(match parsed.kind() {
            SourceCommandKind::Example => {
                fln_elab::source::scope::elaborate_example_with_auxiliaries(
                    parsed.syntax(),
                    name,
                    self.environment(),
                    limits.kernel,
                    scope,
                )
                .map(|(declaration, auxiliary_declarations)| ElaboratedCheck {
                    declaration,
                    auxiliary_declarations,
                    section_variables: Vec::new(),
                })
            }
            SourceCommandKind::Check => {
                match fln_elab::elaborate_check_with_auxiliaries_in_scope_with_budget(
                    parsed.syntax(),
                    name,
                    self.environment(),
                    limits.kernel,
                    scope,
                ) {
                    // Lean's `#check` prints unresolved metavariables (`?m.1`) and
                    // exits 0 rather than rejecting (e.g. `#check []`, `#check ⌜True⌝`).
                    // Report a FL-INV-07 capability nonanswer instead of a false rejection.
                    Err(fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::UnresolvedHoles { .. },
                    )) => {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "#check with unresolved metavariables",
                        });
                    }
                    other => other,
                }
            }
            _ => return Err(EngineExecutionError::StandaloneCheckRequired),
        })?;
        let ElaboratedCheck {
            declaration,
            section_variables,
            auxiliary_declarations,
        } = match elaborated {
            Outcome::Complete(declaration) => declaration,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let checked_type = match &declaration {
            Declaration::Defn(definition) => definition.base.type_.clone(),
            _ => {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "source check elaboration returned a non-definition candidate",
                });
            }
        };
        // Admit the auxiliaries before the scratch owner that cites them.
        let environment_root = self.logical_root(options);
        let scratch = if auxiliary_declarations.is_empty() {
            None
        } else {
            match self.admit_declarations(&auxiliary_declarations, options, limits)? {
                Outcome::Complete(admission) => Some(admission.engine),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        // The check keeps the scope it was elaborated in, without the command's evaluator.
        let mut scope = scope.clone();
        scope.native = None;
        let rendering_environment = if parsed.kind() == SourceCommandKind::Check {
            scratch
                .as_ref()
                .map(|engine| Box::new(engine.environment().clone()))
        } else {
            None
        };
        Ok(
            match scratch.as_ref().unwrap_or(self).admit_declaration(
                declaration,
                options,
                limits,
            )? {
                Outcome::Complete(admission) => Outcome::Complete(SourceCheck {
                    parsed,
                    declaration: admission.declaration,
                    checked_type,
                    environment_root: if scratch.is_some() {
                        environment_root
                    } else {
                        admission.base_logical_root
                    },
                    checker: admission.checker,
                    scope,
                    section_variables,
                    notations: Default::default(),
                    rendering_environment,
                }),
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    /// Execute one import-free source command stream containing definitions,
    /// evaluations, and scratch-only `#check` queries in source order.
    ///
    /// Executable definitions and evaluations use the ordinary dual-check,
    /// publication, compiler, codec, and Golem path. Parametric definitions are
    /// admitted as templates for concrete call-site specialization; instance
    /// commands use the source registry and neither fabricates a VM result. Each query observes the exact immutable
    /// successor produced by the preceding executable commands, but its
    /// generated candidate is admitted only into a discarded scratch successor.
    /// A later frontend/admission/compiler refusal or non-answer returns no
    /// result, so callers cannot expose a partial output stream or retain a
    /// partially advanced engine. Completed non-returning VM exits remain
    /// explicit in the execution batch; a presentation must inspect all of them
    /// before exposing its buffered output. A parsed empty stream completes with
    /// an identity engine/root transition and no output rows.
    pub fn execute_source_commands_with_checks(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        self.execute_source_commands_with_presentation(
            source,
            options,
            limits,
            EvaluationPresentation::Raw,
        )
    }

    /// Execute an import-free command stream with an explicitly selected
    /// evaluation presentation. `Raw` retains the original checked result;
    /// `Lean` requests actual Repr/ToString instances for supported pure values.
    pub fn execute_source_commands_with_presentation(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
        presentation: EvaluationPresentation,
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        self.execute_source_commands_with_optional_observer(
            source,
            options,
            limits,
            presentation,
            None,
        )
    }

    /// Execute once, retaining observation-only output when a later command
    /// fails. The observer receives one completed command prefix, including its
    /// warnings and guard evidence; it never receives an Engine or Environment.
    /// Its `is_complete` flag distinguishes a finished stream from a prefix.
    ///
    /// Syntax preflight failures produce no observation. Nested scoped and
    /// guarded commands form one boundary: a failed body contributes no partial
    /// query, warning or evaluation. The ordinary return value remains atomic
    /// and preserves every typed failure or nonanswer.
    pub fn execute_source_commands_with_observer(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
        presentation: EvaluationPresentation,
        observe: &mut dyn FnMut(SourceCommandObservation<'_>),
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        self.execute_source_commands_with_optional_observer(
            source,
            options,
            limits,
            presentation,
            Some(observe),
        )
    }

    fn execute_source_commands_with_optional_observer(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
        presentation: EvaluationPresentation,
        observe: Option<&mut dyn FnMut(SourceCommandObservation<'_>)>,
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        let grammar = source_check::grammar::SourceGrammar::for_engine(self, None, false)?;
        let partitioned = grammar
            .enter(|| fln_parse::partition_source_module(source))
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        if !partitioned.imports.is_empty() {
            return Err(EngineExecutionError::ImportsRequireResolver {
                imports: partitioned.imports,
            });
        }
        if partitioned.commands.is_empty() {
            let completed = self.empty_source_command_execution(options);
            if let Some(observe) = observe {
                observe(completed.observation());
            }
            return Ok(Outcome::Complete(completed));
        }
        self.execute_source_command_stream(
            partitioned.commands,
            options,
            limits,
            true,
            &[],
            None,
            None,
            None,
            presentation,
            &[(source, None)],
            None,
            observe,
            true,
            false,
        )
    }

    fn empty_source_command_execution(&self, options: &KVMap) -> SourceCommandBatchExecution {
        let root = self.logical_root(options);
        SourceCommandBatchExecution {
            scope: self.source_scope_with_options(options),
            batch: DefinitionBatchExecution {
                engine: self.clone(),
                base_logical_root: root,
                result_logical_root: root,
                executions: Vec::new(),
                source_module_order: Vec::new(),
                source_evaluation_indices: Vec::new(),
                source_admissions: Vec::new(),
                source_execution_command_indices: Vec::new(),
            },
            command_count: 0,
            execution_command_indices: Vec::new(),
            outputs: Vec::new(),
            checks: Vec::new(),
            guards: Vec::new(),
            warnings: Vec::new(),
            traces: Vec::new(),
            final_file_base: self.environment.clone(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_source_command_stream(
        &self,
        commands: Vec<(fln_parse::BytePos, &[u8])>,
        options: &KVMap,
        limits: EngineExecutionLimits,
        allow_checks: bool,
        file_starts: &[usize],
        private_module: Option<&Name>,
        source_module: Option<&Name>,
        mut public: Option<&mut source_check::modules::visibility::PublicWorld<'_>>,
        presentation: EvaluationPresentation,
        source_files: &[(&[u8], Option<&Name>)],
        mut macros: Option<&mut imported_macros::source::FileSession<'_>>,
        mut observe: Option<&mut dyn FnMut(SourceCommandObservation<'_>)>,
        retain_evaluation_candidates: bool,
        continue_on_command_error: bool,
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        use imported_macros::source::ProgramCommandSyntax;
        if let Some(reason) = macros.as_deref().and_then(|session| session.cancelled()) {
            return Ok(Outcome::Inconclusive(reason));
        }
        if macros.is_some() && !file_starts.is_empty() {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "an imported macro session belongs to exactly one source module",
            });
        }
        if commands.is_empty() {
            return Err(EngineExecutionError::EmptyBatch);
        }

        let mut command_count = commands.len();
        let sites = source_files
            .iter()
            .map(|(source, module)| source_check::source_site(source).map(|site| (site, *module)))
            .collect::<Result<Vec<_>, _>>()?;
        if sites.len() != file_starts.len() + 1 {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "source command locations disagree with the file boundaries",
            });
        }
        let mut source_file = 0usize;
        let mut executions = Vec::new();
        executions.try_reserve_exact(command_count).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source command execution results",
                requested: command_count,
            }
        })?;
        let mut execution_command_indices = Vec::new();
        execution_command_indices
            .try_reserve_exact(command_count)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source command execution index table",
                requested: command_count,
            })?;
        let mut outputs = Vec::new();
        outputs.try_reserve_exact(command_count).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source command output table",
                requested: command_count,
            }
        })?;
        let mut checks = Vec::new();
        checks.try_reserve_exact(command_count).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source command check table",
                requested: command_count,
            }
        })?;
        let mut guards: Vec<SourceGuard> = Vec::new();
        // Errors of guarded commands whose `#guard_msgs` checks errors, in command order.
        let mut guarded_errors: Vec<SourceWarning> = Vec::new();
        // Unguarded exit-1 command errors collected when continuing through a Lean-door entry module.
        let mut command_errors: Vec<SourceWarning> = Vec::new();
        let mut recovered_instance_commands = BTreeSet::new();
        let mut trace_messages = Vec::new();
        let mut trace_bytes = 0usize;
        // Where each declaration command would warn, and whether `warn.sorry` is on for it. A
        // command revisited as an `… in` body keeps the body's entry, which is the declaration's.
        let mut warning_sites: BTreeMap<usize, (fln_parse::BytePos, &[u8], bool)> = BTreeMap::new();
        // Each declaration's own syntax, offset and options, for the unused-variables linter, by
        // command and, within a `mutual` block, by member, with the block's `mutual` keyword.
        let mut lint_sites: BTreeMap<(usize, usize), LintSite> = BTreeMap::new();
        // Per-command `linter.unusedSimpArgs` usage sinks (`fln-unused-simp-args-linter-fdk7`).
        let mut simp_arg_lint_sinks: BTreeMap<usize, SimpArgLintSite<'_>> = BTreeMap::new();
        // `#exit`'s warning (`elabExit`); the partition made it the last command.
        let mut exit_warning: Option<SourceWarning> = None;
        // The pin's warning for each definition an `attribute [instance]` command adds while it
        // is neither `@[reducible]` nor `@[implicit_reducible]` (`Lean/Meta/Instances.lean:288`).
        let mut instance_attribute_warnings: Vec<SourceWarning> = Vec::new();
        let mut macro_pattern_warnings: Vec<SourceWarning> = Vec::new();
        let mut syntax_documentation_warnings: Vec<SourceWarning> = Vec::new();
        // The pin's deprecation warnings, logged while each command elaborates
        // (`Linter.checkDeprecated`). This thread's elaborations publish their uses here; the
        // uses of a command are read at the next step, before anything else runs, with the
        // environment and scope the command left.
        let deprecation_sink = fln_elab::deprecations::UseSink::install();
        let mut deprecations: Vec<SourceWarning> = Vec::new();
        let mut elaborated_command: Option<(usize, fln_parse::BytePos)> = None;
        let mut evaluation_indices = Vec::new();
        let mut evaluation_output_bytes = 0usize;
        evaluation_indices
            .try_reserve_exact(command_count)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source evaluation command index table",
                requested: command_count,
            })?;

        let mut source_admissions = Vec::new();
        source_admissions
            .try_reserve_exact(command_count)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source admission table",
                requested: command_count,
            })?;
        let base_logical_root = self.logical_root(options);
        let mut engine = self.clone();
        // A real Lean module compiles ordinary declarations even when their
        // values are never evaluated. Raw command/seed APIs keep their existing
        // admission-and-evaluation contract; neither path runs a body here.
        let check_compilation = |environment: &Environment,
                                 admission: &DeclarationBatchAdmission,
                                 index: usize,
                                 at: fln_parse::BytePos,
                                 scope: &fln_elab::source::scope::SourceScope|
         -> Result<
            (Vec<usize>, Vec<runtime::PreludeDiagnostic>),
            EngineExecutionError,
        > {
            if presentation == EvaluationPresentation::Lean && source_module.is_some() {
                let mut noncomputable = runtime::check_source_compiler_prerequisites(
                    environment,
                    admission,
                    limits.ingress,
                    scope.noncomputable_section,
                )
                .map_err(|error| EngineExecutionError::BatchCommand {
                    index,
                    error: Box::new(error),
                    at: Some(at),
                })?;
                let gen_ctor_idx_opt = Name::from_components(["genCtorIdx"]);
                let gen_ctor_idx = scope
                    .options
                    .get_bool(&gen_ctor_idx_opt, options.get_bool(&gen_ctor_idx_opt, true));
                let (extra_noncomputable, diagnostics) = runtime::check_prelude_constructions(
                    environment,
                    admission,
                    limits.ingress,
                    scope.noncomputable_section,
                    gen_ctor_idx,
                )
                .map_err(|error| EngineExecutionError::BatchCommand {
                    index,
                    error: Box::new(error),
                    at: Some(at),
                })?;
                for idx in extra_noncomputable {
                    if !noncomputable.contains(&idx) {
                        noncomputable.push(idx);
                    }
                }
                Ok((noncomputable, diagnostics))
            } else {
                Ok((Vec::new(), Vec::new()))
            }
        };
        let record_prelude_diagnostics = |command_errors: &mut Vec<SourceWarning>,
                                          diagnostics: Vec<runtime::PreludeDiagnostic>,
                                          source: &[u8],
                                          index: usize,
                                          at: fln_parse::BytePos,
                                          guarded: bool|
         -> Result<(), EngineExecutionError> {
            if diagnostics.is_empty() {
                return Ok(());
            }
            if continue_on_command_error && !guarded {
                for diagnostic in diagnostics {
                    let diag_at = if diagnostic.at_decl_name {
                        lean_declaration_name_offset(source, at.0).unwrap_or(at.0)
                    } else {
                        at.0
                    };
                    command_errors.push(SourceWarning {
                        command_index: index,
                        at: fln_parse::BytePos(diag_at),
                        message: diagnostic.message,
                        severity: SourceSeverity::CommandError(diagnostic.tag),
                        follows_output: false,
                    });
                }
                Ok(())
            } else {
                let first = diagnostics.into_iter().next().expect("non-empty");
                let inner = match first.missing_constant {
                    Some(name) => EngineExecutionError::MissingCompilerConstant { name },
                    None => EngineExecutionError::ScopeTransition {
                        message: first.message,
                    },
                };
                Err(EngineExecutionError::BatchCommand {
                    index,
                    error: Box::new(inner),
                    at: Some(at),
                })
            }
        };
        let retain_noncomputable = |admission: &mut DeclarationBatchAdmission,
                                    declarations: &[usize],
                                    index: usize,
                                    at: fln_parse::BytePos,
                                    scope: &fln_elab::source::scope::SourceScope|
         -> Result<(), EngineExecutionError> {
            if declarations.is_empty() {
                return Ok(());
            }
            for &declaration in declarations {
                admission.engine.environment = source_records::tag_noncomputable(
                    &admission.engine,
                    &admission.admissions[declaration].declaration,
                    &Name::anonymous(),
                    scope,
                )
                .map_err(|error| EngineExecutionError::BatchCommand {
                    index,
                    error: Box::new(error),
                    at: Some(at),
                })?;
            }
            admission.result_logical_root = admission.engine.logical_root(options);
            Ok(())
        };
        // Lexical scopes (`namespace`, `section`, `open`, `open … in`), as `check-source`
        // keeps them: they change name resolution and declaration names, never the
        // environment. `open A in c` is the pin's `section open A c end`.
        enum Step<'s> {
            Command {
                assigned_index: Option<usize>,
                raw_file_index: Option<usize>,
                offset: fln_parse::BytePos,
                source: &'s [u8],
                top_level: bool,
            },
            Scope(
                usize,
                fln_parse::BytePos,
                fln_parse::command_scope::ScopeCommand,
            ),
        }
        impl Step<'_> {
            fn command_index(&self, next_command_index: usize) -> usize {
                match self {
                    Self::Command { assigned_index, .. } => {
                        assigned_index.unwrap_or(next_command_index)
                    }
                    Self::Scope(index, ..) => *index,
                }
            }

            fn offset(&self) -> fln_parse::BytePos {
                match self {
                    Self::Command { offset, .. } | Self::Scope(_, offset, _) => *offset,
                }
            }
        }
        let mut file_base = engine.environment.clone();
        let mut file_starts = file_starts.iter().copied().peekable();
        let mut scopes = source_check::scopes::Scopes::new(&engine, options);
        scopes.current.private_module = private_module.cloned();
        scopes.current.source_module = source_module.cloned();
        if let Some(session) = macros.as_deref() {
            scopes.set_imported_macros(session.registry());
        }
        // The syntax a file declares extends the grammar of its commands after it
        // (`source_check::grammar`). The stream was partitioned before any of it was declared.
        let prelude_world = if presentation == EvaluationPresentation::Lean {
            source_check::grammar::PreludeWorld::EmptyClosure
        } else {
            source_check::grammar::PreludeWorld::SeedFallback
        };
        let grammar_for_file =
            |engine: &Engine,
             source: &[u8],
             parsers: Option<&imported_parsers::SourceParserProjection>| {
                if source_module.is_some() {
                    let header = source_check::modules::parse_source_header(source)
                        .map_err(NatDefinitionFrontendError::Parse)
                        .map_err(EngineExecutionError::Frontend)?;
                    source_check::grammar::SourceGrammar::for_engine_with_parsers_in_world(
                        engine,
                        source_module,
                        private_module.is_some(),
                        if private_module.is_some() {
                            !header.module_system || header.prelude
                        } else {
                            header.prelude
                        },
                        &header.imports,
                        parsers,
                        prelude_world,
                    )
                } else {
                    source_check::grammar::SourceGrammar::for_engine_with_parsers_in_world(
                        engine,
                        source_module,
                        false,
                        false,
                        &[],
                        parsers,
                        prelude_world,
                    )
                }
            };
        let mut grammar = grammar_for_file(
            &engine,
            source_files[source_file].0,
            macros.as_deref().map(|session| session.parsers()),
        )?;
        if let Some(session) = macros.as_deref() {
            grammar.bind_imported_macros(&session.registry());
        }
        grammar.extend_scopes(&mut scopes);
        let mut queue: std::collections::VecDeque<Step<'_>> = commands
            .into_iter()
            .enumerate()
            .map(|(index, (offset, source))| Step::Command {
                assigned_index: None,
                raw_file_index: Some(index),
                offset,
                source,
                top_level: true,
            })
            .collect();
        let mut next_command_index = 0usize;
        let scope_error = |index: usize, at: fln_parse::BytePos, message: String| {
            EngineExecutionError::BatchCommand {
                index,
                error: Box::new(EngineExecutionError::ScopeTransition { message }),
                at: Some(at),
            }
        };
        // Nested `… in` commands inherit already-active stream captures. A
        // local false cannot undo an enclosing capture; a local true can add
        // one. Keep that ownership separate from the innermost option map.
        let mut command_stderr_capture: Option<(usize, bool)> = None;
        let macro_error = |index, at, error: imported_macros::source::SourceMacroError| {
            EngineExecutionError::BatchCommand {
                index,
                error: Box::new(error.into_execution_error()),
                at: Some(at),
            }
        };
        // Save only immutable world handles at a top-level boundary, never a
        // second execution. Nested `... in` bodies keep their enclosing
        // boundary so a failing scoped or guarded command cannot leak rows.
        let mut prefix = observe.as_ref().map(|_| {
            (
                0usize,
                engine.clone(),
                scopes.current.clone(),
                file_base.clone(),
            )
        });
        struct StepSnapshot<'s> {
            engine: Engine,
            scopes: source_check::scopes::Scopes,
            file_base: Environment,
            public: Option<source_check::modules::visibility::PublicWorldSnapshot>,
            grammar: Option<source_check::grammar::SourceGrammarSnapshot>,
            executions_len: usize,
            evaluation_indices_len: usize,
            outputs_len: usize,
            checks_len: usize,
            source_admissions_len: usize,
            trace_messages_len: usize,
            deprecations_len: usize,
            instance_attribute_warnings_len: usize,
            macro_pattern_warnings_len: usize,
            syntax_documentation_warnings_len: usize,
            had_simp_arg_lint_sink: bool,
            warning_site: Option<(fln_parse::BytePos, &'s [u8], bool)>,
            lint_site_members: usize,
            command_stderr_capture: Option<(usize, bool)>,
        }
        let stream_result: Result<Outcome<()>, EngineExecutionError> = (|| {
            while let Some(step) = queue.pop_front() {
                if let Some(reason) = macros.as_deref().and_then(|session| session.cancelled()) {
                    // Cancellation first observed at the next top-level
                    // command must retain the command that just completed.
                    // A nested body or pending scope restoration still belongs
                    // to the enclosing command's earlier boundary.
                    if observe.is_some()
                        && let Step::Command {
                            assigned_index,
                            top_level: true,
                            ..
                        } = &step
                    {
                        prefix = Some((
                            assigned_index.unwrap_or(next_command_index),
                            engine.clone(),
                            scopes.current.clone(),
                            file_base.clone(),
                        ));
                    }
                    return Ok(Outcome::Inconclusive(reason));
                }
                if let Some((index, offset)) = elaborated_command.take() {
                    deprecations.extend(deprecation_warnings(
                        deprecation_sink.take(),
                        index,
                        offset,
                        engine.environment(),
                        &scopes.current,
                        limits.kernel,
                    )?);
                }
                let step_command_index = step.command_index(next_command_index);
                let step_offset = step.offset();
                let step_command_meta = match &step {
                    Step::Command {
                        assigned_index,
                        source,
                        top_level,
                        ..
                    } => Some((*assigned_index, *source, *top_level)),
                    Step::Scope(..) => None,
                };
                let step_allocates_index = matches!(
                    &step,
                    Step::Command {
                        assigned_index: None,
                        ..
                    }
                );
                let step_opens_temp_section = matches!(
                    &step,
                    Step::Scope(_, _, fln_parse::command_scope::ScopeCommand::Section(None))
                );
                let step_snapshot = continue_on_command_error.then(|| {
                    let step_grammar = match &step {
                        Step::Command { source, .. } => grammar.snapshot_if_declaring(source),
                        Step::Scope(..) => None,
                    };
                    StepSnapshot {
                        engine: engine.clone(),
                        scopes: scopes.clone(),
                        file_base: file_base.clone(),
                        public: public.as_deref().map(|world| world.snapshot()),
                        grammar: step_grammar,
                        executions_len: executions.len(),
                        evaluation_indices_len: evaluation_indices.len(),
                        outputs_len: outputs.len(),
                        checks_len: checks.len(),
                        source_admissions_len: source_admissions.len(),
                        trace_messages_len: trace_messages.len(),
                        deprecations_len: deprecations.len(),
                        instance_attribute_warnings_len: instance_attribute_warnings.len(),
                        macro_pattern_warnings_len: macro_pattern_warnings.len(),
                        syntax_documentation_warnings_len: syntax_documentation_warnings.len(),
                        had_simp_arg_lint_sink: simp_arg_lint_sinks
                            .contains_key(&step_command_index),
                        warning_site: warning_sites.get(&step_command_index).copied(),
                        lint_site_members: lint_sites
                            .range((step_command_index, 0)..=(step_command_index, usize::MAX))
                            .count(),
                        command_stderr_capture,
                    }
                });
                let step_result: Result<Outcome<()>, EngineExecutionError> = (|| {
                    let (command_index, raw_file_index, original_offset, command_source, top_level) =
                        match step {
                            Step::Command {
                                assigned_index,
                                raw_file_index,
                                offset,
                                source,
                                top_level,
                            } => (
                                assigned_index.unwrap_or(next_command_index),
                                raw_file_index,
                                offset,
                                source,
                                top_level,
                            ),
                            Step::Scope(index, offset, transition) => {
                                if let Some(session) = macros.as_deref() {
                                    session
                                        .check_native_control(
                                            scopes
                                                .imported_macros()
                                                .expect("imported macro file scope"),
                                            &transition,
                                        )
                                        .map_err(|error| macro_error(index, offset, error))?;
                                }
                                let transition_for_grammar = transition.clone();
                                scopes
                                    .check_limits(&transition)
                                    .map_err(|(resource, limit)| {
                                        scope_error(
                                            index,
                                            offset,
                                            format!("{resource} limit {limit} exceeded"),
                                        )
                                    })?;
                                scopes
                                    .transition_worlds(
                                        transition,
                                        engine.environment(),
                                        public.as_ref().map(|world| world.engine().environment()),
                                    )
                                    .map_err(|error| error.into_command(index, offset))?;
                                grammar.observe(&transition_for_grammar);
                                return Ok(Outcome::Complete(()));
                            }
                        };
                    if top_level && observe.is_some() {
                        prefix = Some((
                            command_index,
                            engine.clone(),
                            scopes.current.clone(),
                            file_base.clone(),
                        ));
                    }
                    elaborated_command = Some((command_index, original_offset));
                    // Consume each file boundary once, including when a temporary
                    // scope expansion revisits its original command index.
                    if raw_file_index.is_some() && file_starts.peek() == raw_file_index.as_ref() {
                        file_starts.next();
                        if sites[source_file].1.is_some() {
                            engine.environment =
                                fln_elab::source::scope::simp::export::export_source_module(
                                    &file_base,
                                    &engine.environment,
                                )
                                .map_err(|error| {
                                    scope_error(command_index, original_offset, error.to_string())
                                })?;
                        }
                        source_file += 1;
                        file_base = engine.environment.clone();
                        scopes = source_check::scopes::Scopes::new(&engine, options);
                        scopes.current.private_module = private_module.cloned();
                        scopes.current.source_module = source_module.cloned();
                        grammar = grammar_for_file(
                            &engine,
                            source_files[source_file].0,
                            macros.as_deref().map(|session| session.parsers()),
                        )?;
                        if let Some(session) = macros.as_deref() {
                            scopes.set_imported_macros(session.registry());
                            grammar.bind_imported_macros(&session.registry());
                        }
                        grammar.extend_scopes(&mut scopes);
                    }
                    if let Some(session) = macros.as_deref_mut() {
                        session.set_templates(grammar.templates()?);
                    }
                    let local_stderr_capture = scopes.current.options.get_bool(
                        &Name::from_components(["stderrAsMessages"]),
                        options.get_bool(&Name::from_components(["stderrAsMessages"]), true),
                    );
                    let isolate_stderr = match command_stderr_capture.as_mut() {
                        Some((index, active)) if *index == command_index => {
                            *active |= local_stderr_capture;
                            *active
                        }
                        _ => {
                            command_stderr_capture = Some((command_index, local_stderr_capture));
                            local_stderr_capture
                        }
                    };
                    let (site, module) = &sites[source_file];
                    scopes.current.source_site = Some(site.at_offset(original_offset));
                    if let Some(module) = module {
                        scopes.current.source_module = Some((*module).clone());
                    }
                    let control = grammar
                        .enter(|| fln_parse::command_scope::parse(command_source))
                        .map_err(|error| error.with_original_offset(original_offset))
                        .map_err(DefinitionFrontendError::Parse)
                        .map_err(|error| EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::Frontend(error)),
                            at: Some(original_offset),
                        })?;
                    if top_level
                        && !matches!(
                            control,
                            Some(fln_parse::command_scope::ScopeCommand::Trivia)
                        )
                        && let Some(session) = macros.as_deref_mut()
                    {
                        match grammar.enter(|| session.observe_top_level_command(command_source)) {
                            Outcome::Complete(()) => {}
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    }
                    if let Some(control) = control {
                        use fln_parse::command_scope::ScopeCommand;
                        let control = if let Some(session) = macros.as_deref_mut() {
                            let registry =
                                scopes.imported_macros().expect("imported macro file scope");
                            session
                                .check_native_control(registry, &control)
                                .map_err(|error| {
                                    macro_error(command_index, original_offset, error)
                                })?;
                            if matches!(control, ScopeCommand::GuardMsgs { .. }) {
                                return Err(EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(EngineExecutionError::NotImplemented {
                                        feature: "imported macro execution under `#guard_msgs`",
                                    }),
                                    at: Some(original_offset),
                                });
                            }
                            match session.expand_control(
                                &engine,
                                registry,
                                command_source,
                                control,
                                &scopes.current,
                            ) {
                                Outcome::Complete(Ok(control)) => control,
                                Outcome::Complete(Err(error)) => {
                                    return Err(macro_error(command_index, original_offset, error));
                                }
                                Outcome::Inconclusive(reason) => {
                                    return Ok(Outcome::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Ok(Outcome::InternalFault(fault));
                                }
                            }
                        } else {
                            control
                        };
                        match control {
                            ScopeCommand::Trivia => {}
                            // The command ends at its `#exit` token, so the warning sits there.
                            ScopeCommand::Exit => {
                                exit_warning = Some(SourceWarning {
                                    command_index,
                                    at: fln_parse::BytePos(
                                        original_offset.0
                                            + command_source.len().saturating_sub("#exit".len()),
                                    ),
                                    message: "using 'exit' to interrupt Lean".to_owned(),
                                    severity: SourceSeverity::Warning,
                                    follows_output: false,
                                });
                            }
                            ScopeCommand::OpenIn {
                                names,
                                scoped,
                                body,
                            } => {
                                let open = if scoped {
                                    ScopeCommand::OpenScoped(names)
                                } else {
                                    ScopeCommand::Open(names)
                                };
                                for step in [
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::Section(None),
                                    ),
                                    Step::Scope(command_index, original_offset, open),
                                    Step::Command {
                                        assigned_index: Some(command_index),
                                        raw_file_index: None,
                                        offset: fln_parse::BytePos(original_offset.0 + body),
                                        source: &command_source[body..],
                                        top_level: false,
                                    },
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::End(None),
                                    ),
                                ]
                                .into_iter()
                                .rev()
                                {
                                    queue.push_front(step);
                                }
                            }
                            // The pin's `in` macro for any other head: `section <head> <command> end`,
                            // the head run as the command it is.
                            ScopeCommand::In { head, body } => {
                                for step in [
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::Section(None),
                                    ),
                                    Step::Command {
                                        assigned_index: Some(command_index),
                                        raw_file_index: None,
                                        offset: original_offset,
                                        source: &command_source[..head],
                                        top_level: false,
                                    },
                                    Step::Command {
                                        assigned_index: Some(command_index),
                                        raw_file_index: None,
                                        offset: fln_parse::BytePos(original_offset.0 + body),
                                        source: &command_source[body..],
                                        top_level: false,
                                    },
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::End(None),
                                    ),
                                ]
                                .into_iter()
                                .rev()
                                {
                                    queue.push_front(step);
                                }
                            }
                            // The pin's `in` macro: `section set_option o v <command> end`.
                            ScopeCommand::SetOptionIn { name, value, body } => {
                                for step in [
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::Section(None),
                                    ),
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::SetOption { name, value },
                                    ),
                                    Step::Command {
                                        assigned_index: Some(command_index),
                                        raw_file_index: None,
                                        offset: fln_parse::BytePos(original_offset.0 + body),
                                        source: &command_source[body..],
                                        top_level: false,
                                    },
                                    Step::Scope(
                                        command_index,
                                        original_offset,
                                        ScopeCommand::End(None),
                                    ),
                                ]
                                .into_iter()
                                .rev()
                                {
                                    queue.push_front(step);
                                }
                            }
                            // The guarded command runs as written, as the pin's `runAndCollectMessages`
                            // runs it; its messages are judged by the presentation, against `expected`.
                            // Retain the parsed policy for the judge. A nested guard and unavailable
                            // message sources remain explicit capability refusals.
                            ScopeCommand::GuardMsgs {
                                expected,
                                specified,
                                body,
                            } => {
                                let not_implemented =
                                    |feature| EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(EngineExecutionError::NotImplemented {
                                            feature,
                                        }),
                                        at: Some(original_offset),
                                    };
                                // `#guard_msgs` is syntax `Init/Notation.lean` declares
                                // (`Lean.guardMsgsCmd`). A world built from `.olean`s that does not reach
                                // it reads the command as an unknown token, as the pin does ("expected
                                // token"); the seed stands for the implicit `Init`, which declares it.
                                if !engine.imported_modules.is_empty()
                                    && !engine
                                        .environment()
                                        .contains(&Name::from_components(["Lean", "guardMsgsCmd"]))
                                {
                                    let keyword = command_source
                                        .windows(b"#guard_msgs".len())
                                        .position(|window| window == b"#guard_msgs")
                                        .unwrap_or(0);
                                    return Err(EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::Frontend(
                                    DefinitionFrontendError::Parse(
                                        fln_parse::NatDefinitionParseError::OutsideSeedGrammar {
                                            at: fln_parse::BytePos(original_offset.0 + keyword),
                                            expected:
                                                fln_parse::NatDefinitionExpectation::DefinitionKeyword,
                                        },
                                    ),
                                )),
                                at: Some(original_offset),
                            });
                                }
                                let spec = if specified {
                                    grammar
                                        .enter(|| {
                                            fln_parse::command_scope::guard_spec::parse(
                                                command_source,
                                                body,
                                            )
                                        })
                                        .map_err(|error| {
                                            error.with_original_offset(original_offset)
                                        })
                                        .map_err(|error| EngineExecutionError::BatchCommand {
                                            index: command_index,
                                            error: Box::new(EngineExecutionError::Frontend(
                                                DefinitionFrontendError::Parse(error),
                                            )),
                                            at: Some(original_offset),
                                        })?
                                } else {
                                    fln_parse::command_scope::guard_spec::GuardSpec::default()
                                };
                                if spec.positions {
                                    return Err(not_implemented(
                                        "`#guard_msgs` with message positions",
                                    ));
                                }
                                // We cannot recover and reproduce failed command diagnostics yet.
                                // Never implement `drop error` by ignoring a failed computation.
                                if spec
                                    .action(fln_parse::command_scope::guard_spec::Severity::Error)
                                    == fln_parse::command_scope::guard_spec::Action::Drop
                                {
                                    return Err(not_implemented(
                                        "`#guard_msgs` dropping error messages",
                                    ));
                                }
                                if guards
                                    .last()
                                    .is_some_and(|guard| guard.command_index == command_index)
                                {
                                    return Err(not_implemented(
                                        "`#guard_msgs` inside `#guard_msgs`",
                                    ));
                                }
                                // The pin passes such a guard by capturing the command's errors or
                                // warnings, whose text this engine does not reproduce. Running the command
                                // here would turn the pin's pass into a rejection. The warnings it does
                                // reproduce ([`reproduced_warning`]) are judged. Expected `trace:`
                                // lines run: goal traces are reproduced and routed at trace severity, and
                                // the `lean` front door makes any mismatch against an expected trace a
                                // non-answer rather than a rejection (fln-guard-msgs-trace-severity-iss2).
                                // The source command below decides which errors it can reproduce.
                                if expected.lines().any(|line| {
                                    let line = line.trim_start();
                                    line.starts_with("warning:")
                                        && !reproduced_warning(line, engine.environment())
                                }) {
                                    return Err(not_implemented(
                                        "`#guard_msgs` expecting an error or warning message",
                                    ));
                                }
                                guards.push(SourceGuard {
                                    command_index,
                                    expected,
                                    spec,
                                });
                                queue.push_front(Step::Command {
                                    assigned_index: Some(command_index),
                                    raw_file_index: None,
                                    offset: fln_parse::BytePos(original_offset.0 + body),
                                    source: &command_source[body..],
                                    top_level: false,
                                });
                            }
                            ScopeCommand::Namespace(_)
                            | ScopeCommand::InitQuot
                            | ScopeCommand::AddDeclDoc(_)
                            | ScopeCommand::Section(_)
                            | ScopeCommand::SectionWithModifiers { .. }
                            | ScopeCommand::End(_)
                            | ScopeCommand::Open(_)
                            | ScopeCommand::OpenExplicit { .. }
                            | ScopeCommand::OpenHiding { .. }
                            | ScopeCommand::OpenRenaming { .. }
                            | ScopeCommand::OpenScoped(_)
                            | ScopeCommand::SetOption { .. }
                            | ScopeCommand::Universe(_)
                            | ScopeCommand::Variable(_)
                            | ScopeCommand::Include(_)
                            | ScopeCommand::Omit(_)
                            | ScopeCommand::OmitBinders(_)
                            | ScopeCommand::Simp(_)
                            | ScopeCommand::Symm(_)
                            | ScopeCommand::Ext(_)
                            | ScopeCommand::Grind(_)
                            | ScopeCommand::CustomEliminator(_)
                            | ScopeCommand::GrindPattern(_)
                            | ScopeCommand::ConstructorElims(_)
                            | ScopeCommand::Executable(_)
                            | ScopeCommand::Instance(_)
                            | ScopeCommand::Export { .. }
                            | ScopeCommand::Reducibility(_) => {
                                let control_for_grammar = control.clone();
                                // Read before the attribute applies: the status it finds is the
                                // declaration's own.
                                let unmarked: Vec<(fln_parse::BytePos, Name)> = match &control {
                                    ScopeCommand::Instance(attribute) => {
                                        source_check::instance_attributes::unmarked_definitions(
                                            engine.environment(),
                                            &scopes.current,
                                            attribute,
                                        )
                                        .into_iter()
                                        .map(|name| (attribute.at, name))
                                        .collect()
                                    }
                                    _ => Vec::new(),
                                };
                                let control = match control {
                                    ScopeCommand::Variable(syntax) => ScopeCommand::Variable(
                                        grammar
                                            .expand_syntax(&syntax)
                                            .map_err(|error| {
                                                error.with_original_offset(original_offset)
                                            })
                                            .map_err(DefinitionFrontendError::Parse)
                                            .map_err(EngineExecutionError::Frontend)
                                            .map_err(|error| {
                                                EngineExecutionError::BatchCommand {
                                                    index: command_index,
                                                    error: Box::new(error),
                                                    at: Some(original_offset),
                                                }
                                            })?,
                                    ),
                                    other => other,
                                };
                                let command_base = engine.logical_root(options);
                                match source_check::apply_module_control_command(
                                    &mut engine,
                                    &mut scopes,
                                    &file_base,
                                    control,
                                    limits.admission(),
                                    (0, command_index, original_offset.0),
                                    public.as_deref_mut(),
                                    options,
                                )
                                .map_err(|error| {
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error.into_execution_error()),
                                        at: Some(original_offset),
                                    }
                                })? {
                                    Outcome::Complete(admissions) => {
                                        grammar.observe(&control_for_grammar);
                                        if !admissions.is_empty() {
                                            for admitted in &admissions {
                                                scopes.admitted(&admitted.declaration);
                                            }
                                            source_records::push_command_admission(
                                                &mut source_admissions,
                                                SourceCommandAdmission {
                                                    command_index,
                                                    admission: DeclarationBatchAdmission {
                                                        engine: engine.clone(),
                                                        base_logical_root: command_base,
                                                        result_logical_root: engine
                                                            .logical_root(options),
                                                        admissions,
                                                        local_instance: None,
                                                        local_symm: Vec::new(),
                                                        local_ext: Vec::new(),
                                                        local_custom_eliminators: Vec::new(),
                                                        local_named_simp: Vec::new(),
                                                    },
                                                },
                                            );
                                        }
                                    }
                                    Outcome::Inconclusive(reason) => {
                                        return Ok(Outcome::Inconclusive(reason));
                                    }
                                    Outcome::InternalFault(fault) => {
                                        return Ok(Outcome::InternalFault(fault));
                                    }
                                }
                                instance_attribute_warnings.extend(unmarked.into_iter().map(
                                    |(at, name)| SourceWarning {
                                        command_index,
                                        at: fln_parse::BytePos(original_offset.0 + at.0),
                                        message: linters::unmarked_instance_message(&name),
                                        severity: SourceSeverity::Warning,
                                        follows_output: false,
                                    },
                                ));
                            }
                        }
                        return Ok(Outcome::Complete(()));
                    }
                    // Syntax registration admits generated parser data without executing it.
                    if grammar
                        .declare_checked(
                            &engine,
                            command_source,
                            source_check::grammar::resolver(engine.environment(), &scopes.current),
                            |name| engine.environment().contains(name),
                        )
                        .map_err(|error| EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(error),
                            at: Some(original_offset),
                        })?
                    {
                        if let Some(session) = macros.as_deref() {
                            session
                                .check_native_syntax_declaration(
                                    scopes.imported_macros().expect("imported macro file scope"),
                                )
                                .map_err(|error| {
                                    macro_error(command_index, original_offset, error)
                                })?;
                            grammar.export_native().map_err(|error| {
                                EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                }
                            })?;
                        }
                        macro_pattern_warnings.extend(
                            grammar
                                .macro_warnings(&scopes.current.options)
                                .iter()
                                .map(|binder| SourceWarning {
                                    command_index,
                                    at: fln_parse::BytePos(original_offset.0 + binder.at),
                                    message: unused_variables::message(&binder.name),
                                    severity: SourceSeverity::Warning,
                                    follows_output: true,
                                }),
                        );
                        // Grammar declarations take this early route instead of ordinary declaration
                        // admission. They still run the documentation linter under their own options.
                        if linters::missing_docs_enabled(&scopes.current.options)
                            && let Some(parsed) = grammar.declared_command()
                        {
                            let lints = linters::MissingDocs::new(engine.environment())
                                .lint(parsed.syntax(), &scopes.current.options, &scopes.current)
                                .map_err(|feature| EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(EngineExecutionError::NotImplemented {
                                        feature,
                                    }),
                                    at: Some(original_offset),
                                })?;
                            syntax_documentation_warnings.extend(lints.into_iter().map(|lint| {
                                SourceWarning {
                                    command_index,
                                    at: fln_parse::BytePos(
                                        original_offset.0
                                            + parsed
                                                .source_view()
                                                .to_original(fln_parse::BytePos(lint.at))
                                                .0,
                                    ),
                                    message: lint.message,
                                    severity: SourceSeverity::Warning,
                                    follows_output: true,
                                }
                            }));
                        }
                        let parser_scope =
                            grammar.parser_scope(&scopes.current).map_err(|error| {
                                EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                }
                            })?;
                        match grammar
                            .admit_parser(&engine, options, limits.admission(), &parser_scope)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })? {
                            Outcome::Complete(Some(admission)) => {
                                if grammar.exports_parser() {
                                    let Some(public) = public.as_deref_mut() else {
                                        return Err(EngineExecutionError::UnexpectedPublication {
                                            detail: "a module parser requires its checked public predecessor",
                                        });
                                    };
                                    let mut public_scope = scopes.public_scope();
                                    public_scope.expose_definitions =
                                        parser_scope.expose_definitions;
                                    match public
                                        .admit_parser_interface(
                                            &engine,
                                            &admission,
                                            &public_scope,
                                            options,
                                            limits.admission(),
                                        )
                                        .map_err(|error| EngineExecutionError::BatchCommand {
                                            index: command_index,
                                            error: Box::new(error),
                                            at: Some(original_offset),
                                        })? {
                                        Outcome::Complete(()) => {}
                                        Outcome::Inconclusive(reason) => {
                                            return Ok(Outcome::Inconclusive(reason));
                                        }
                                        Outcome::InternalFault(fault) => {
                                            return Ok(Outcome::InternalFault(fault));
                                        }
                                    }
                                }
                                for row in &admission.admissions {
                                    scopes.admitted(&row.declaration);
                                }
                                engine = admission.engine.clone();
                                source_records::push_command_admission(
                                    &mut source_admissions,
                                    SourceCommandAdmission {
                                        command_index,
                                        admission,
                                    },
                                );
                            }
                            Outcome::Complete(None) => {}
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                        grammar.extend_scopes(&mut scopes);
                        return Ok(Outcome::Complete(()));
                    }
                    let mut expanded = if let Some(session) = macros.as_deref_mut() {
                        let result = grammar.enter(|| {
                            session.expand_program_command(
                                &engine,
                                scopes.imported_macros().expect("imported macro file scope"),
                                command_source,
                                &scopes.current,
                            )
                        });
                        match result {
                            Outcome::Complete(Ok(parsed)) => Some(parsed),
                            Outcome::Complete(Err(error)) => {
                                return Err(macro_error(command_index, original_offset, error));
                            }
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    } else {
                        grammar
                            .enter(|| {
                                if let Some(parsed) =
                                    source_records::parse_deriving_command(command_source)?
                                {
                                    return Ok(Some(ProgramCommandSyntax::Deriving(
                                        parsed.syntax().clone(),
                                    )));
                                }
                                let Ok(parsed) = fln_parse::parse_source_command(command_source)
                                else {
                                    return Ok(None);
                                };
                                if !fln_parse::extensions::is_active_command_macro(parsed.syntax())
                                {
                                    return Ok(None);
                                }
                                let parsed = parsed
                                    .expanded()
                                    .map_err(DefinitionFrontendError::Parse)
                                    .map_err(EngineExecutionError::Frontend)?;
                                ProgramCommandSyntax::from_expanded_command(parsed)
                                .map(Some)
                                .map_err(
                                    imported_macros::source::SourceMacroError::into_execution_error,
                                )
                            })
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                    };
                    let mut scope = if public.is_some() {
                        let scope = match &expanded {
                            Some(ProgramCommandSyntax::Deriving(syntax)) => {
                                fln_elab::source::deriving::prepare_existing(
                                    syntax,
                                    engine.environment(),
                                    limits.kernel,
                                    &scopes.current,
                                )
                                .map(|request| request.scope)
                                .map_err(DefinitionFrontendError::Elaborate)
                            }
                            Some(ProgramCommandSyntax::Mutual(members)) => scopes
                                .current
                                .for_mutual_declarations(members)
                                .map_err(DefinitionFrontendError::Elaborate),
                            Some(ProgramCommandSyntax::Single(parsed))
                                if matches!(
                                    parsed.kind(),
                                    SourceCommandKind::Definition | SourceCommandKind::Example
                                ) =>
                            {
                                scopes
                                    .current
                                    .for_declaration(parsed.syntax())
                                    .map_err(DefinitionFrontendError::Elaborate)
                            }
                            _ => grammar.enter(|| scopes.command_scope(command_source)),
                        };
                        let mut scope =
                            scope.map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::Frontend(error)),
                                at: Some(original_offset),
                            })?;
                        if expanded.is_some() && scope.exports_declaration() {
                            scope.instance_scopes = scopes.public_scope().instance_scopes;
                        }
                        scope
                    } else {
                        scopes.current.clone()
                    };
                    if let Some(session) = macros.as_deref_mut() {
                        match session.bind_tactics(
                            scopes.imported_macros().expect("imported macro file scope"),
                            command_source,
                            &mut scope,
                        ) {
                            Outcome::Complete(Ok(())) => {}
                            Outcome::Complete(Err(error)) => {
                                return Err(macro_error(command_index, original_offset, error));
                            }
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    }
                    // The equation theorems this command names, generated and admitted before it, as
                    // the pin's reserved-name action adds them when it resolves the name.
                    if public.is_none()
                        && (expanded.is_some()
                            || source_records::may_name_equation_theorems(command_source))
                    {
                        // Mixed dispatch already returned the authoritative syntax.
                        // Re-expanding the source here would replay native templates
                        // solely to discard them during equation-name discovery.
                        let parsed = expanded.is_none().then(|| {
                            grammar.enter(|| {
                                fln_parse::parse_source_command(command_source).and_then(|parsed| {
                                    grammar.expand_command(
                                        parsed,
                                        source_check::grammar::resolver(
                                            engine.environment(),
                                            &scope,
                                        ),
                                    )
                                })
                            })
                        });
                        let members = match &parsed {
                            Some(Err(_)) => grammar
                                .enter(|| fln_parse::command_scope::mutual::parse(command_source))
                                .ok()
                                .flatten(),
                            _ => None,
                        };
                        let syntaxes: Vec<&fln_syntax::tree::Syntax> = match &expanded {
                            Some(parsed) => parsed.syntaxes(),
                            None => match (&parsed, &members) {
                                (Some(Ok(parsed)), _) => vec![parsed.syntax()],
                                (_, Some(members)) => members.iter().collect(),
                                _ => Vec::new(),
                            },
                        };
                        if !syntaxes.is_empty() {
                            let realized = grammar
                                .enter(|| {
                                    engine.realize_equation_theorems(
                                        &syntaxes,
                                        &scope,
                                        options,
                                        limits.admission(),
                                        Some(&file_base),
                                    )
                                })
                                .map_err(|error| EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                })?;
                            match realized {
                                Outcome::Complete(Some(admission)) => {
                                    scopes
                                        .admitted_batch(
                                            &admission,
                                            admission.engine.environment(),
                                            None,
                                        )
                                        .map_err(|error| {
                                            error.into_command(command_index, original_offset)
                                        })?;
                                    engine = admission.engine.clone();
                                    source_records::push_command_admission(
                                        &mut source_admissions,
                                        SourceCommandAdmission {
                                            command_index,
                                            admission,
                                        },
                                    );
                                }
                                Outcome::Complete(None) => {}
                                Outcome::Inconclusive(reason) => {
                                    return Ok(Outcome::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Ok(Outcome::InternalFault(fault));
                                }
                            }
                        }
                    }
                    let warn_sorry = scope
                        .options
                        .get_bool(&Name::from_components(["warn", "sorry"]), true);
                    warning_sites
                        .insert(command_index, (original_offset, command_source, warn_sorry));
                    // A command this parse does not read is not linted; its own path reports it. A
                    // `mutual` block is linted member by member, each at its own offset in the block.
                    let (members, block) = match grammar
                        .enter(|| fln_parse::parse_source_command(command_source))
                    {
                        // The pin lints every command; a query's term (`#check`, `#eval`, `#reduce`)
                        // binds variables as a declaration does.
                        Ok(parsed)
                            if ["declaration", "check", "eval", "evalBang"].iter().any(
                                |kind| {
                                    parsed.syntax().kind()
                                        == Some(&unused_variables::parser_kind(&["Command", kind]))
                                },
                            ) || unused_variables::is_reduce(parsed.syntax())
                                || linters::has_missing_docs_handler(parsed.syntax()) =>
                        {
                            (vec![(fln_parse::BytePos(0), parsed.syntax().clone())], None)
                        }
                        _ => (
                            grammar
                                .enter(|| {
                                    fln_parse::command_scope::mutual::parse_with_offsets(
                                        command_source,
                                    )
                                })
                                .ok()
                                .flatten()
                                .unwrap_or_default(),
                            fln_parse::command_scope::mutual::keyword_offset(command_source)
                                .map(|at| fln_parse::BytePos(original_offset.0 + at.0)),
                        ),
                    };
                    for (member, (at, syntax)) in members.into_iter().enumerate() {
                        lint_sites.insert(
                            (command_index, member),
                            (
                                fln_parse::BytePos(original_offset.0 + at.0),
                                syntax,
                                scope.options.clone(),
                                block,
                                // Documentation visibility is the lexical default, before this
                                // declaration's explicit `public`/`private` modifier is applied.
                                scopes.current.clone(),
                            ),
                        );
                    }
                    if block.is_none()
                        && engine
                            .environment()
                            .find(&Name::from_components(["sorryAx"]))
                            .is_some()
                        && unused_variables::linter_value(
                            &scope.options,
                            &["linter", "unusedSimpArgs"],
                        )
                    {
                        let sink = fln_elab::source::scope::simp::lint::SimpArgLintSink::new();
                        scope.simp_arg_lint = Some(sink.clone());
                        simp_arg_lint_sinks.insert(
                            command_index,
                            SimpArgLintSite {
                                offset: original_offset,
                                command_source,
                                options: scope.options.clone(),
                                source_site: scope.source_site.clone(),
                                sink,
                            },
                        );
                    }
                    // Recovery for exported declarations must preserve both module worlds.
                    let guarded_error = guard_checks_expected_error(guards.last(), command_index);
                    if guarded_error && scope.exports_declaration() {
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::NotImplemented {
                                feature: "`#guard_msgs` expecting an error or warning message",
                            }),
                            at: Some(original_offset),
                        });
                    }
                    if scope.exports_declaration()
                        && let Some(public) = public.as_deref_mut()
                    {
                        // Native evaluation executes the complete checked command
                        // world, including implementations behind public headers.
                        // Logical elaboration still uses the selected public/private
                        // scopes, and its resulting auxiliaries pass both checkers.
                        let native_capture = (presentation == EvaluationPresentation::Lean
                            && isolate_stderr)
                            .then(|| {
                                source_execution::NativeCaptureBuffer::new(
                                    evaluation_output_bytes,
                                    false,
                                )
                            });
                        let is_theorem = grammar.enter(|| match expanded.as_ref() {
                            Some(ProgramCommandSyntax::Single(parsed)) => {
                                fln_elab::source::is_theorem(parsed.syntax())
                            }
                            Some(_) => false,
                            None => fln_parse::parse_source_command(command_source)
                                .is_ok_and(|parsed| fln_elab::source::is_theorem(parsed.syntax())),
                        });
                        let is_async_theorem = is_theorem
                            && scope.options.get_bool(
                                &Name::from_components(["Elab", "async"]),
                                options.get_bool(&Name::from_components(["Elab", "async"]), true),
                            );
                        let public_scope =
                            native_scope(&scope, &engine, options, limits, native_capture.clone());
                        let mut private_scope = native_scope(
                            &scopes.current,
                            &engine,
                            options,
                            limits,
                            native_capture.clone(),
                        );
                        private_scope.simp_arg_lint = scope.simp_arg_lint.clone();
                        let (mut next, mut admission) = match grammar
                            .enter(|| match expanded.take() {
                                Some(parsed) => public.admit_command_syntax(
                                    &engine,
                                    command_source,
                                    parsed.into_scoped()?,
                                    options,
                                    limits.admission(),
                                    &public_scope,
                                    &private_scope,
                                ),
                                None => public.admit_command(
                                    &engine,
                                    command_source,
                                    options,
                                    limits.admission(),
                                    &public_scope,
                                    &private_scope,
                                ),
                            })
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                            Outcome::Complete(result) => result,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        flush_native_capture(
                            native_capture.as_ref(),
                            &mut evaluation_output_bytes,
                            &mut trace_messages,
                            &mut trace_bytes,
                            command_index,
                            original_offset,
                            !is_async_theorem,
                        )?;
                        let (noncomputable, prelude_diagnostics) = check_compilation(
                            next.environment(),
                            &admission,
                            command_index,
                            original_offset,
                            &scope,
                        )?;
                        if !noncomputable.is_empty() {
                            // Preserve the checked public/private split. Publish
                            // only the new compiler-effect metadata into both
                            // worlds; never replay the public axiom over a private
                            // implementation or duplicate a private registration.
                            let mut tagged_public = public.engine().clone();
                            for &declaration in &noncomputable {
                                tagged_public.environment = source_records::tag_noncomputable(
                                    &tagged_public,
                                    &admission.admissions[declaration].declaration,
                                    &Name::anonymous(),
                                    &scope,
                                )
                                .map_err(|error| EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                })?;
                            }
                            next = match public.publish(
                                &next,
                                tagged_public,
                                Vec::new(),
                                &scope,
                                options,
                            )? {
                                Outcome::Complete(engine) => engine,
                                Outcome::Inconclusive(reason) => {
                                    return Ok(Outcome::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Ok(Outcome::InternalFault(fault));
                                }
                            };
                            retain_noncomputable(
                                &mut admission,
                                &noncomputable,
                                command_index,
                                original_offset,
                                &scope,
                            )?;
                        }
                        engine = next;
                        scopes
                            .admitted_batch(
                                &admission,
                                engine.environment(),
                                Some(public.engine().environment()),
                            )
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission,
                            },
                        );
                        let guarded = guards
                            .last()
                            .is_some_and(|guard| guard.command_index == command_index);
                        record_prelude_diagnostics(
                            &mut command_errors,
                            prelude_diagnostics,
                            source_files[source_file].0,
                            command_index,
                            original_offset,
                            guarded,
                        )?;
                        return Ok(Outcome::Complete(()));
                    }
                    let admission_batch = match &expanded {
                        Some(
                            ProgramCommandSyntax::Mutual(_) | ProgramCommandSyntax::Deriving(_),
                        ) => true,
                        Some(ProgramCommandSyntax::Single(_)) => false,
                        None => grammar
                            .enter(|| fln_parse::command_scope::mutual::parse(command_source))
                            .map_err(|error| error.with_original_offset(original_offset))
                            .map_err(DefinitionFrontendError::Parse)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::Frontend(error)),
                                at: Some(original_offset),
                            })?
                            .is_some(),
                    };
                    if admission_batch {
                        // Keep complete mutual and standalone deriving groups on the existing two-checker
                        // admission path. Never publish members sequentially or treat
                        // declarations as VM executions merely to advance the stream.
                        let mut admission = match grammar
                            .enter(|| match expanded.take() {
                                Some(parsed) => engine.admit_scoped_command_syntax_with_base(
                                    command_source,
                                    parsed.into_scoped()?,
                                    options,
                                    limits.admission(),
                                    &scope,
                                    Some(&file_base),
                                ),
                                None => engine.admit_source_command_in_scope(
                                    command_source,
                                    options,
                                    limits.admission(),
                                    &scope,
                                ),
                            })
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        let (noncomputable, prelude_diagnostics) = check_compilation(
                            admission.engine.environment(),
                            &admission,
                            command_index,
                            original_offset,
                            &scope,
                        )?;
                        retain_noncomputable(
                            &mut admission,
                            &noncomputable,
                            command_index,
                            original_offset,
                            &scope,
                        )?;
                        scopes
                            .admitted_batch(&admission, admission.engine.environment(), None)
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        engine = admission.engine.clone();
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission,
                            },
                        );
                        let guarded = guards
                            .last()
                            .is_some_and(|guard| guard.command_index == command_index);
                        record_prelude_diagnostics(
                            &mut command_errors,
                            prelude_diagnostics,
                            source_files[source_file].0,
                            command_index,
                            original_offset,
                            guarded,
                        )?;
                        return Ok(Outcome::Complete(()));
                    }
                    let parsed = match expanded.take() {
                        Some(ProgramCommandSyntax::Single(parsed)) => *parsed,
                        Some(
                            ProgramCommandSyntax::Mutual(_) | ProgramCommandSyntax::Deriving(_),
                        ) => {
                            return Err(EngineExecutionError::UnexpectedPublication {
                                detail: "an expanded declaration group escaped batch admission",
                            });
                        }
                        None => grammar
                            .enter(|| {
                                fln_parse::parse_source_command(command_source).and_then(|parsed| {
                                    grammar.expand_command(
                                        parsed,
                                        source_check::grammar::resolver(
                                            engine.environment(),
                                            &scope,
                                        ),
                                    )
                                })
                            })
                            .map_err(|error| error.with_original_offset(original_offset))
                            .map_err(DefinitionFrontendError::Parse)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::Frontend(error)),
                                at: Some(original_offset),
                            })?,
                    };
                    // An inline `@[simp]` is registered (or, on an example, refused) only by the
                    // admission path `check_source_files` uses; the paths below would drop it.
                    let has_inline_simp = matches!(
                        parsed.kind(),
                        SourceCommandKind::Definition | SourceCommandKind::Example
                    ) && (fln_elab::source::scope::simp::registration(
                        parsed.syntax(),
                    )
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)
                    .map_err(|error| EngineExecutionError::BatchCommand {
                        index: command_index,
                        error: Box::new(error),
                        at: Some(original_offset),
                    })?
                    .is_some()
                        || !fln_elab::source::scope::simp::named::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty()
                        || fln_elab::source::scope::simp::reducibility(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_some());
                    let has_inline_default =
                        matches!(
                            parsed.kind(),
                            SourceCommandKind::Definition | SourceCommandKind::Example
                        ) && !fln_elab::source::default_instance_registration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    let has_inline_symm =
                        matches!(
                            parsed.kind(),
                            SourceCommandKind::Definition | SourceCommandKind::Example
                        ) && !fln_elab::source::scope::symm::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    let has_inline_ext =
                        matches!(
                            parsed.kind(),
                            SourceCommandKind::Definition | SourceCommandKind::Example
                        ) && !fln_elab::source::scope::ext::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    let has_inline_grind =
                        matches!(
                            parsed.kind(),
                            SourceCommandKind::Definition | SourceCommandKind::Example
                        ) && !fln_elab::source::scope::grind::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    let has_deriving = parsed.kind() == SourceCommandKind::Definition
                        && fln_elab::source::deriving::prepare(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_some_and(|request| !request.handlers.is_empty());
                    // The pin keeps a definition whose code generation fails: `addAndCompile` logs
                    // "failed to compile definition, …" (or that a root `main` has a type the compiler
                    // does not run) after kernel admission and the file goes on.
                    // Under a guard expecting an error, such a definition is admitted uncompiled, as a
                    // `noncomputable section` admits it, and that message is logged for the guard.
                    let mut guarded_compile_error = None;
                    if guarded_error
                        && parsed.kind() == SourceCommandKind::Definition
                        && !(has_inline_simp
                            || has_inline_default
                            || has_inline_symm
                            || has_inline_ext
                            || has_inline_grind)
                        && let Err(error) = grammar.enter(|| {
                            fln_elab::elaborate_definition_in_scope_with_budget(
                                parsed.syntax(),
                                engine.environment(),
                                limits.kernel,
                                &scope,
                            )
                        })
                    {
                        use fln_elab::source::{SourceInferenceError, scope::ScopeError};
                        match &error {
                            fln_elab::NatDefinitionElabError::Inference(
                                SourceInferenceError::NameScope(
                                    ScopeError::AuxiliaryDeclared(_) | ScopeError::ReservedName(_),
                                ),
                            ) => {
                                // The pin's `checkNotAlreadyDeclared` stops before the body. A
                                // conflict detected by `ensureEqnReservedNamesAvailable` can follow
                                // earlier body diagnostics or admission of an async statement.
                                guarded_errors.push(SourceWarning {
                                    command_index,
                                    at: original_offset,
                                    message: error.to_string(),
                                    severity: SourceSeverity::Error,
                                    follows_output: false,
                                });
                                return Ok(Outcome::Complete(()));
                            }
                            fln_elab::NatDefinitionElabError::Inference(
                                SourceInferenceError::NoncomputableDependency(_)
                                | SourceInferenceError::InvalidMainType { .. },
                            ) if !scope.noncomputable_section => {
                                guarded_compile_error = Some(error.to_string());
                                scope.noncomputable_section = true;
                            }
                            _ => {}
                        }
                    }
                    let guarded_recovery_definition = guarded_error
                        && scope.private_module.is_none()
                        && !scope.noncomputable_section
                        && fln_elab::source::is_guarded_recovery_definition(parsed.syntax());
                    if guarded_error
                        && guarded_compile_error.is_none()
                        && !guarded_recovery_definition
                        && !(matches!(
                            parsed.kind(),
                            SourceCommandKind::Check | SourceCommandKind::Example
                        ) && !(has_inline_simp
                            || has_inline_default
                            || has_inline_symm
                            || has_inline_ext
                            || has_inline_grind))
                    {
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::NotImplemented {
                                feature: "`#guard_msgs` expecting an error or warning message",
                            }),
                            at: Some(original_offset),
                        });
                    }
                    if fln_elab::source::is_theorem(parsed.syntax())
                        && (macros.is_some()
                            || source_records::may_name_equation_theorems(command_source))
                        && let Some(public) = public.as_deref_mut()
                    {
                        // Generate eligible public equations before the private proof,
                        // but commit both worlds only after that whole proof succeeds.
                        let observed = fln_elab::source::trace::may_emit_trace(
                            parsed.syntax(),
                            &scope.options,
                        )
                        .then_some(&parsed);
                        let result = match grammar
                            .enter(|| {
                                if macros.is_some() {
                                    public.admit_private_command_syntax(
                                        &engine,
                                        command_source,
                                        imported_macros::source::scoped_command(parsed.clone())?,
                                        options,
                                        limits.admission(),
                                        &scope,
                                        &file_base,
                                    )
                                } else {
                                    public.admit_private_command(
                                        &engine,
                                        command_source,
                                        options,
                                        limits.admission(),
                                        &scope,
                                        &file_base,
                                        observed,
                                    )
                                }
                            })
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                            Outcome::Complete(result) => result,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        source_records::traces::append(
                            &mut trace_messages,
                            &mut trace_bytes,
                            result.traces,
                            &parsed,
                            result.engine.environment(),
                            command_index,
                            original_offset,
                            Some(&grammar.notations()),
                        )?;
                        scopes
                            .admitted_batch(
                                &result.admission,
                                result.engine.environment(),
                                Some(public.engine().environment()),
                            )
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        engine = result.engine;
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission: result.admission,
                            },
                        );
                        return Ok(Outcome::Complete(()));
                    }
                    if matches!(
                        parsed.kind(),
                        SourceCommandKind::Check | SourceCommandKind::Example
                    ) && !(has_inline_simp
                        || has_inline_default
                        || has_inline_symm
                        || has_inline_ext
                        || has_inline_grind)
                    {
                        let is_example = parsed.kind() == SourceCommandKind::Example;
                        if !allow_checks && !is_example {
                            return Err(EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::StandaloneCheckRequired),
                                at: Some(original_offset),
                            });
                        }
                        let native_capture = (presentation == EvaluationPresentation::Lean
                            && isolate_stderr)
                            .then(|| {
                                source_execution::NativeCaptureBuffer::new(
                                    evaluation_output_bytes,
                                    !is_example,
                                )
                            });
                        let observed = if is_example
                            && fln_elab::source::trace::may_emit_trace(
                                parsed.syntax(),
                                &scope.options,
                            ) {
                            let scope = native_scope(
                                &scope,
                                &engine,
                                options,
                                limits,
                                native_capture.clone(),
                            );
                            engine.check_observed_source_example(
                                parsed,
                                options,
                                limits.admission(),
                                command_index,
                                &scope,
                            )
                        } else {
                            // Both commands admit native decision axioms into their scratch successor.
                            let scope = native_scope(
                                &scope,
                                &engine,
                                options,
                                limits,
                                native_capture.clone(),
                            );
                            engine
                                .check_parsed_source_command_in_scope(
                                    parsed,
                                    options,
                                    limits.admission(),
                                    command_index,
                                    &scope,
                                )
                                .map(|outcome| outcome.map_complete(|check| (check, Vec::new())))
                        };
                        let (mut checked, traces) = match observed {
                            Ok(Outcome::Complete(checked)) => checked,
                            Ok(Outcome::Inconclusive(reason)) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Ok(Outcome::InternalFault(fault)) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                            Err(error) => {
                                // Under a `#guard_msgs` that checks errors, an `example` or `#check`
                                // that fails to elaborate logs its error, which the guard judges as
                                // the pin's message, and declares nothing. A resource stop, an
                                // inconclusive check or a kernel answer still ends the batch.
                                if let Some(message) = guarded_elaboration_error(
                                    guards.last(),
                                    command_index,
                                    &error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                ) {
                                    flush_native_capture(
                                        native_capture.as_ref(),
                                        &mut evaluation_output_bytes,
                                        &mut trace_messages,
                                        &mut trace_bytes,
                                        command_index,
                                        original_offset,
                                        true,
                                    )?;
                                    guarded_errors.push(SourceWarning {
                                        command_index,
                                        at: original_offset,
                                        message,
                                        severity: SourceSeverity::Error,
                                        follows_output: false,
                                    });
                                    return Ok(Outcome::Complete(()));
                                }
                                return Err(batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                ));
                            }
                        };
                        flush_native_capture(
                            native_capture.as_ref(),
                            &mut evaluation_output_bytes,
                            &mut trace_messages,
                            &mut trace_bytes,
                            command_index,
                            original_offset,
                            true,
                        )?;
                        source_records::traces::append(
                            &mut trace_messages,
                            &mut trace_bytes,
                            traces,
                            &checked.parsed,
                            engine.environment(),
                            command_index,
                            original_offset,
                            Some(&grammar.notations()),
                        )?;
                        // A `#check` line prints through the notations active at its command.
                        if !is_example {
                            checked.notations = grammar.notations();
                        }
                        let check_index = checks.len();
                        checks.push(checked);
                        outputs.push(if is_example {
                            SourceCommandOutput::Example {
                                command_index,
                                check_index,
                            }
                        } else {
                            SourceCommandOutput::Check {
                                command_index,
                                check_index,
                            }
                        });
                        return Ok(Outcome::Complete(()));
                    }

                    let is_instance = parsed.kind() == fln_parse::SourceCommandKind::Definition
                        && fln_elab::source::instance_registration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_some();
                    // A noncomputable declaration is checked, never compiled (the pin's `noncomputableExt`).
                    let is_noncomputable = parsed.kind()
                        == fln_parse::SourceCommandKind::Definition
                        && fln_elab::source::noncomputable_registration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_some();
                    // A `@[macro_inline]` tag is recorded only by the admission path below.
                    let has_macro_inline = parsed.kind()
                        == fln_parse::SourceCommandKind::Definition
                        && fln_elab::source::scope::simp::macro_inline(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?;
                    let has_executable = parsed.kind() == fln_parse::SourceCommandKind::Definition
                        && !fln_elab::source::scope::executable::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    let has_eliminator = parsed.kind() == fln_parse::SourceCommandKind::Definition
                        && !fln_elab::source::scope::eliminators::registrations(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_empty();
                    if fln_elab::source::is_record(parsed.syntax())
                        || fln_elab::source::is_inductive(parsed.syntax())
                        || fln_elab::source::partial::is_partial(parsed.syntax())
                        || is_instance
                        || has_inline_simp
                        || has_inline_default
                        || has_inline_symm
                        || has_inline_ext
                        || has_inline_grind
                        || has_deriving
                        || has_macro_inline
                        || has_executable
                        || has_eliminator
                        || is_noncomputable
                        || (scope.noncomputable_section
                            && parsed.kind() == fln_parse::SourceCommandKind::Definition)
                    {
                        let (mut admission, traces) = match grammar
                            .enter(|| {
                                if fln_elab::source::trace::contains_trace(parsed.syntax())
                                    || (fln_elab::source::trace::may_emit_trace(
                                        parsed.syntax(),
                                        &scope.options,
                                    ) && !fln_elab::source::is_record(parsed.syntax())
                                        && !fln_elab::source::is_inductive(parsed.syntax())
                                        && !fln_elab::source::partial::is_partial(parsed.syntax()))
                                {
                                    engine
                                        .admit_observed_source_definition(
                                            &parsed,
                                            options,
                                            limits.admission(),
                                            &scope,
                                        )
                                        .map(|outcome| {
                                            outcome.map_complete(|observed| {
                                                (observed.admission, observed.traces)
                                            })
                                        })
                                } else if macros.is_some() {
                                    engine
                                        .admit_scoped_command_syntax_with_base(
                                            command_source,
                                            imported_macros::source::scoped_command(
                                                parsed.clone(),
                                            )?,
                                            options,
                                            limits.admission(),
                                            &scope,
                                            Some(&file_base),
                                        )
                                        .map(|outcome| {
                                            outcome
                                                .map_complete(|admission| (admission, Vec::new()))
                                        })
                                } else {
                                    engine
                                        .admit_source_command_in_scope(
                                            command_source,
                                            options,
                                            limits.admission(),
                                            &scope,
                                        )
                                        .map(|outcome| {
                                            outcome
                                                .map_complete(|admission| (admission, Vec::new()))
                                        })
                                }
                            })
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        source_records::traces::append(
                            &mut trace_messages,
                            &mut trace_bytes,
                            traces,
                            &parsed,
                            engine.environment(),
                            command_index,
                            original_offset,
                            Some(&grammar.notations()),
                        )?;
                        let (noncomputable, prelude_diagnostics) = check_compilation(
                            admission.engine.environment(),
                            &admission,
                            command_index,
                            original_offset,
                            &scope,
                        )?;
                        retain_noncomputable(
                            &mut admission,
                            &noncomputable,
                            command_index,
                            original_offset,
                            &scope,
                        )?;
                        scopes
                            .admitted_batch(&admission, admission.engine.environment(), None)
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        engine = admission.engine.clone();
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission,
                            },
                        );
                        let guarded = guards
                            .last()
                            .is_some_and(|guard| guard.command_index == command_index);
                        record_prelude_diagnostics(
                            &mut command_errors,
                            prelude_diagnostics,
                            source_files[source_file].0,
                            command_index,
                            original_offset,
                            guarded,
                        )?;
                        if let Some(message) = guarded_compile_error.take() {
                            guarded_errors.push(SourceWarning {
                                command_index,
                                at: original_offset,
                                message,
                                severity: SourceSeverity::Error,
                                follows_output: false,
                            });
                        }
                        return Ok(Outcome::Complete(()));
                    }

                    let is_evaluation = parsed.kind() == fln_parse::SourceCommandKind::Evaluation;
                    // `#guard` is syntax `Init/Guard.lean` declares (`Lean.Parser.Command.guardCmd`). A
                    // world built from `.olean`s that does not reach it reads the command as an unknown
                    // token, as the pin does ("expected token"); the seed stands for the implicit `Init`,
                    // which declares it. The same rule as `#guard_msgs`'s, above.
                    let guard_command =
                        Name::from_components(["Lean", "Parser", "Command", "guardCmd"]);
                    if is_evaluation
                        && parsed.syntax().kind() == Some(&guard_command)
                        && !engine.imported_modules.is_empty()
                        && !engine.environment().contains(&guard_command)
                    {
                        let keyword = command_source
                            .windows(b"#guard".len())
                            .position(|window| window == b"#guard")
                            .unwrap_or(0);
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::Frontend(
                                DefinitionFrontendError::Parse(
                                    fln_parse::NatDefinitionParseError::OutsideSeedGrammar {
                                        at: fln_parse::BytePos(original_offset.0 + keyword),
                                        expected:
                                            fln_parse::NatDefinitionExpectation::DefinitionKeyword,
                                    },
                                ),
                            )),
                            at: Some(original_offset),
                        });
                    }
                    let mut traces = Vec::new();
                    let mut native_capture = None;
                    let mut guarded_body_error = None;
                    let mut continuation_body_error = None;
                    let continuation_body_recovery = continue_on_command_error
                        && !guarded_error
                        && !scope.exports_declaration()
                        && engine
                            .environment()
                            .contains(&Name::from_components(["sorryAx"]))
                        && engine
                            .environment()
                            .contains(&Name::from_components(["Lean", "Name"]));
                    let is_async_theorem = fln_elab::source::is_theorem(parsed.syntax())
                        && scope.options.get_bool(
                            &Name::from_components(["Elab", "async"]),
                            options.get_bool(&Name::from_components(["Elab", "async"]), true),
                        );
                    let declaration = if is_evaluation {
                        let name =
                            fresh_generated_command_name(engine.environment(), command_index)
                                .map_err(|error| EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                })?;
                        source_evaluation::elaborate(
                            &engine,
                            parsed.syntax(),
                            name,
                            &scope,
                            options,
                            limits,
                            presentation,
                        )
                        .map(|outcome| {
                            outcome.map_complete(|evaluation| {
                                (
                                    fln_elab::source::ElaboratedDeclaration {
                                        declaration: evaluation.declaration,
                                        auxiliary_declarations: Vec::new(),
                                        auxiliary_visibility: Default::default(),
                                        equation_info: None,
                                        matchers: Vec::new(),
                                        compiled_value: None,
                                        compiled_sunfold: None,
                                        local_functions: Vec::new(),
                                        local_function_reducibilities: Vec::new(),
                                        irreducible: false,
                                        noncomputable: false,
                                    },
                                    evaluation.presentation,
                                    evaluation.deriving,
                                )
                            })
                        })
                    } else if fln_elab::source::trace::contains_trace(parsed.syntax())
                        || (fln_elab::source::trace::may_emit_trace(
                            parsed.syntax(),
                            &scope.options,
                        ) && !fln_elab::source::is_record(parsed.syntax())
                            && !fln_elab::source::is_inductive(parsed.syntax())
                            && !fln_elab::source::partial::is_partial(parsed.syntax()))
                    {
                        let capture = (presentation == EvaluationPresentation::Lean
                            && isolate_stderr)
                            .then(|| {
                                source_execution::NativeCaptureBuffer::new(
                                    evaluation_output_bytes,
                                    false,
                                )
                            });
                        native_capture = capture.clone();
                        let scope = native_scope(&scope, &engine, options, limits, capture);
                        source_records::elaboration_outcome(
                            fln_elab::source::trace::elaborate_definition(
                                parsed.syntax(),
                                engine.environment(),
                                limits.kernel,
                                &scope,
                            ),
                        )
                        .map(|outcome| {
                            outcome.map_complete(|observed| {
                                traces = observed.traces;
                                (observed.candidate, None, None)
                            })
                        })
                    } else {
                        source_records::elaboration_outcome(match parsed.kind() {
                        // This route admits the axioms `native_decide` adds before the declaration
                        // (below), so the command's engine is its evaluator.
                        fln_parse::SourceCommandKind::Definition => {
                            let capture = (presentation == EvaluationPresentation::Lean
                                && isolate_stderr)
                                .then(|| {
                                    source_execution::NativeCaptureBuffer::new(
                                        evaluation_output_bytes,
                                        false,
                                    )
                                });
                            native_capture = capture.clone();
                            let scope = native_scope(&scope, &engine, options, limits, capture);
                            if guarded_recovery_definition {
                                fln_elab::source::elaborate_guarded_recovery_definition(
                                    parsed.syntax(),
                                    engine.environment(),
                                    limits.kernel,
                                    &scope,
                                )
                                .map(|(declaration, error)| {
                                    guarded_body_error = error;
                                    declaration
                                })
                            } else if continuation_body_recovery {
                                fln_elab::source::elaborate_definition_with_body_recovery(
                                    parsed.syntax(),
                                    engine.environment(),
                                    limits.kernel,
                                    &scope,
                                    |error| {
                                        source_check::classify(&EngineExecutionError::Frontend(
                                            DefinitionFrontendError::Elaborate(error.clone()),
                                        ))
                                        .2 == 1
                                    },
                                )
                                .map(|(declaration, error)| {
                                    continuation_body_error = error;
                                    declaration
                                })
                            } else {
                                fln_elab::elaborate_definition_with_effects_in_scope_with_budget(
                                    parsed.syntax(),
                                    engine.environment(),
                                    limits.kernel,
                                    &scope,
                                )
                            }
                        }
                        fln_parse::SourceCommandKind::Check
                        | fln_parse::SourceCommandKind::Example
                        | fln_parse::SourceCommandKind::Evaluation => {
                            return Err(EngineExecutionError::UnexpectedPublication {
                                detail: "source check escaped its scratch-only command branch",
                            });
                        }
                    })
                    .map(|outcome| outcome.map_complete(|declaration| (declaration, None, None)))
                    }
                    .map_err(|error| {
                        let error = if guarded_recovery_definition
                            && source_check::classify(&error).2 == 1
                        {
                            // A different elaboration error cannot stand in for the
                            // diagnostic that the guarded body recovered.
                            EngineExecutionError::NotImplemented {
                                feature: "`#guard_msgs` expecting an error or warning message",
                            }
                        } else {
                            error
                        };
                        batch_command_error(
                            command_index,
                            original_offset,
                            error,
                            engine.environment(),
                            &scope,
                            Some(&grammar.notations()),
                        )
                    })?;
                    let (elaborated, evaluation_presentation, evaluation_deriving) =
                        match declaration {
                            Outcome::Complete(declaration) => declaration,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                    if let Some(error) = guarded_body_error {
                        if matches!(
                            &error,
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(
                                    _
                                )
                            )
                        ) {
                            recovered_instance_commands.insert(command_index);
                        }
                        let error = EngineExecutionError::Frontend(
                            DefinitionFrontendError::Elaborate(error),
                        );
                        let mut diagnostic_scope = scope.clone();
                        if let Some(name) = source_records::declared_name(&elaborated.declaration) {
                            // The body elaborates in the namespace of its qualified declaration.
                            diagnostic_scope.namespace =
                                scope.user_name(name).erase_macro_scopes().parent();
                        }
                        let message = guarded_elaboration_error(
                            guards.last(),
                            command_index,
                            &error,
                            engine.environment(),
                            &diagnostic_scope,
                            Some(&grammar.notations()),
                        )
                        .ok_or_else(|| {
                            EngineExecutionError::BatchCommand {
                                index: command_index,
                                at: Some(original_offset),
                                error: Box::new(EngineExecutionError::NotImplemented {
                                    feature: "rendering a guarded theorem's decision error",
                                }),
                            }
                        })?;
                        guarded_errors.push(SourceWarning {
                            command_index,
                            at: original_offset,
                            message,
                            severity: SourceSeverity::Error,
                            follows_output: false,
                        });
                        // The pin suppresses the synthetic sorry warning after logging the error.
                        if let Some((_, _, warn_sorry)) = warning_sites.get_mut(&command_index) {
                            *warn_sorry = false;
                        }
                    }
                    let mut pending_continuation_error = if let Some(error) =
                        continuation_body_error
                    {
                        let mut diagnostic_scope = scope.clone();
                        if let Some(name) = source_records::declared_name(&elaborated.declaration) {
                            diagnostic_scope.namespace =
                                scope.user_name(name).erase_macro_scopes().parent();
                        }
                        let wrapped = batch_command_error(
                            command_index,
                            original_offset,
                            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                error,
                            )),
                            engine.environment(),
                            &diagnostic_scope,
                            Some(&grammar.notations()),
                        );
                        let Some((at, tag, message)) = wrapped
                            .lean_command_diagnostic(source_files[source_file].0, original_offset)
                        else {
                            return Err(wrapped);
                        };
                        // Suppress the synthetic `declaration uses 'sorry'` warning after
                        // logging the real body diagnostic, matching pinned Lean v4.36.0.
                        if let Some((_, _, warn_sorry)) = warning_sites.get_mut(&command_index) {
                            *warn_sorry = false;
                        }
                        Some((
                            SourceWarning {
                                command_index,
                                at,
                                message,
                                severity: SourceSeverity::CommandError(tag),
                                follows_output: false,
                            },
                            wrapped,
                        ))
                    } else {
                        None
                    };
                    flush_native_capture(
                        native_capture.as_ref(),
                        &mut evaluation_output_bytes,
                        &mut trace_messages,
                        &mut trace_bytes,
                        command_index,
                        original_offset,
                        !is_async_theorem,
                    )?;
                    source_records::traces::append(
                        &mut trace_messages,
                        &mut trace_bytes,
                        traces,
                        &parsed,
                        engine.environment(),
                        command_index,
                        original_offset,
                        Some(&grammar.notations()),
                    )?;
                    let elaborated = if is_evaluation {
                        elaborated.without_matchers()
                    } else {
                        elaborated
                    };
                    let fln_elab::source::ElaboratedDeclaration {
                        declaration,
                        auxiliary_declarations,
                        auxiliary_visibility: _,
                        equation_info,
                        matchers,
                        compiled_value: _,
                        compiled_sunfold: _,
                        local_functions,
                        local_function_reducibilities,
                        irreducible,
                        noncomputable,
                    } = elaborated;
                    if noncomputable {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "a noncomputable section declaration escaped its admission-only route",
                        });
                    }
                    // Matchers and header auxiliaries are dual-admitted predecessors before
                    // classifying or compiling the owner; retain receipts only after success.
                    let recovery_fallback =
                        |pending: &mut Option<(SourceWarning, EngineExecutionError)>,
                         error: EngineExecutionError| {
                            if source_check::classify(&error).2 == 1
                                && let Some((_, original)) = pending.take()
                            {
                                original
                            } else {
                                error
                            }
                        };
                    let source_matchers = if !is_evaluation && !matchers.is_empty() {
                        match engine
                            .admit_matchers(&matchers, options, limits.admission())
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error),
                                        at: Some(original_offset),
                                    },
                                )
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    } else {
                        None
                    };
                    let after_matchers = source_matchers
                        .as_ref()
                        .map_or(&engine, |batch| &batch.engine);
                    let source_auxiliaries = if !is_evaluation && !auxiliary_declarations.is_empty()
                    {
                        match after_matchers
                            .admit_declarations(
                                &auxiliary_declarations,
                                options,
                                limits.admission(),
                            )
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error.into()),
                                        at: Some(original_offset),
                                    },
                                )
                            })? {
                            Outcome::Complete(admission) => Some(admission),
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    } else {
                        None
                    };
                    let source_predecessor = source_auxiliaries
                        .as_ref()
                        .map_or(after_matchers, |batch| &batch.engine);
                    let evaluation_base = evaluation_deriving
                        .as_ref()
                        .map_or(&engine, |deriving| &deriving.engine);
                    // `#eval` refuses an expression that depends on `sorry` before compiling or running it.
                    // `#eval!` explicitly opts out of that check, retaining the same execution pipeline.
                    // `#guard` evaluates through `evalExpr`, which has no such check
                    // (vendored `Lean/Meta/Eval.lean`).
                    if is_evaluation
                        && parsed.syntax().kind()
                            != Some(&Name::from_components([
                                "Lean", "Parser", "Command", "evalBang",
                            ]))
                        && !matches!(
                            evaluation_presentation,
                            Some(EvaluationResultPresentation::Guard)
                        )
                        && source_execution::evaluation_depends_on_sorry(
                            evaluation_base,
                            std::iter::once(&declaration).chain(&local_functions),
                        )?
                    {
                        // Under a `#guard_msgs` expecting an error, an `#eval` was refused before here.
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::EvaluationDependsOnSorry),
                            at: Some(original_offset),
                        });
                    }
                    // A `protected` declaration is tagged once admitted, as the admitted route tags it, so
                    // a later command's atomic name does not reach it through its namespace, an `open` or
                    // an `export` alias (the pin's `resolveQualifiedName` and `getAliases`).
                    let protected = if !is_evaluation
                        && fln_elab::source::protected_registration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?
                            .is_some()
                    {
                        match &declaration {
                            Declaration::Defn(value) => Some(value.base.name.clone()),
                            Declaration::Thm(value) => Some(value.base.name.clone()),
                            Declaration::Opaque(value) => Some(value.base.name.clone()),
                            Declaration::Axiom(value) => Some(value.base.name.clone()),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if presentation != EvaluationPresentation::Lean
                        && matches!(
                            evaluation_presentation,
                            Some(
                                EvaluationResultPresentation::IoFormat { .. }
                                    | EvaluationResultPresentation::IoUnit
                            )
                        )
                        && guards
                            .last()
                            .is_some_and(|guard| guard.command_index == command_index)
                    {
                        // Only the `lean` presentation isolates an action's stdout into its messages.
                        // Elsewhere refuse before executing the action, never after its stdout or
                        // filesystem effects have already escaped the guard.
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::NotImplemented {
                                feature: "`#guard_msgs` over an IO action",
                            }),
                            at: Some(original_offset),
                        });
                    }
                    // Parametric definitions are checked templates, not standalone VM
                    // entry points. Compile concrete uses on demand; never use a failed
                    // compilation as a reason to silently admit an executable command.
                    let is_template = match &declaration {
                        Declaration::Defn(definition) if !is_evaluation => {
                            runtime::is_template(definition)
                                || runtime::is_record_template(
                                    source_predecessor.environment(),
                                    definition,
                                    limits.ingress,
                                )
                                .map_err(|error| {
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(EngineExecutionError::Ingress(error)),
                                        at: Some(original_offset),
                                    }
                                })?
                        }
                        _ => false,
                    };
                    // A named proof definition has no runtime result. Classify its
                    // closed header before compilation, then retain its original
                    // definition and the ordinary dual-admission evidence below.
                    let is_proof_definition = match &declaration {
                        Declaration::Defn(definition) if !is_evaluation && !is_template => {
                            match source_records::declaration_is_proposition(
                                source_predecessor.environment(),
                                &definition.base,
                                definition.safety == DefinitionSafety::Unsafe,
                                limits.kernel,
                            )
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                                Outcome::Complete(proof) => proof,
                                Outcome::Inconclusive(reason) => {
                                    return Ok(Outcome::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Ok(Outcome::InternalFault(fault));
                                }
                            }
                        }
                        _ => false,
                    };
                    // A definition that uses `sorry` is admitted with its warning and never run: the pin
                    // compiles it and fails only when it is evaluated.
                    let uses_sorry = !is_evaluation
                        && source_execution::uses_sorry(&declaration).map_err(|error| {
                            EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            }
                        })?;
                    // A theorem, an opaque constant and an axiom have no body to execute here; they
                    // are admitted, as a template or a proof definition is. Under the `lean`
                    // presentation, ordinary `def` commands are also admitted without running them on
                    // the VM at declaration time (matching the pin's `addAndCompile`, so a 0-arity
                    // `def u : Nat := unreachable!` or `dbg_trace` fires only when `#eval` or `--run`
                    // evaluates it).
                    if matches!(
                        declaration,
                        Declaration::Thm(_) | Declaration::Opaque(_) | Declaration::Axiom(_)
                    ) || is_template
                        || is_proof_definition
                        || uses_sorry
                        || (!is_evaluation && presentation == EvaluationPresentation::Lean)
                    {
                        // Ordered auxiliary declarations cross both checkers before
                        // the owner that cites them; no receipt is inferred or merged.
                        let auxiliaries =
                            if source_auxiliaries.is_some() || auxiliary_declarations.is_empty() {
                                source_auxiliaries
                            } else {
                                match after_matchers
                                    .admit_declarations(
                                        &auxiliary_declarations,
                                        options,
                                        limits.admission(),
                                    )
                                    .map_err(|error| EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error.into()),
                                        at: Some(original_offset),
                                    })? {
                                    Outcome::Complete(admission) => Some(admission),
                                    Outcome::Inconclusive(reason) => {
                                        return Ok(Outcome::Inconclusive(reason));
                                    }
                                    Outcome::InternalFault(fault) => {
                                        return Ok(Outcome::InternalFault(fault));
                                    }
                                }
                            };
                        let base = auxiliaries
                            .as_ref()
                            .map_or(after_matchers, |batch| &batch.engine);
                        let mut admission = match base
                            .admit_declarations(&[declaration], options, limits.admission())
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error.into()),
                                        at: Some(original_offset),
                                    },
                                )
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        source_records::apply_batch_effects(
                            &mut admission,
                            is_instance,
                            irreducible,
                            equation_info.as_ref(),
                            options,
                        )
                        .map_err(|error| {
                            recovery_fallback(
                                &mut pending_continuation_error,
                                EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                },
                            )
                        })?;
                        if let Some(name) = &protected {
                            admission.engine.environment =
                                source_records::tag_protected(&admission.engine, name).map_err(
                                    |error| {
                                        recovery_fallback(
                                            &mut pending_continuation_error,
                                            EngineExecutionError::BatchCommand {
                                                index: command_index,
                                                error: Box::new(error),
                                                at: Some(original_offset),
                                            },
                                        )
                                    },
                                )?;
                            admission.result_logical_root = admission.engine.logical_root(options);
                        }
                        if let Some(declared) = admission
                            .admissions
                            .first()
                            .and_then(|admitted| {
                                source_records::declared_name(&admitted.declaration)
                            })
                            .cloned()
                            && let Some(environment) = source_records::tag_deprecated(
                                &admission.engine,
                                parsed.syntax(),
                                &declared,
                                &scope,
                                limits.kernel,
                            )
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error),
                                        at: Some(original_offset),
                                    },
                                )
                            })?
                        {
                            admission.engine.environment = environment;
                            admission.result_logical_root = admission.engine.logical_root(options);
                        }
                        let mut admission = match engine
                            .finish_local_function_batch(
                                admission,
                                &local_functions,
                                &local_function_reducibilities,
                                options,
                                limits.admission(),
                            )
                            .map_err(|error| {
                                recovery_fallback(&mut pending_continuation_error, error)
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        let equation_scope = scope
                            .for_declaration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    EngineExecutionError::BatchCommand {
                                        index: command_index,
                                        error: Box::new(error),
                                        at: Some(original_offset),
                                    },
                                )
                            })?;
                        admission = match engine
                            .finish_source_simp_batch(
                                admission,
                                None,
                                &[],
                                &equation_scope,
                                options,
                                limits.admission(),
                            )
                            .map_err(|error| {
                                recovery_fallback(&mut pending_continuation_error, error)
                            })? {
                            Outcome::Complete(admission) => admission,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        // One command, one transition, retaining every auxiliary receipt.
                        if let Some(auxiliaries) = auxiliaries {
                            admission.base_logical_root = auxiliaries.base_logical_root;
                            admission.admissions.splice(0..0, auxiliaries.admissions);
                        }
                        if let Some(matched) = source_matchers {
                            admission.base_logical_root = matched.base_logical_root;
                            admission.admissions.splice(0..0, matched.admissions);
                        }
                        let (noncomputable, prelude_diagnostics) = check_compilation(
                            admission.engine.environment(),
                            &admission,
                            command_index,
                            original_offset,
                            &scope,
                        )
                        .map_err(|error| {
                            recovery_fallback(&mut pending_continuation_error, error)
                        })?;
                        retain_noncomputable(
                            &mut admission,
                            &noncomputable,
                            command_index,
                            original_offset,
                            &scope,
                        )
                        .map_err(|error| {
                            recovery_fallback(&mut pending_continuation_error, error)
                        })?;
                        scopes
                            .admitted_batch(&admission, admission.engine.environment(), None)
                            .map_err(|error| {
                                recovery_fallback(
                                    &mut pending_continuation_error,
                                    error.into_command(command_index, original_offset),
                                )
                            })?;
                        engine = admission.engine.clone();
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission,
                            },
                        );
                        if let Some((warning, _)) = pending_continuation_error {
                            command_errors.push(warning);
                        }
                        let guarded = guards
                            .last()
                            .is_some_and(|guard| guard.command_index == command_index);
                        record_prelude_diagnostics(
                            &mut command_errors,
                            prelude_diagnostics,
                            source_files[source_file].0,
                            command_index,
                            original_offset,
                            guarded,
                        )?;
                        return Ok(Outcome::Complete(()));
                    }
                    if is_evaluation && !auxiliary_declarations.is_empty() {
                        // Scratch evaluations do not retain source-declaration
                        // predecessor receipts in the published command stream.
                        return Err(EngineExecutionError::BatchCommand {
                            index: command_index,
                            error: Box::new(EngineExecutionError::NotImplemented {
                                feature: if auxiliary_declarations
                                    .iter()
                                    .any(|declaration| matches!(declaration, Declaration::Axiom(_)))
                                {
                                    "`native_decide` in a definition this engine compiles"
                                } else {
                                    "auxiliary theorems in a definition this engine compiles"
                                },
                            }),
                            at: Some(original_offset),
                        });
                    }
                    let entry = if is_evaluation {
                        source_evaluation::Entry::Evaluation
                    } else {
                        source_evaluation::Entry::Value
                    };
                    // Golem reads its options at command entry (`maxHeartbeats`). An option `set_option`
                    // set and the table honored in this scope overrides the batch's value.
                    let scoped_options = (!scope.options.is_empty()).then(|| {
                        let mut merged = options.clone();
                        for (name, value) in scope.options.entries() {
                            merged.insert(name.clone(), value.clone());
                        }
                        merged
                    });
                    let remaining = limits
                        .max_evaluation_output_bytes
                        .saturating_sub(evaluation_output_bytes);
                    // The pin's `#eval` collects stdout and stderr, including native
                    // panic and trace diagnostics, and accounts escaped JSON bytes.
                    // Other non-raw evaluations isolate raw bytes and can leave stderr
                    // on the process stream when `stderrAsMessages` is false.
                    let lean_pin_capture = presentation == EvaluationPresentation::Lean
                        && matches!(
                            evaluation_presentation,
                            Some(
                                EvaluationResultPresentation::Format { .. }
                                    | EvaluationResultPresentation::IoFormat { .. }
                                    | EvaluationResultPresentation::IoUnit
                            )
                        );
                    let isolate_non_raw =
                        is_evaluation && presentation != EvaluationPresentation::Raw;
                    if isolate_non_raw {
                        let local_stderr_capture = scoped_options
                            .as_ref()
                            .unwrap_or(options)
                            .get_bool(&Name::from_components(["stderrAsMessages"]), true);
                        if isolate_stderr != local_stderr_capture
                            && guards
                                .iter()
                                .any(|guard| guard.command_index == command_index)
                        {
                            return Err(EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(EngineExecutionError::NotImplemented {
                                    feature: "nested scoped stderr capture outside a message guard",
                                }),
                                at: Some(original_offset),
                            });
                        }
                    }
                    let capture = if lean_pin_capture && isolate_stderr {
                        let allowance = remaining.min(LEAN_EVALUATION_STDOUT_LIMIT);
                        match StdoutCapture::begin_evaluation(allowance) {
                            Ok(capture) => Some(capture),
                            Err(error) => return Ok(source_evaluation::capture_failure(error)),
                        }
                    } else if lean_pin_capture || isolate_non_raw {
                        match StdoutCapture::begin_isolated(remaining, isolate_stderr) {
                            Ok(capture) => Some(capture),
                            Err(error) => return Ok(source_evaluation::capture_failure(error)),
                        }
                    } else {
                        None
                    };
                    let execution_base = if is_evaluation {
                        evaluation_base
                    } else {
                        source_predecessor
                    };
                    let invoked = execution_base.execute_definition_entry_with_helpers(
                        declaration,
                        &local_functions,
                        scoped_options.as_ref().unwrap_or(options),
                        limits,
                        entry,
                    );
                    let captured = capture.map(StdoutCapture::finish);
                    if let Some(error) = captured.as_ref().and_then(|captured| captured.error) {
                        return Ok(source_evaluation::capture_failure(error));
                    }
                    let mut execution = match invoked {
                        Ok(Outcome::Complete(execution)) => execution,
                        Ok(Outcome::Inconclusive(reason)) => {
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        Ok(Outcome::InternalFault(fault)) => {
                            return Ok(Outcome::InternalFault(fault));
                        }
                        Err(error) => {
                            return Err(EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            });
                        }
                    };
                    if let Some(deriving) = evaluation_deriving {
                        execution.evaluation_auxiliaries = deriving.admissions;
                    }
                    if let Some(finished) = captured {
                        evaluation_output_bytes = evaluation_output_bytes
                            .checked_add(finished.bytes.len())
                            .ok_or(EngineExecutionError::UnexpectedPublication {
                                detail: "evaluation output accounting overflow",
                            })?;
                        let bytes = finished.bytes;
                        let text = String::from_utf8(bytes.clone()).map_err(|_| {
                            EngineExecutionError::UnexpectedPublication {
                                detail: "evaluation capture violated its UTF-8 contract",
                            }
                        })?;
                        execution.evaluation_output = Some(text);
                        execution.io_stdout = Some(bytes);
                    }
                    source_records::apply_execution_effects(
                        &mut execution,
                        is_instance,
                        irreducible,
                        equation_info.as_ref(),
                        scoped_options.as_ref().unwrap_or(options),
                    )
                    .map_err(|error| {
                        batch_command_error(
                            command_index,
                            original_offset,
                            error,
                            engine.environment(),
                            &scope,
                            Some(&grammar.notations()),
                        )
                    })?;
                    if !is_evaluation {
                        let equation_scope = scope
                            .for_declaration(parsed.syntax())
                            .map_err(DefinitionFrontendError::Elaborate)
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            })?;
                        execution.engine = match execution
                            .engine
                            .freeze_source_equation_policy(
                                &execution.declaration,
                                &equation_scope,
                                options,
                                limits.kernel,
                            )
                            .map_err(|error| {
                                batch_command_error(
                                    command_index,
                                    original_offset,
                                    error,
                                    engine.environment(),
                                    &scope,
                                    Some(&grammar.notations()),
                                )
                            })? {
                            Outcome::Complete(engine) => engine,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                        execution.result_logical_root = execution
                            .engine
                            .logical_root(scoped_options.as_ref().unwrap_or(options));
                    }
                    if let Some(name) = &protected {
                        execution.engine.environment =
                            source_records::tag_protected(&execution.engine, name).map_err(
                                |error| EngineExecutionError::BatchCommand {
                                    index: command_index,
                                    error: Box::new(error),
                                    at: Some(original_offset),
                                },
                            )?;
                        execution.result_logical_root = execution
                            .engine
                            .logical_root(scoped_options.as_ref().unwrap_or(options));
                    }
                    if !is_evaluation
                        && let Some(declared) =
                            source_records::declared_name(&execution.declaration).cloned()
                        && let Some(environment) = source_records::tag_deprecated(
                            &execution.engine,
                            parsed.syntax(),
                            &declared,
                            &scope,
                            limits.kernel,
                        )
                        .map_err(|error| {
                            EngineExecutionError::BatchCommand {
                                index: command_index,
                                error: Box::new(error),
                                at: Some(original_offset),
                            }
                        })?
                    {
                        execution.engine.environment = environment;
                        execution.result_logical_root = execution
                            .engine
                            .logical_root(scoped_options.as_ref().unwrap_or(options));
                    }
                    if let Some(matched) = source_matchers {
                        scopes
                            .admitted_batch(&matched, matched.engine.environment(), None)
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission: matched,
                            },
                        );
                    }
                    if let Some(auxiliaries) = source_auxiliaries {
                        scopes
                            .admitted_batch(&auxiliaries, auxiliaries.engine.environment(), None)
                            .map_err(|error| error.into_command(command_index, original_offset))?;
                        source_records::push_command_admission(
                            &mut source_admissions,
                            SourceCommandAdmission {
                                command_index,
                                admission: auxiliaries,
                            },
                        );
                    }
                    if !is_evaluation {
                        scopes.admitted(&execution.declaration);
                    }
                    execution.evaluation_presentation = evaluation_presentation;
                    if !is_evaluation {
                        for helper in &execution.local_functions {
                            scopes.admitted(&helper.declaration);
                        }
                    }
                    let execution_index = executions.len();
                    // Printer candidates retain their checked successor in the
                    // execution evidence, but never become source declarations.
                    // Raw evaluation and silent Unit actions keep their established
                    // transitions unless a module artifact is being captured.
                    // That path keeps every query candidate and its metadata only
                    // in execution evidence, preserving the source environment.
                    if (!is_evaluation || retain_evaluation_candidates)
                        && !matches!(
                            evaluation_presentation,
                            Some(
                                EvaluationResultPresentation::Format { .. }
                                    | EvaluationResultPresentation::IoFormat { .. }
                                    | EvaluationResultPresentation::IoUnit
                                    | EvaluationResultPresentation::Guard
                            )
                        )
                    {
                        engine = execution.engine.clone();
                    }
                    executions.push(execution);
                    execution_command_indices.push(command_index);
                    if is_evaluation {
                        evaluation_indices.push(execution_index);
                        outputs.push(SourceCommandOutput::Evaluation {
                            command_index,
                            execution_index,
                        });
                    }
                    Ok(Outcome::Complete(()))
                })();
                match step_result {
                    Ok(Outcome::Complete(())) => {
                        if step_allocates_index {
                            next_command_index += 1;
                        }
                    }
                    Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                    Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                    Err(mut error) => {
                        let guarded_command = guards
                            .last()
                            .is_some_and(|guard| guard.command_index == step_command_index);
                        if continue_on_command_error && !guarded_command {
                            enum ContinuationAction<'s> {
                                Split {
                                    split_at: fln_parse::BytePos,
                                    assigned_index: Option<usize>,
                                    source: &'s [u8],
                                    top_level: bool,
                                },
                                RecordError {
                                    at: fln_parse::BytePos,
                                    tag: &'static str,
                                    message: String,
                                },
                            }
                            // If a partitioned slice holds a complete leading command followed
                            // by trailing lexable tokens (e.g. column-0 `2` or `)`), split it
                            // at the leading command's exact boundary so the leading command
                            // elaborates and the trailing input parses as the next command.
                            let action = if is_unexpected_trailing_input_error(&error)
                                && let Some((assigned_index, source, top_level)) = step_command_meta
                                && let Ok(Some(split_at)) = grammar
                                    .enter(|| fln_parse::split_leading_source_command(source))
                                && split_at.0 > 0
                                && split_at.0 < source.len()
                            {
                                Some(ContinuationAction::Split {
                                    split_at,
                                    assigned_index,
                                    source,
                                    top_level,
                                })
                            } else {
                                attach_lean_elaboration_diagnostics_with_notations(
                                    &mut error,
                                    engine.environment(),
                                    &scopes.current,
                                    Some(&grammar.notations()),
                                );
                                error
                                    .lean_command_diagnostic(
                                        source_files[source_file].0,
                                        step_offset,
                                    )
                                    .map(|(at, tag, message)| ContinuationAction::RecordError {
                                        at,
                                        tag,
                                        message,
                                    })
                            };
                            if let Some(action) = action {
                                if let Some(saved) = step_snapshot {
                                    engine = saved.engine;
                                    scopes = saved.scopes;
                                    file_base = saved.file_base;
                                    if let (Some(world), Some(public_saved)) =
                                        (public.as_deref_mut(), saved.public)
                                    {
                                        world.restore(public_saved);
                                    }
                                    if let Some(grammar_saved) = saved.grammar {
                                        grammar.restore(grammar_saved);
                                    }
                                    executions.truncate(saved.executions_len);
                                    execution_command_indices.truncate(saved.executions_len);
                                    evaluation_indices.truncate(saved.evaluation_indices_len);
                                    outputs.truncate(saved.outputs_len);
                                    checks.truncate(saved.checks_len);
                                    source_admissions.truncate(saved.source_admissions_len);
                                    trace_messages.truncate(saved.trace_messages_len);
                                    deprecations.truncate(saved.deprecations_len);
                                    instance_attribute_warnings
                                        .truncate(saved.instance_attribute_warnings_len);
                                    macro_pattern_warnings
                                        .truncate(saved.macro_pattern_warnings_len);
                                    syntax_documentation_warnings
                                        .truncate(saved.syntax_documentation_warnings_len);
                                    match saved.warning_site {
                                        Some(previous) => {
                                            warning_sites.insert(step_command_index, previous);
                                        }
                                        None => {
                                            warning_sites.remove(&step_command_index);
                                        }
                                    }
                                    if !saved.had_simp_arg_lint_sink {
                                        simp_arg_lint_sinks.remove(&step_command_index);
                                    }
                                    lint_sites.retain(|(command, member), _| {
                                        *command != step_command_index
                                            || *member < saved.lint_site_members
                                    });
                                    command_stderr_capture = saved.command_stderr_capture;
                                }
                                let _ = deprecation_sink.take();
                                elaborated_command = None;
                                match action {
                                    ContinuationAction::Split {
                                        split_at,
                                        assigned_index,
                                        source,
                                        top_level,
                                    } => {
                                        let mut insert_at = 0usize;
                                        if !top_level {
                                            while queue.get(insert_at).is_some_and(|next| {
                                                matches!(
                                                    next,
                                                    Step::Scope(
                                                        idx,
                                                        _,
                                                        fln_parse::command_scope::ScopeCommand::End(
                                                            None,
                                                        ),
                                                    ) if *idx == step_command_index
                                                )
                                            }) {
                                                insert_at += 1;
                                            }
                                        }
                                        queue.insert(
                                            insert_at,
                                            Step::Command {
                                                assigned_index: None,
                                                raw_file_index: None,
                                                offset: fln_parse::BytePos(
                                                    step_offset.0 + split_at.0,
                                                ),
                                                source: &source[split_at.0..],
                                                top_level: true,
                                            },
                                        );
                                        queue.push_front(Step::Command {
                                            assigned_index,
                                            raw_file_index: None,
                                            offset: step_offset,
                                            source: &source[..split_at.0],
                                            top_level,
                                        });
                                        continue;
                                    }
                                    ContinuationAction::RecordError { at, tag, message } => {
                                        // If an `... in` temporary `Section(None)` itself failed to open,
                                        // skip through its matching `End(None)` so the unbalanced closer
                                        // cannot pop an enclosing user section. Other failed `... in`
                                        // steps (e.g., `open NoSuchNs in <body>`) leave the temporary
                                        // section open so the body and its `End(None)` still run, matching
                                        // pinned Lean v4.36.0.
                                        if step_opens_temp_section {
                                            let mut depth = 1usize;
                                            while depth > 0
                                                && queue.front().is_some_and(|next| {
                                                    next.command_index(next_command_index)
                                                        == step_command_index
                                                })
                                            {
                                                match queue.pop_front() {
                                                    Some(Step::Scope(
                                                        _,
                                                        _,
                                                        fln_parse::command_scope::ScopeCommand::Section(
                                                            None,
                                                        ),
                                                    )) => depth += 1,
                                                    Some(Step::Scope(
                                                        _,
                                                        _,
                                                        fln_parse::command_scope::ScopeCommand::End(
                                                            None,
                                                        ),
                                                    )) => depth -= 1,
                                                    _ => {}
                                                }
                                            }
                                        }
                                        command_errors.push(SourceWarning {
                                            command_index: step_command_index,
                                            at,
                                            message,
                                            severity: SourceSeverity::CommandError(tag),
                                            follows_output: false,
                                        });
                                        if step_allocates_index {
                                            next_command_index += 1;
                                        }
                                        continue;
                                    }
                                }
                            }
                        }
                        return Err(error);
                    }
                }
            }
            command_count = next_command_index;

            if let Some((index, offset)) = elaborated_command.take() {
                deprecations.extend(deprecation_warnings(
                    deprecation_sink.take(),
                    index,
                    offset,
                    engine.environment(),
                    &scopes.current,
                    limits.kernel,
                )?);
            }
            Ok(Outcome::Complete(()))
        })();
        let mut prefix_warning_error = None;
        let mut terminal = match stream_result {
            Ok(Outcome::Complete(())) => None,
            stopped if observe.is_none() => {
                return match stopped {
                    Err(error) => Err(error),
                    Ok(Outcome::Inconclusive(reason)) => Ok(Outcome::Inconclusive(reason)),
                    Ok(Outcome::InternalFault(fault)) => Ok(Outcome::InternalFault(fault)),
                    Ok(Outcome::Complete(())) => unreachable!(),
                };
            }
            stopped => {
                let (end, saved_engine, saved_scope, saved_base) =
                    prefix.expect("an observed stream retains its initial boundary");
                command_count = end;
                engine = saved_engine;
                scopes.current = saved_scope;
                file_base = saved_base;
                // A boundary cancellation precedes the ordinary next-step
                // drain. Preserve that completed command's deprecation uses
                // without changing the original cancellation disposition.
                if let Some((index, offset)) = elaborated_command.take()
                    && index < end
                {
                    match deprecation_warnings(
                        deprecation_sink.take(),
                        index,
                        offset,
                        engine.environment(),
                        &scopes.current,
                        limits.kernel,
                    ) {
                        Ok(warnings) => deprecations.extend(warnings),
                        Err(error) => prefix_warning_error = Some(error),
                    }
                }
                let retained_executions =
                    execution_command_indices.partition_point(|index| *index < end);
                executions.truncate(retained_executions);
                execution_command_indices.truncate(retained_executions);
                evaluation_indices.retain(|index| *index < retained_executions);
                outputs.retain(|output| output.command_index() < end);
                let retained_checks = outputs
                    .iter()
                    .filter(|output| {
                        matches!(
                            output,
                            SourceCommandOutput::Check { .. } | SourceCommandOutput::Example { .. }
                        )
                    })
                    .count();
                checks.truncate(retained_checks);
                source_admissions.retain(|row| row.command_index < end);
                guards.retain(|guard| guard.command_index < end);
                guarded_errors.retain(|warning| warning.command_index < end);
                command_errors.retain(|warning| warning.command_index < end);
                trace_messages.retain(|trace| trace.command_index < end);
                deprecations.retain(|warning| warning.command_index < end);
                instance_attribute_warnings.retain(|warning| warning.command_index < end);
                macro_pattern_warnings.retain(|warning| warning.command_index < end);
                syntax_documentation_warnings.retain(|warning| warning.command_index < end);
                warning_sites.retain(|command, _| *command < end);
                lint_sites.retain(|(command, _), _| *command < end);
                simp_arg_lint_sinks.retain(|command, _| *command < end);
                exit_warning = exit_warning.filter(|warning| warning.command_index < end);
                Some(stopped)
            }
        };
        drop(deprecation_sink);
        if terminal.is_none() && command_errors.is_empty() && source_module.is_some() {
            if let Some(public) = public.as_deref_mut() {
                match public.publish_grammar(&engine, &grammar)? {
                    Outcome::Complete(next) => engine = next,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
            } else {
                engine.environment = grammar.record(engine.environment())?;
            }
        }
        // Finalize the same warning/linter evidence for the retained prefix.
        // A presentation-only failure here cannot replace the original typed
        // source failure. The ordinary path still reports its exact error.
        let finalized: Result<SourceCommandBatchExecution, EngineExecutionError> = (|| {
            if let Some(error) = prefix_warning_error {
                return Err(error);
            }
            let mut execution_indices = Vec::new();
            execution_indices
                .try_reserve_exact(execution_command_indices.len())
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "retained source execution index table",
                    requested: execution_command_indices.len(),
                })?;
            execution_indices.extend_from_slice(&execution_command_indices);
            let result_logical_root = engine.logical_root(options);
            if terminal.is_none()
                && let Some(public) = public
            {
                public.retain_scope(scopes.public_scope());
            }
            // The pin's `warnIfUsesSorry` runs on every declaration a command adds, an `example`'s
            // included; a definition with `sorry` is admitted above, never executed.
            let declarations: Vec<(usize, &Declaration)> = source_admissions
                .iter()
                .flat_map(|row| {
                    row.admission
                        .admissions
                        .iter()
                        .map(move |admitted| (row.command_index, &admitted.declaration))
                })
                .chain(outputs.iter().filter_map(|output| {
                    match output {
                        SourceCommandOutput::Example {
                            command_index,
                            check_index,
                        } => checks
                            .get(*check_index)
                            .map(|check| (*command_index, &check.declaration)),
                        _ => None,
                    }
                }))
                .collect();
            // A seed world (no `sorryAx`) is this engine's own, not the pin's, and its renderings
            // admit no warning but `sorry`'s.
            let pin_world = engine
                .environment()
                .find(&Name::from_components(["sorryAx"]))
                .is_some();
            let (sorry_commands, sorry_warnings) = sorry_warnings_for_declarations(
                &declarations,
                &warning_sites,
                &lint_sites,
                engine.environment(),
                pin_world,
            )?;
            // A definition the stream compiled and published is an execution, not an admission
            // row; an evaluation's execution declares nothing the user wrote.
            let evaluated: BTreeSet<usize> = evaluation_indices.iter().copied().collect();
            let linted: Vec<(usize, &Declaration)> = declarations
                .iter()
                .copied()
                .chain(
                    executions
                        .iter()
                        .zip(&execution_command_indices)
                        .enumerate()
                        .filter(|(index, _)| !evaluated.contains(index))
                        .map(|(_, (execution, &command))| (command, &execution.declaration)),
                )
                .collect();
            // The pin's reducibility warnings are logged while a command elaborates, ahead of its
            // `sorry` warning (reported with the kernel's check) and its linters.
            // Deprecation warnings are logged while a command elaborates, ahead of its attributes'.
            let mut warnings: Vec<SourceWarning> = deprecations;
            // A recovered dictionary diagnostic is logged by term elaboration,
            // before the enclosing class declaration's reducibility warning.
            warnings.extend(
                guarded_errors
                    .iter()
                    .filter(|warning| recovered_instance_commands.contains(&warning.command_index))
                    .cloned(),
            );
            if pin_world {
                warnings.extend(instance_attribute_warnings);
                warnings.extend(declaration_reducibility_warnings(
                    &lint_sites,
                    &linted,
                    engine.environment(),
                ));
                // The deprecated assignment note is an elaboration warning, before both
                // `sorry` and the command's documentation/unused-variable linters.
                for (&(command, _), (offset, syntax, options, _, _)) in &lint_sites {
                    warnings.extend(
                        linters::deprecated_assignment_syntax(syntax, options)
                            .into_iter()
                            .map(|lint| SourceWarning {
                                command_index: command,
                                at: fln_parse::BytePos(offset.0 + lint.at),
                                message: lint.message,
                                severity: SourceSeverity::Warning,
                                follows_output: false,
                            }),
                    );
                }
            }
            warnings.extend(sorry_warnings);
            // MissingDocs precedes the default-on linters, including across every member of
            // a mutual block. It also runs in the source seed and on declarations using sorry.
            warnings.extend(syntax_documentation_warnings);
            let mut documentation = linters::MissingDocs::new(engine.environment());
            for (&(command, _), (offset, syntax, options, _, scope)) in &lint_sites {
                if guarded_errors
                    .iter()
                    .any(|error| error.command_index == command)
                {
                    continue;
                }
                let lints = documentation
                    .lint(syntax, options, scope)
                    .map_err(|feature| EngineExecutionError::BatchCommand {
                        index: command,
                        error: Box::new(EngineExecutionError::NotImplemented { feature }),
                        at: Some(*offset),
                    })?;
                for lint in lints {
                    let at = scope
                        .source_site
                        .as_ref()
                        .and_then(|site| {
                            site.view
                                .from_original(*offset)
                                .or_else(|| {
                                    site.view.from_original(fln_parse::BytePos(offset.0 + 1))
                                })
                                .map(|start| {
                                    site.view.to_original(fln_parse::BytePos(start.0 + lint.at))
                                })
                        })
                        .unwrap_or(fln_parse::BytePos(offset.0 + lint.at));
                    warnings.push(SourceWarning {
                        command_index: command,
                        at,
                        message: lint.message,
                        severity: SourceSeverity::Warning,
                        follows_output: true,
                    });
                }
            }
            // The pin's `linter.unusedVariables` runs after each command that logged no error and
            // contains no `sorry`.
            if pin_world {
                warnings.extend(macro_pattern_warnings);
                // Every constructor spelling, for telling a pattern variable from a constructor, and
                // the indexed families' constructors with the fields a pattern leaves unread.
                let spelling = |name: &Name| match name.leaf_view() {
                    fln_core::name::LeafView::Str(text) => Some(text.to_owned()),
                    _ => None,
                };
                let environment = engine.environment();
                // A constant this source declared is absent from the imported environment.
                let local = |name: &Name| {
                    engine
                        .imported_environment()
                        .is_none_or(|imported| !imported.contains(name))
                };
                let spellings: std::collections::HashSet<String> = environment
                    .constants()
                    .filter(|(_, info)| matches!(info, ConstantInfo::Ctor(_)))
                    .filter_map(|(name, _)| spelling(name))
                    .collect();
                let mut constructors = unused_variables::Constructors {
                    names: std::collections::HashSet::new(),
                    local: environment
                        .constants()
                        .filter(|(name, info)| matches!(info, ConstantInfo::Ctor(_)) && local(name))
                        .filter_map(|(name, _)| spelling(name))
                        .collect(),
                    indexed: environment
                        .constants()
                        .filter_map(|(name, info)| match info {
                            ConstantInfo::Ctor(ctor) => match environment.find(&ctor.induct) {
                                Some(ConstantInfo::Induct(family)) if family.num_indices > 0 => {
                                    Some(unused_variables::IndexedConstructor::new(
                                        name.clone(),
                                        local(name),
                                        ctor.induct.clone(),
                                        &ctor.base.type_,
                                        ctor.num_params,
                                        family.num_indices,
                                    ))
                                }
                                _ => None,
                            },
                            _ => None,
                        })
                        .collect(),
                    families: environment
                        .constants()
                        .filter_map(|(name, info)| match info {
                            ConstantInfo::Induct(family) if family.num_indices > 0 => Some((
                                name.clone(),
                                (family.num_params as usize, family.num_indices as usize),
                            )),
                            _ => None,
                        })
                        .collect(),
                };
                // Which of a command's atomic identifiers name a constructor where it is, by the pin's
                // `resolveGlobalName`. Without the alias or protected tables every constructor
                // spelling is kept, which only withholds warnings.
                let resolution = fln_elab::aliases::AliasTable::read(environment)
                    .ok()
                    .zip(fln_elab::protected_names::ProtectedNames::read(environment).ok());
                let is_constructor =
                    |name: &Name| matches!(environment.find(name), Some(ConstantInfo::Ctor(_)));
                for (&(command, _), (offset, syntax, options, _, scope)) in &lint_sites {
                    constructors.names = match &resolution {
                        Some((aliases, protected)) => unused_variables::atomic_spellings(syntax)
                            .into_iter()
                            .filter(|text| {
                                constructors.local.contains(text)
                                    || spellings.contains(text)
                                        && match scope.resolve_with_aliases(
                                            &Name::from_components([text.as_str()]),
                                            |declaration| environment.contains(declaration),
                                            aliases,
                                            protected,
                                        ) {
                                            Ok(found) => {
                                                found.is_some_and(|name| is_constructor(&name))
                                            }
                                            Err(
                                                fln_elab::source::scope::ScopeError::Ambiguous(
                                                    _,
                                                    candidates,
                                                ),
                                            ) => candidates.iter().any(is_constructor),
                                            Err(_) => true,
                                        }
                            })
                            .collect(),
                        None => spellings.clone(),
                    };
                    // The documentation linter ran above, before these default-on linters.
                    let declared = linted_declaration(syntax, &linted, command);
                    let mut lints: Vec<linters::Lint> = Vec::new();
                    // The pin runs no linter after a command that logged an error.
                    let errored = guarded_errors
                        .iter()
                        .chain(&command_errors)
                        .any(|error| error.command_index == command);
                    if !errored
                        && !sorry_commands.contains(&command)
                        && !unused_variables::has_sorry(syntax)
                    {
                        // A field filled by its tactic ran one inside the body, so the pin reads
                        // the body's binders only through its elaborated term.
                        let body_ran_tactics = declared.is_some_and(|(_, _, value, _)| {
                            unused_variables::omits_tactic_field(
                                syntax,
                                value,
                                engine.environment(),
                            )
                        });
                        // A command compiled by well-founded recursion proves its decreasing goals
                        // with tactics after its body, whose metavariable assignments the pin reads
                        // for the body's binders' uses.
                        let well_founded = linted
                            .iter()
                            .filter(|(index, _)| *index == command)
                            .any(|(_, declaration)| match declaration {
                                Declaration::Defn(value) => {
                                    unused_variables::applies_well_founded_fixpoint(&value.value)
                                }
                                Declaration::Thm(value) => {
                                    unused_variables::applies_well_founded_fixpoint(&value.value)
                                }
                                Declaration::Opaque(value) => {
                                    unused_variables::applies_well_founded_fixpoint(&value.value)
                                }
                                Declaration::Mutual(values) => values.iter().any(|value| {
                                    unused_variables::applies_well_founded_fixpoint(&value.value)
                                }),
                                _ => false,
                            });
                        let mut unused = Vec::new();
                        if !body_ran_tactics {
                            // An equation's or alternative's pattern variables are bound once the
                            // body is elaborated, over no pending metavariable, so the pin still
                            // warns about them in a well-founded command (upstream
                            // `elab/issue2925`, a mutual block, warns about its unused `m`).
                            unused.extend(unused_variables::unused_pattern_variables(
                                syntax,
                                options,
                                &constructors,
                                declared.map(|(_, type_, _, _)| type_),
                            ));
                        }
                        if !body_ran_tactics && !well_founded {
                            unused.extend(unused_variables::unused_fun_binders(
                                syntax,
                                options,
                                &constructors,
                            ));
                            unused.extend(unused_variables::unused_type_binders(syntax, options));
                        }
                        if let Some((_, type_, value, _)) = declared {
                            unused.extend(unused_variables::unused_signature_binders(
                                syntax, type_, value, options,
                            ));
                        }
                        unused.sort_by_key(|unused| unused.at);
                        lints.extend(unused.into_iter().map(|unused| linters::Lint {
                            at: unused.at,
                            message: unused_variables::message(&unused.name),
                        }));
                    }
                    // `linter.checkUnivs`, after the unused-variables warnings and before
                    // `linter.defProp`, as the pin runs them; like every linter, not after an error.
                    if !errored {
                        for (_, declaration) in linted.iter().filter(|(index, _)| *index == command)
                        {
                            for (name, type_) in universe_linted(declaration) {
                                match linters::universes_only_together(syntax, name, type_, options)
                                {
                                    Ok(lint) => lints.extend(lint),
                                    Err(feature) => {
                                        return Err(EngineExecutionError::BatchCommand {
                                            index: command,
                                            error: Box::new(EngineExecutionError::NotImplemented {
                                                feature,
                                            }),
                                            at: Some(fln_parse::BytePos(offset.0)),
                                        });
                                    }
                                }
                            }
                        }
                    }
                    if let Some((name, type_, _, abbreviation)) = declared {
                        lints.extend(linters::definition_is_proposition(
                            syntax,
                            name,
                            type_,
                            abbreviation,
                            engine.environment(),
                            options,
                        ));
                    }
                    for lint in lints {
                        warnings.push(SourceWarning {
                            command_index: command,
                            at: fln_parse::BytePos(offset.0 + lint.at),
                            message: lint.message,
                            severity: SourceSeverity::Warning,
                            follows_output: true,
                        });
                    }
                }
                // `linter.unusedSimpArgs` runs after `unusedVariables`, `checkUnivs`, and
                // `defProp` (vendored `Lean/Linter.lean`), on every command that logged no error.
                for (
                    command,
                    SimpArgLintSite {
                        offset,
                        command_source,
                        options,
                        source_site,
                        sink,
                    },
                ) in simp_arg_lint_sinks
                {
                    if guarded_errors
                        .iter()
                        .chain(&command_errors)
                        .any(|error| error.command_index == command)
                    {
                        continue;
                    }
                    let calls = sink.take();
                    if calls.is_empty() {
                        continue;
                    }
                    let normalized_storage;
                    let normalized_command = if let Some(site) = source_site.as_ref()
                        && let Some(norm_start) = site
                            .view
                            .from_original(offset)
                            .or_else(|| site.view.from_original(fln_parse::BytePos(offset.0 + 1)))
                        && let Some(slice) = site.view.normalized().as_str().get(norm_start.0..)
                    {
                        slice
                    } else if let Ok(text) = std::str::from_utf8(command_source) {
                        normalized_storage = text.replace("\r\n", "\n");
                        normalized_storage.as_str()
                    } else {
                        continue;
                    };
                    for lint in linters::unused_simp_args::unused_simp_args(
                        normalized_command,
                        &calls,
                        &options,
                    ) {
                        let at = source_site
                            .as_ref()
                            .and_then(|site| {
                                site.view
                                    .from_original(offset)
                                    .or_else(|| {
                                        site.view.from_original(fln_parse::BytePos(offset.0 + 1))
                                    })
                                    .map(|start| {
                                        site.view.to_original(fln_parse::BytePos(start.0 + lint.at))
                                    })
                            })
                            .unwrap_or(fln_parse::BytePos(offset.0 + lint.at));
                        warnings.push(SourceWarning {
                            command_index: command,
                            at,
                            message: lint.message,
                            severity: SourceSeverity::Warning,
                            follows_output: true,
                        });
                    }
                }
                // A command's lint warnings follow its other warnings, in source order.
                warnings.sort_by_key(|warning| warning.command_index);
            }
            // A guarded command's error follows its traces and precedes later commands' warnings.
            warnings.extend(
                guarded_errors.into_iter().filter(|warning| {
                    !recovered_instance_commands.contains(&warning.command_index)
                }),
            );
            warnings.extend(command_errors);
            warnings.sort_by_key(|warning| warning.command_index);
            // The last command, so the order by command stays.
            warnings.extend(exit_warning);
            Ok(SourceCommandBatchExecution {
                scope: scopes.current,
                batch: DefinitionBatchExecution {
                    engine,
                    base_logical_root,
                    result_logical_root,
                    executions,
                    source_module_order: Vec::new(),
                    source_evaluation_indices: evaluation_indices,
                    source_admissions,
                    source_execution_command_indices: execution_indices,
                },
                command_count,
                execution_command_indices,
                outputs,
                checks,
                guards,
                warnings,
                traces: trace_messages,
                final_file_base: file_base,
            })
        })();
        if terminal.is_none()
            && finalized.is_ok()
            && let Some(reason) = macros.as_deref().and_then(|session| session.cancelled())
        {
            terminal = Some(Ok(Outcome::Inconclusive(reason)));
        }
        if let (Some(observe), Ok(completed)) = (observe.as_mut(), finalized.as_ref()) {
            let mut observations = completed.observation();
            observations.complete = terminal.is_none();
            observe(observations);
        }
        match terminal {
            None => finalized.map(Outcome::Complete),
            Some(Err(error)) => Err(error),
            Some(Ok(Outcome::Inconclusive(reason))) => Ok(Outcome::Inconclusive(reason)),
            Some(Ok(Outcome::InternalFault(fault))) => Ok(Outcome::InternalFault(fault)),
            Some(Ok(Outcome::Complete(()))) => unreachable!(),
        }
    }

    /// Execute a definition-only prefix, then dual-check one terminal `#check`.
    ///
    /// The prefix uses the ordinary checked definition pipeline and is retained
    /// only when the terminal query also completes. The query observes that
    /// successor but its generated declaration is admitted only in a discarded
    /// scratch successor. Imports, evaluations, and earlier checks remain
    /// outside this bounded command shape.
    pub fn check_terminal_source_command(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<TerminalSourceCheck>, EngineExecutionError> {
        let grammar = source_check::grammar::SourceGrammar::for_engine(self, None, false)?;
        let mut commands = grammar
            .enter(|| fln_parse::partition_definition_commands(source))
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        let terminal_index =
            commands
                .len()
                .checked_sub(1)
                .ok_or(EngineExecutionError::UnexpectedPublication {
                    detail: "source command partition returned an empty command table",
                })?;
        let (terminal_offset, terminal_source) =
            commands
                .pop()
                .ok_or(EngineExecutionError::UnexpectedPublication {
                    detail: "source command partition lost its terminal command",
                })?;
        let terminal = grammar
            .enter(|| fln_parse::parse_source_command(terminal_source))
            .map_err(|error| error.with_original_offset(terminal_offset))
            .map_err(DefinitionFrontendError::Parse)
            .map_err(|error| EngineExecutionError::BatchCommand {
                index: terminal_index,
                error: Box::new(EngineExecutionError::Frontend(error)),
                at: Some(terminal_offset),
            })?;
        if terminal.kind() != fln_parse::SourceCommandKind::Check {
            return Err(EngineExecutionError::TerminalCheckRequired);
        }
        for (index, (original_offset, command_source)) in commands.iter().enumerate() {
            let parsed = grammar
                .enter(|| fln_parse::parse_source_command(command_source))
                .map_err(|error| error.with_original_offset(*original_offset))
                .map_err(DefinitionFrontendError::Parse)
                .map_err(|error| EngineExecutionError::BatchCommand {
                    index,
                    error: Box::new(EngineExecutionError::Frontend(error)),
                    at: Some(*original_offset),
                })?;
            if !matches!(
                parsed.kind(),
                SourceCommandKind::Definition | SourceCommandKind::Example
            ) {
                return Err(EngineExecutionError::TerminalCheckDefinitionPrefix { index });
            }
        }

        let definition_prefix = if commands.is_empty() {
            None
        } else {
            match self.execute_source_commands(commands, options, limits, &[], &[(source, None)])? {
                Outcome::Complete(completed) => Some(completed),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let query_engine = definition_prefix
            .as_ref()
            .map_or(self, |completed| &completed.engine);
        let mut query_scope = query_engine.source_scope_with_options(options);
        query_scope.source_site =
            Some(source_check::source_site(source)?.at_offset(terminal_offset));
        let checked = grammar
            .enter(|| {
                let terminal = grammar
                    .expand_command(
                        terminal,
                        source_check::grammar::resolver(query_engine.environment(), &query_scope),
                    )
                    .map_err(DefinitionFrontendError::Parse)
                    .map_err(EngineExecutionError::Frontend)?;
                query_engine.check_parsed_source_command_in_scope(
                    terminal,
                    options,
                    limits.admission(),
                    0,
                    &query_scope,
                )
            })
            .map_err(|error| EngineExecutionError::BatchCommand {
                index: terminal_index,
                error: Box::new(error),
                at: Some(terminal_offset),
            })?;
        Ok(match checked {
            Outcome::Complete(check) => Outcome::Complete(TerminalSourceCheck {
                definition_prefix,
                source_module_order: Vec::new(),
                check,
            }),
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        })
    }

    /// Execute a closed definition-only module graph, then check the entry's
    /// terminal query against its exact completed environment.
    ///
    /// Every nonterminal command in every module must be a definition. The
    /// entry may contain no definition of its own: imported definitions still
    /// form the query environment. Graph planning, dependency visibility, and
    /// definition execution use the ordinary closed-module path. The terminal
    /// query itself is admitted only in a discarded scratch successor.
    pub fn check_terminal_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<TerminalSourceCheck>, EngineExecutionError> {
        if modules.is_empty() {
            return Err(EngineExecutionError::EmptyBatch);
        }
        if modules.len() > limits.source_modules.max_modules {
            return Err(EngineExecutionError::SourceModuleLimit {
                observed: modules.len(),
                limit: limits.source_modules.max_modules,
            });
        }
        let entry_matches = modules.iter().filter(|module| module.name == entry).count();
        match entry_matches {
            0 => {
                return Err(EngineExecutionError::MissingSourceEntry {
                    module: entry.clone(),
                });
            }
            1 => {}
            _ => {
                return Err(EngineExecutionError::DuplicateSourceModule {
                    module: entry.clone(),
                });
            }
        }

        let mut query_source = None;
        let mut rewritten = Vec::new();
        rewritten.try_reserve_exact(modules.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "terminal-check source module table",
                requested: modules.len(),
            }
        })?;
        for module in modules {
            let partitioned = fln_parse::partition_source_module(module.source)
                .map_err(DefinitionFrontendError::Parse)
                .map_err(EngineExecutionError::Frontend)?;
            let prefix_len = if module.name == entry {
                let terminal_index = partitioned
                    .commands
                    .len()
                    .checked_sub(1)
                    .ok_or(EngineExecutionError::TerminalCheckRequired)?;
                let (terminal_offset, terminal_source) =
                    partitioned.commands.last().copied().ok_or(
                        EngineExecutionError::UnexpectedPublication {
                            detail: "terminal source command disappeared after indexing",
                        },
                    )?;
                let terminal = fln_parse::parse_source_command(terminal_source)
                    .map_err(|error| error.with_original_offset(terminal_offset))
                    .map_err(DefinitionFrontendError::Parse)
                    .map_err(|error| EngineExecutionError::BatchCommand {
                        index: terminal_index,
                        error: Box::new(EngineExecutionError::Frontend(error)),
                        at: Some(terminal_offset),
                    })?;
                if terminal.kind() != fln_parse::SourceCommandKind::Check {
                    return Err(EngineExecutionError::TerminalCheckRequired);
                }
                query_source = Some((terminal_offset, terminal, module.source));
                terminal_index
            } else {
                partitioned.commands.len()
            };
            for (index, (original_offset, command_source)) in
                partitioned.commands.iter().take(prefix_len).enumerate()
            {
                let parsed = fln_parse::parse_source_command(command_source)
                    .map_err(|error| error.with_original_offset(*original_offset))
                    .map_err(DefinitionFrontendError::Parse)
                    .map_err(|error| EngineExecutionError::BatchCommand {
                        index,
                        error: Box::new(EngineExecutionError::Frontend(error)),
                        at: Some(*original_offset),
                    })?;
                if !matches!(
                    parsed.kind(),
                    SourceCommandKind::Definition | SourceCommandKind::Example
                ) {
                    return Err(EngineExecutionError::TerminalCheckModuleDefinitionPrefix {
                        module: module.name.clone(),
                        index,
                    });
                }
            }
            let source = if module.name == entry {
                let (terminal_offset, _) = partitioned.commands.get(prefix_len).copied().ok_or(
                    EngineExecutionError::UnexpectedPublication {
                        detail: "terminal source command disappeared after preflight",
                    },
                )?;
                module.source.get(..terminal_offset.0).ok_or(
                    EngineExecutionError::UnexpectedPublication {
                        detail: "terminal source command offset escaped its module bytes",
                    },
                )?
            } else {
                module.source
            };
            rewritten.push(SourceModuleInput {
                name: module.name,
                source,
            });
        }
        let (query_offset, query, original_source) =
            query_source.ok_or(EngineExecutionError::TerminalCheckRequired)?;
        let completed = match self.execute_source_modules_internal(
            &rewritten,
            entry,
            options,
            limits,
            SourceModuleCommandPolicy::DefinitionPrefix,
        )? {
            Outcome::Complete(completed) => completed.batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let query_index = completed.executions.len() + completed.source_admissions.len();
        let mut query_scope = completed.engine.source_scope_with_options(options);
        query_scope.source_module = Some(entry.clone());
        query_scope.source_site =
            Some(source_check::source_site(original_source)?.at_offset(query_offset));
        let checked = completed
            .engine
            .check_parsed_source_command_in_scope(
                query,
                options,
                limits.admission(),
                0,
                &query_scope,
            )
            .map_err(|error| EngineExecutionError::BatchCommand {
                index: query_index,
                error: Box::new(error),
                at: Some(query_offset),
            })?;
        Ok(match checked {
            Outcome::Complete(check) => {
                let mut completed = completed;
                let source_module_order = std::mem::take(&mut completed.source_module_order);
                let definition_prefix =
                    if completed.executions.is_empty() && completed.source_admissions.is_empty() {
                        None
                    } else {
                        Some(completed)
                    };
                Outcome::Complete(TerminalSourceCheck {
                    definition_prefix,
                    source_module_order,
                    check,
                })
            }
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        })
    }

    /// Execute a closed local source-module graph with a mixed command stream
    /// in the selected entry module.
    ///
    /// Every dependency module executes definitions and evaluations silently in
    /// the ordinary deterministic dependency order. Dependency `#check` queries
    /// are likewise silent and scratch-only: each candidate is dual-checked,
    /// attributed to its source module, and included in the same transitive
    /// visibility proof as published declarations before its scratch successor
    /// is discarded. The entry then runs definitions, evaluations, and checks in
    /// source order against the exact completed dependency environment.
    /// Dependency execution and entry output are retained separately so a
    /// presentation can reject any non-returning VM exit before exposing the
    /// entry's buffered output. An import-only entry completes as an empty entry
    /// stream after the dependency closure; no dependency result is promoted to
    /// entry output.
    pub fn execute_source_modules_with_entry_checks(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<SourceModuleCommandBatchExecution>, EngineExecutionError> {
        if modules.is_empty() {
            return Err(EngineExecutionError::EmptyBatch);
        }
        if modules.len() > limits.source_modules.max_modules {
            return Err(EngineExecutionError::SourceModuleLimit {
                observed: modules.len(),
                limit: limits.source_modules.max_modules,
            });
        }
        let entry_matches = modules.iter().filter(|module| module.name == entry).count();
        match entry_matches {
            0 => {
                return Err(EngineExecutionError::MissingSourceEntry {
                    module: entry.clone(),
                });
            }
            1 => {}
            _ => {
                return Err(EngineExecutionError::DuplicateSourceModule {
                    module: entry.clone(),
                });
            }
        }

        let mut entry_commands = None;
        let mut rewritten = Vec::new();
        rewritten.try_reserve_exact(modules.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "mixed-entry source module table",
                requested: modules.len(),
            }
        })?;
        for module in modules {
            let partitioned = fln_parse::partition_source_module(module.source)
                .map_err(DefinitionFrontendError::Parse)
                .map_err(EngineExecutionError::Frontend)?;
            let source = if module.name == entry {
                let first_offset = partitioned.commands.first().map(|(offset, _)| *offset);
                entry_commands = Some(partitioned.commands);
                match first_offset {
                    Some(first_offset) => module.source.get(..first_offset.0).ok_or(
                        EngineExecutionError::UnexpectedPublication {
                            detail: "entry source command offset escaped its module bytes",
                        },
                    )?,
                    None => module.source,
                }
            } else {
                module.source
            };
            rewritten.push(SourceModuleInput {
                name: module.name,
                source,
            });
        }
        let entry_commands =
            entry_commands.ok_or_else(|| EngineExecutionError::MissingSourceEntry {
                module: entry.clone(),
            })?;
        let dependency_plan = match self.execute_source_modules_internal(
            &rewritten,
            entry,
            options,
            limits,
            SourceModuleCommandPolicy::MixedPrefix,
        )? {
            Outcome::Complete(completed) => completed,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let dependency_command_count = dependency_plan.command_count;
        let dependency_execution_command_indices = dependency_plan
            .execution_command_indices
            .ok_or(EngineExecutionError::UnexpectedPublication {
                detail: "mixed dependency execution omitted its source command index table",
            })?;
        let mut dependency_prefix = dependency_plan.batch;
        let entry_execution = if entry_commands.is_empty() {
            dependency_prefix
                .engine
                .empty_source_command_execution(options)
        } else {
            match dependency_prefix.engine.execute_source_command_stream(
                entry_commands,
                options,
                limits,
                true,
                &[],
                None,
                None,
                None,
                EvaluationPresentation::Raw,
                &[(
                    modules
                        .iter()
                        .find(|module| module.name == entry)
                        .expect("validated entry module")
                        .source,
                    Some(entry),
                )],
                None,
                None,
                true,
                false,
            )? {
                Outcome::Complete(completed) => completed,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let source_module_order = std::mem::take(&mut dependency_prefix.source_module_order);
        let dependency_prefix = if dependency_prefix.executions.is_empty()
            && dependency_prefix.source_admissions.is_empty()
        {
            None
        } else {
            Some(dependency_prefix)
        };
        Ok(Outcome::Complete(SourceModuleCommandBatchExecution {
            dependency_prefix,
            dependency_command_count,
            dependency_execution_command_indices,
            source_module_order,
            entry: entry_execution,
        }))
    }

    fn execute_parsed_source_definition(
        &self,
        parsed: fln_parse::ParsedDefinition,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let mut scope = self.source_scope_with_options(options);
        scope.source_site = Some(source_check::source_site(&parsed.reconstruct_original())?);
        if fln_elab::source::scope::simp::registration(parsed.syntax())
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_some()
            || !fln_elab::source::scope::simp::named::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            || fln_elab::source::scope::simp::reducibility(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_some()
            || fln_elab::source::scope::simp::macro_inline(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
            || !fln_elab::source::scope::executable::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            || !fln_elab::source::scope::eliminators::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
        {
            return Err(EngineExecutionError::Frontend(
                DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                        expected: "an executable definition; use check-source for declaration attributes",
                    },
                ),
            ));
        }
        if fln_elab::source::instance_registration(parsed.syntax())
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_some()
            || !fln_elab::source::default_instance_registration(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
        {
            return Err(EngineExecutionError::Frontend(
                DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                        expected: "an executable definition; use check-source for instance attributes",
                    },
                ),
            ));
        }
        let elaborated = match source_records::elaboration_outcome(
            fln_elab::elaborate_definition_with_effects_in_scope_with_budget(
                parsed.syntax(),
                self.environment(),
                limits.kernel,
                &scope,
            ),
        )? {
            Outcome::Complete(declaration) => declaration,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // If a root-match fallback exists, strip the root matcher; otherwise admit any inline
        // matchers onto a scratch engine before executing.
        let (scratch_matchers, elaborated) =
            if elaborated.compiled_value.is_some() || elaborated.matchers.is_empty() {
                (None, elaborated.without_matchers())
            } else {
                let admitted =
                    match self.admit_matchers(&elaborated.matchers, options, limits.admission())? {
                        Outcome::Complete(batch) => batch,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                (admitted, elaborated)
            };
        if !elaborated.auxiliary_declarations.is_empty() {
            return Err(EngineExecutionError::NotImplemented {
                feature: "auxiliary declarations in a direct executable source definition",
            });
        }
        let execution_engine = scratch_matchers
            .as_ref()
            .map_or(self, |batch| &batch.engine);
        Ok(
            match execution_engine.execute_definition_entry_with_helpers(
                elaborated.declaration,
                &elaborated.local_functions,
                options,
                limits,
                source_evaluation::Entry::Value,
            )? {
                Outcome::Complete(mut execution) => {
                    source_records::apply_execution_effects(
                        &mut execution,
                        false,
                        elaborated.irreducible,
                        elaborated.equation_info.as_ref(),
                        options,
                    )?;
                    for (helper_name, status) in &elaborated.local_function_reducibilities {
                        if matches!(
                            execution.engine.environment().find(helper_name),
                            Some(ConstantInfo::Defn(_))
                        ) {
                            execution.engine.environment = source_records::set_reducibility(
                                &execution.engine,
                                helper_name,
                                *status,
                            )?;
                            execution.result_logical_root = execution.engine.logical_root(options);
                        }
                    }
                    let scope = scope
                        .for_declaration(parsed.syntax())
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?;
                    execution.engine = match execution.engine.freeze_source_equation_policy(
                        &execution.declaration,
                        &scope,
                        options,
                        limits.kernel,
                    )? {
                        Outcome::Complete(engine) => engine,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    execution.result_logical_root = execution.engine.logical_root(options);
                    Outcome::Complete(execution)
                }
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    /// Execute the bounded Nat definitions in a nonempty sequence of source
    /// files atomically.
    ///
    /// Each file may contain one or more commands. The seed parser partitions
    /// only on real `def` tokens, then parses every slice through its existing
    /// single-command authority. Commands observe the immutable successor of the
    /// command before them across file boundaries. A refusal or non-answer at any
    /// flattened command index returns no batch successor, so the caller can only
    /// retain the original `self`. Completed per-command roots remain in the
    /// successful result and form a checkable continuity chain.
    pub fn execute_nat_definitions(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError> {
        let mut commands = Vec::new();
        for source in sources {
            let partitioned =
                fln_parse::partition_nat_definition_commands(source).map_err(|error| {
                    EngineExecutionError::BatchCommand {
                        index: commands.len(),
                        error: Box::new(EngineExecutionError::Frontend(
                            NatDefinitionFrontendError::Parse(error),
                        )),
                        at: None,
                    }
                })?;
            let requested = commands.len().checked_add(partitioned.len()).ok_or(
                EngineExecutionError::AllocationFailure {
                    resource: "definition command table",
                    requested: usize::MAX,
                },
            )?;
            commands.try_reserve(partitioned.len()).map_err(|_| {
                EngineExecutionError::AllocationFailure {
                    resource: "definition command table",
                    requested,
                }
            })?;
            commands.extend(partitioned);
        }
        self.execute_batch(commands.len(), options, |engine, index| {
            use fln_syntax::tree::Syntax;

            let (original_offset, source) = commands[index];
            let parsed = match fln_parse::parse_nat_definition(source) {
                Ok(parsed) => parsed,
                Err(error) => {
                    return (
                        Some(original_offset),
                        Err(EngineExecutionError::Frontend(
                            NatDefinitionFrontendError::Parse(
                                error.with_original_offset(original_offset),
                            ),
                        )),
                    );
                }
            };
            // The Nat grammar's canonical declaration carries its keyword's
            // position; the partition slice itself may start with comments.
            let keyword = match parsed.syntax() {
                Syntax::Node { args, .. } => {
                    args.get(1).and_then(|declaration| match declaration {
                        Syntax::Node { args, .. } => args.first(),
                        _ => None,
                    })
                }
                _ => None,
            };
            let command_offset = keyword
                .and_then(|keyword| keyword.info().pos(true))
                .map(|at| {
                    fln_parse::BytePos(original_offset.0 + parsed.source_view().to_original(at).0)
                })
                .unwrap_or(original_offset);
            (
                Some(command_offset),
                engine.execute_parsed_nat_definition(parsed, options, limits),
            )
        })
    }

    /// Execute a nonempty source-file sequence in the bounded exact Nat/String/Bool
    /// grammar atomically. Each command observes the checked successor of the
    /// prior command; any refusal or non-answer exposes no batch successor.
    pub fn execute_source_definitions(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError> {
        let mut commands = Vec::new();
        let mut source_files = Vec::new();
        let mut file_starts = Vec::new();
        file_starts.try_reserve_exact(sources.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source file boundary table",
                requested: sources.len(),
            }
        })?;
        let grammar = source_check::grammar::SourceGrammar::for_engine(self, None, false)?;
        for source in sources {
            let partitioned = grammar
                .enter(|| fln_parse::partition_source_module(source))
                .map_err(|error| EngineExecutionError::BatchCommand {
                    index: commands.len(),
                    error: Box::new(EngineExecutionError::Frontend(
                        DefinitionFrontendError::Parse(error),
                    )),
                    at: None,
                })?;
            if !partitioned.imports.is_empty() {
                return Err(EngineExecutionError::ImportsRequireResolver {
                    imports: partitioned.imports,
                });
            }
            let requested = commands
                .len()
                .checked_add(partitioned.commands.len())
                .ok_or(EngineExecutionError::AllocationFailure {
                    resource: "definition command table",
                    requested: usize::MAX,
                })?;
            commands
                .try_reserve(partitioned.commands.len())
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "definition command table",
                    requested,
                })?;
            if !commands.is_empty() && !partitioned.commands.is_empty() {
                file_starts.push(commands.len());
            }
            if !partitioned.commands.is_empty() {
                source_files.push((*source, None));
            }
            commands.extend(partitioned.commands);
        }
        self.execute_source_commands(commands, options, limits, &file_starts, &source_files)
    }

    /// Execute an exact, caller-named closed source-module import graph.
    ///
    /// Every direct import must name another supplied module. The entry must
    /// reach every row, so an unused file cannot silently influence which final
    /// definition is reported. Modules are dependency-sorted with structural
    /// [`Name`] order as the CGSE tie-break; definitions retain source order
    /// within a module. A completed declaration may reference definitions from
    /// only its own module or a transitive import; scheduling order grants no
    /// visibility. Graph refusal, frontend refusal, admission non-answer, or
    /// execution failure exposes no successor engine.
    pub fn execute_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError> {
        Ok(self
            .execute_source_modules_internal(
                modules,
                entry,
                options,
                limits,
                SourceModuleCommandPolicy::ExecutableOnly,
            )?
            .map_complete(|completed| completed.batch))
    }

    fn execute_source_modules_internal(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: EngineExecutionLimits,
        policy: SourceModuleCommandPolicy,
    ) -> Result<Outcome<PlannedSourceModuleExecution>, EngineExecutionError> {
        if modules.is_empty() {
            return Err(EngineExecutionError::EmptyBatch);
        }
        if modules.len() > limits.source_modules.max_modules {
            return Err(EngineExecutionError::SourceModuleLimit {
                observed: modules.len(),
                limit: limits.source_modules.max_modules,
            });
        }

        let mut owners = BTreeMap::new();
        for (index, module) in modules.iter().enumerate() {
            bounded_source_module_name_depth(module.name, limits.source_modules.max_name_depth)?;
            if owners.insert(module.name.clone(), index).is_some() {
                return Err(EngineExecutionError::DuplicateSourceModule {
                    module: module.name.clone(),
                });
            }
        }
        let Some(&entry_index) = owners.get(entry) else {
            return Err(EngineExecutionError::MissingSourceEntry {
                module: entry.clone(),
            });
        };

        let mut parsed = Vec::new();
        parsed.try_reserve_exact(modules.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "parsed source module table",
                requested: modules.len(),
            }
        })?;
        let mut import_presentations = 0_usize;
        for module in modules {
            let partitioned =
                fln_parse::partition_source_module(module.source).map_err(|error| {
                    EngineExecutionError::Frontend(DefinitionFrontendError::Parse(error))
                })?;
            for import in &partitioned.imports {
                bounded_source_module_name_depth(import, limits.source_modules.max_name_depth)?;
            }
            import_presentations = import_presentations
                .checked_add(partitioned.imports.len())
                .ok_or(EngineExecutionError::SourceImportLimit {
                    observed: usize::MAX,
                    limit: limits.source_modules.max_imports,
                })?;
            if import_presentations > limits.source_modules.max_imports {
                return Err(EngineExecutionError::SourceImportLimit {
                    observed: import_presentations,
                    limit: limits.source_modules.max_imports,
                });
            }
            parsed.push(partitioned);
        }
        let mut dependencies = vec![Vec::new(); modules.len()];
        let mut remaining = vec![0_usize; modules.len()];
        let mut dependents = vec![Vec::new(); modules.len()];
        for (index, module) in parsed.iter().enumerate() {
            let mut unique = BTreeSet::new();
            let mut missing = BTreeSet::new();
            for import in &module.imports {
                match owners.get(import).copied() {
                    Some(owner) => {
                        unique.insert(owner);
                    }
                    None => {
                        missing.insert(import.clone());
                    }
                }
            }
            if !missing.is_empty() {
                return Err(EngineExecutionError::MissingSourceImports {
                    module: modules[index].name.clone(),
                    imports: missing.into_iter().collect(),
                });
            }
            dependencies[index]
                .try_reserve_exact(unique.len())
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source module dependency table",
                    requested: unique.len(),
                })?;
            dependencies[index].extend(unique.iter().copied());
            remaining[index] = unique.len();
            for dependency in unique {
                dependents[dependency].push(index);
            }
        }

        let mut reachable = vec![false; modules.len()];
        let mut pending = vec![entry_index];
        while let Some(index) = pending.pop() {
            if reachable[index] {
                continue;
            }
            reachable[index] = true;
            pending.extend(dependencies[index].iter().copied());
        }
        let unreachable = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| !reachable[*index])
            .map(|(_, module)| module.name.clone())
            .collect::<Vec<_>>();
        if !unreachable.is_empty() {
            return Err(EngineExecutionError::UnreachableSourceModules {
                entry: entry.clone(),
                modules: unreachable,
            });
        }

        let mut ready = modules
            .iter()
            .enumerate()
            .filter(|(index, _)| remaining[*index] == 0)
            .map(|(index, module)| (module.name.clone(), index))
            .collect::<BTreeSet<_>>();
        let mut order = Vec::new();
        order.try_reserve_exact(modules.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source module order",
                requested: modules.len(),
            }
        })?;
        while let Some((_, index)) = ready.pop_first() {
            order.push(index);
            for dependent in &dependents[index] {
                remaining[*dependent] = remaining[*dependent].checked_sub(1).ok_or(
                    EngineExecutionError::UnexpectedPublication {
                        detail: "source module dependency count underflowed",
                    },
                )?;
                if remaining[*dependent] == 0 {
                    ready.insert((modules[*dependent].name.clone(), *dependent));
                }
            }
        }
        if order.len() != modules.len() {
            return Err(EngineExecutionError::SourceModuleCycle {
                modules: modules
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| remaining[*index] != 0)
                    .map(|(_, module)| module.name.clone())
                    .collect(),
            });
        }
        if policy.require_entry_command() && parsed[entry_index].commands.is_empty() {
            return Err(EngineExecutionError::EmptySourceEntry {
                module: entry.clone(),
            });
        }

        let module_order = order
            .iter()
            .map(|index| modules[*index].name.clone())
            .collect::<Vec<_>>();
        let command_count = order.iter().try_fold(0_usize, |total, index| {
            total.checked_add(parsed[*index].commands.len())
        });
        let Some(command_count) = command_count else {
            return Err(EngineExecutionError::AllocationFailure {
                resource: "definition command table",
                requested: usize::MAX,
            });
        };
        let mut commands = Vec::new();
        commands.try_reserve_exact(command_count).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "definition command table",
                requested: command_count,
            }
        })?;
        let mut command_owners = Vec::new();
        command_owners
            .try_reserve_exact(command_count)
            .map_err(|_| EngineExecutionError::AllocationFailure {
                resource: "source command ownership table",
                requested: command_count,
            })?;
        let mut file_starts = Vec::new();
        file_starts.try_reserve_exact(order.len()).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "source module boundary table",
                requested: order.len(),
            }
        })?;
        for &index in &order {
            if !commands.is_empty() && !parsed[index].commands.is_empty() {
                file_starts.push(commands.len());
            }
            commands.extend(parsed[index].commands.iter().copied());
            command_owners.extend(std::iter::repeat_n(index, parsed[index].commands.len()));
        }
        if policy.allow_empty_batch() && commands.is_empty() {
            let root = self.logical_root(options);
            return Ok(Outcome::Complete(PlannedSourceModuleExecution {
                batch: DefinitionBatchExecution {
                    engine: self.clone(),
                    base_logical_root: root,
                    result_logical_root: root,
                    executions: Vec::new(),
                    source_module_order: module_order,
                    source_evaluation_indices: Vec::new(),
                    source_admissions: Vec::new(),
                    source_execution_command_indices: Vec::new(),
                },
                command_count,
                execution_command_indices: policy.allow_scratch_checks().then(Vec::new),
            }));
        }
        {
            let mixed = match self.execute_source_command_stream(
                commands,
                options,
                limits,
                policy.allow_scratch_checks(),
                &file_starts,
                None,
                None,
                None,
                EvaluationPresentation::Raw,
                &order
                    .iter()
                    .filter(|index| !parsed[**index].commands.is_empty())
                    .map(|index| (modules[*index].source, Some(modules[*index].name)))
                    .collect::<Vec<_>>(),
                None,
                None,
                true,
                false,
            )? {
                Outcome::Complete(completed) => completed,
                Outcome::Inconclusive(inconclusive) => {
                    return Ok(Outcome::Inconclusive(inconclusive));
                }
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            let mut execution_owners = Vec::new();
            execution_owners
                .try_reserve_exact(mixed.execution_command_indices.len())
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source execution ownership table",
                    requested: mixed.execution_command_indices.len(),
                })?;
            for &command_index in &mixed.execution_command_indices {
                let Some(&owner) = command_owners.get(command_index) else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "source execution index escaped its command ownership table",
                    });
                };
                execution_owners.push(owner);
            }

            let mut check_owners = Vec::new();
            check_owners
                .try_reserve_exact(mixed.checks.len())
                .map_err(|_| EngineExecutionError::AllocationFailure {
                    resource: "source scratch-check ownership table",
                    requested: mixed.checks.len(),
                })?;
            check_owners.resize(mixed.checks.len(), usize::MAX);
            for output in &mixed.outputs {
                let (SourceCommandOutput::Check {
                    command_index,
                    check_index,
                }
                | SourceCommandOutput::Example {
                    command_index,
                    check_index,
                }) = output
                else {
                    continue;
                };
                let Some(&owner) = command_owners.get(*command_index) else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "source check index escaped its command ownership table",
                    });
                };
                let Some(slot) = check_owners.get_mut(*check_index) else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "source check output escaped its retained check table",
                    });
                };
                if *slot != usize::MAX {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "source check output repeated a retained check index",
                    });
                }
                *slot = owner;
            }
            if check_owners.contains(&usize::MAX) {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "source check ownership omitted a retained scratch check",
                });
            }
            verify_source_module_visibility(
                modules,
                &dependencies,
                &order,
                SourceModuleVisibilitySubjects {
                    execution_owners: &execution_owners,
                    command_owners: &command_owners,
                    completed: &mixed.batch,
                    check_owners: &check_owners,
                    checks: &mixed.checks,
                },
                limits.source_modules.max_dependency_presentations,
            )?;
            // This presentation has no guard judge: refuse rather than print the guarded
            // command's output as if no `#guard_msgs` were there.
            if let Some(guard) = mixed.guards.first() {
                return Err(EngineExecutionError::BatchCommand {
                    index: guard.command_index,
                    error: Box::new(EngineExecutionError::NotImplemented {
                        feature: "`#guard_msgs` in a source module build",
                    }),
                    at: None,
                });
            }
            if !mixed.traces.is_empty() {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "raw tactic traces in a source module build without a message channel",
                });
            }
            let SourceCommandBatchExecution {
                mut batch,
                command_count,
                execution_command_indices,
                final_file_base,
                ..
            } = mixed;
            if parsed[entry_index].commands.is_empty() {
                batch.engine.environment =
                    fln_elab::source::scope::simp::export::export_source_module(
                        &final_file_base,
                        &batch.engine.environment,
                    )
                    .map_err(|error| {
                        EngineExecutionError::ScopeTransition {
                            message: error.to_string(),
                        }
                    })?;
                batch.result_logical_root = batch.engine.logical_root(options);
            }
            batch.source_module_order = module_order;
            Ok(Outcome::Complete(PlannedSourceModuleExecution {
                batch,
                command_count,
                execution_command_indices: Some(execution_command_indices),
            }))
        }
    }

    fn execute_source_commands(
        &self,
        commands: Vec<(fln_parse::BytePos, &[u8])>,
        options: &KVMap,
        limits: EngineExecutionLimits,
        file_starts: &[usize],
        source_files: &[(&[u8], Option<&Name>)],
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError> {
        Ok(
            match self.execute_source_command_stream(
                commands,
                options,
                limits,
                false,
                file_starts,
                None,
                None,
                None,
                EvaluationPresentation::Raw,
                source_files,
                None,
                None,
                true,
                false,
            )? {
                // This door returns no per-command outputs, so nothing could judge a guard:
                // refuse rather than run the guarded command unjudged.
                Outcome::Complete(completed) => match completed.guards.first() {
                    Some(guard) => {
                        return Err(EngineExecutionError::BatchCommand {
                            index: guard.command_index,
                            error: Box::new(EngineExecutionError::NotImplemented {
                                feature: "`#guard_msgs` outside the `lean` front door",
                            }),
                            at: None,
                        });
                    }
                    None if completed.traces.is_empty() => Outcome::Complete(completed.batch),
                    None => {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "raw tactic traces without a command output channel",
                        });
                    }
                },
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    /// Execute a nonempty sequence of already-elaborated definitions atomically.
    ///
    /// This is the reusable project-sized door over [`Self::execute_definition`]:
    /// each declaration is admitted, published, compiled, and executed against
    /// the preceding immutable successor. A refusal or non-answer exposes no
    /// batch successor, while a completed result carries every root transition
    /// and the final queryable environment.
    pub fn execute_definitions(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError> {
        self.execute_batch(declarations.len(), options, |engine, index| {
            (
                None,
                engine.execute_definition(declarations[index].clone(), options, limits),
            )
        })
    }

    fn execute_batch<F>(
        &self,
        command_count: usize,
        options: &KVMap,
        mut execute: F,
    ) -> Result<Outcome<DefinitionBatchExecution>, EngineExecutionError>
    where
        F: FnMut(
            &Engine,
            usize,
        ) -> (
            Option<fln_parse::BytePos>,
            Result<Outcome<DefinitionExecution>, EngineExecutionError>,
        ),
    {
        if command_count == 0 {
            return Err(EngineExecutionError::EmptyBatch);
        }
        let mut executions = Vec::new();
        executions.try_reserve_exact(command_count).map_err(|_| {
            EngineExecutionError::AllocationFailure {
                resource: "definition batch results",
                requested: command_count,
            }
        })?;
        let base_logical_root = self.logical_root(options);
        let mut engine = self.clone();
        for index in 0..command_count {
            let (source_offset, result) = execute(&engine, index);
            let execution = match result {
                Ok(Outcome::Complete(execution)) => execution,
                Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                Err(error) => {
                    return Err(EngineExecutionError::BatchCommand {
                        index,
                        error: Box::new(error),
                        at: source_offset,
                    });
                }
            };
            engine = execution.engine.clone();
            executions.push(execution);
        }
        let result_logical_root = engine.logical_root(options);
        Ok(Outcome::Complete(DefinitionBatchExecution {
            engine,
            base_logical_root,
            result_logical_root,
            executions,
            source_module_order: Vec::new(),
            source_evaluation_indices: Vec::new(),
            source_admissions: Vec::new(),
            source_execution_command_indices: Vec::new(),
        }))
    }

    /// Admit, publish, compile, canonically encode/decode, and execute one
    /// already-elaborated definition.
    ///
    /// This is the reusable engine seam behind [`Self::execute_nat_definition`].
    /// It accepts the compiler's substantially broader implemented closed-
    /// expression subset rather than the seed parser's literal-or-identifier
    /// Nat-term subset.
    /// References to closed, universe-free first-order definitions over exact
    /// `Nat` and `String` parameter/result types are compiled from the types and
    /// bodies already published in the base environment. This is the first
    /// environment-to-compiler catalog bridge; other runtime signatures remain
    /// explicit compiler refusals. Non-definition declarations are explicit
    /// refusals because they have no executable body.
    ///
    /// The independent checker receives a complete checker-owned projection of
    /// the base environment and candidate. Its agreement is a mandatory council
    /// veto seat, never an alternative publication authority. Publication creates
    /// only a local immutable successor until compilation and execution complete,
    /// so a later refusal or non-answer exposes no partially advanced engine.
    /// Golem captures the pin-defined `maxHeartbeats` value from `options` at
    /// command entry; its own instruction and stack ceilings remain the separate
    /// explicit [`EngineExecutionLimits`] policy.
    pub fn execute_definition(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineExecutionLimits,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        self.execute_definition_entry(
            declaration,
            options,
            limits,
            source_evaluation::Entry::Value,
        )
    }

    fn execute_definition_entry(
        &self,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineExecutionLimits,
        entry: source_evaluation::Entry,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        self.execute_definition_entry_with_helpers(declaration, &[], options, limits, entry)
    }

    fn execute_definition_entry_with_helpers(
        &self,
        declaration: Declaration,
        helpers: &[Declaration],
        options: &KVMap,
        limits: EngineExecutionLimits,
        entry: source_evaluation::Entry,
    ) -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let prepared = match self.prepare_definition_entry_with_helpers(
            declaration,
            helpers,
            options,
            limits,
            entry,
        )? {
            Outcome::Complete(prepared) => prepared,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let PreparedDefinition {
            admission,
            runtime_type,
            io_result_types,
            fir,
            runtime_root,
            computed_family: _,
        } = prepared;
        // Optimization may change cost, never whether the program lowers.
        let lowered = fln_comp::fir::optimize(&fir, limits.ingress.fir)
            .ok()
            .and_then(|optimized| fln_comp::fir::lower_to_flbc(&optimized).ok())
            .map_or_else(|| fln_comp::fir::lower_to_flbc(&fir), Ok)
            .map_err(EngineExecutionError::Lowering)?;
        let lowered = fln_comp::flbc::insert_ownership(&lowered, limits.ownership)
            .map_err(LoweringError::OwnershipInsertion)
            .map_err(EngineExecutionError::Lowering)?
            .into_program();
        let flbc_artifact = fln_comp::flbc::encode_canonical(&lowered, limits.flbc_codec)
            .map_err(EngineExecutionError::Codec)?;
        let executable = fln_comp::flbc::decode_canonical(&flbc_artifact, limits.flbc_codec)
            .map_err(EngineExecutionError::Codec)?;
        let cache_context = ExecutionCacheContext::new(
            ContentRoot::new(runtime_root.0.0),
            source_run_build_profile().0,
            self.mode,
        );
        let exit = match execute_golem_cached(&executable, options, limits.vm, cache_context) {
            Outcome::Complete(exit) => exit,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        Ok(Outcome::Complete(DefinitionExecution {
            engine: admission.engine,
            declaration: admission.declaration,
            runtime_type,
            io_result_types,
            evaluation_presentation: None,
            evaluation_output: None,
            io_stdout: None,
            base_logical_root: admission.base_logical_root,
            result_logical_root: admission.result_logical_root,
            flbc_artifact,
            exit,
            checker: admission.checker,
            evaluation_auxiliaries: Vec::new(),
            local_functions: admission.admissions.into_iter().skip(1).collect(),
        }))
    }

    fn prepare_definition_entry_with_helpers(
        &self,
        declaration: Declaration,
        helpers: &[Declaration],
        options: &KVMap,
        limits: EngineExecutionLimits,
        entry: source_evaluation::Entry,
    ) -> Result<Outcome<PreparedDefinition>, EngineExecutionError> {
        let (expression, declared_type) = match &declaration {
            Declaration::Defn(definition) => {
                (definition.value.clone(), definition.base.type_.clone())
            }
            Declaration::Axiom(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration { kind: "axiom" });
            }
            Declaration::Thm(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration { kind: "theorem" });
            }
            Declaration::Opaque(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration { kind: "opaque" });
            }
            Declaration::Mutual(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration {
                    kind: "mutual block",
                });
            }
            Declaration::Inductive(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration {
                    kind: "inductive block",
                });
            }
            Declaration::Quotient(_) => {
                return Err(EngineExecutionError::UnsupportedDeclaration {
                    kind: "quotient initialization",
                });
            }
        };
        let admission = match self
            .admit_declaration(declaration, options, limits.admission())
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(admission) => admission,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };

        // Check every generated helper BEFORE running any body. A bad helper
        // cannot turn a rejected source command into observable IO effects.
        let admission = match self.finish_local_function_admission(
            admission,
            helpers,
            &[],
            options,
            limits.admission(),
        )? {
            Outcome::Complete(admission) => admission,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Structural and well-founded definitions carry their executable
        // companions as helpers. The pin compiles the pre-definition,
        // `f._unsafe_rec`, rather than the logical recursor or fixpoint.
        // Compile that separately checked companion body instead.
        let companion = match &admission.declaration {
            Declaration::Defn(definition) if definition.safety == DefinitionSafety::Safe => {
                let name = Name::str(definition.base.name.clone(), "_unsafe_rec");
                helpers.iter().find_map(|helper| match helper {
                    Declaration::Mutual(members)
                        if members.len() == 1
                            && members[0].base.name == name
                            && members[0].safety == DefinitionSafety::Partial
                            && members[0].base.type_ == definition.base.type_ =>
                    {
                        Some(members[0].value.clone())
                    }
                    _ => None,
                })
            }
            _ => None,
        };
        let expression = companion.clone().unwrap_or(expression);
        // An unsafe recursive definition is its own executable body. Its
        // recursive constant exists only in the checked successor, unlike a
        // safe source definition's already-admitted executable companion.
        // Never use an unchecked header to make the compiler accept the call.
        // A companion body names itself, so it is compiled where both checkers
        // have admitted it.
        let executable_engine = if companion.is_some()
            || matches!(&admission.declaration,
            Declaration::Defn(definition) if definition.safety == DefinitionSafety::Unsafe)
        {
            &admission.engine
        } else {
            self
        };
        let runtime = executable_engine
            .runtime_environment(limits.ingress)
            .map_err(EngineExecutionError::Ingress)?;
        let executable_environment = &runtime.environment;
        // Ordinary safe entries compile against the predecessor, so their
        // newly admitted name is not part of the overlay above. It still must
        // not replace a private imported implementation that source lookup
        // deliberately cannot see. Successor-based entries are checked by the
        // overlay itself before reaching this point.
        if let Declaration::Defn(definition) = &admission.declaration
            && !executable_engine
                .environment()
                .contains(&definition.base.name)
            && executable_environment.contains(&definition.base.name)
        {
            return Err(EngineExecutionError::Ingress(
                IngressError::UnsupportedNode {
                    kind: "local declaration collides with a private runtime import",
                },
            ));
        }
        let runtime_root = executable_environment.logical_root(options);
        let mut preparation = runtime::Preparation::new(executable_environment, limits.ingress)
            .with_kernel_budget(limits.kernel)
            .with_executable_opaques(&runtime.executable_opaques)
            .with_runtime_initializers(&runtime.runtime_initializers);
        let evaluated = match entry {
            source_evaluation::Entry::Value | source_evaluation::Entry::SourceValue => None,
            source_evaluation::Entry::Evaluation => preparation
                .evaluation_entry(&expression, &declared_type)
                .map_err(EngineExecutionError::Ingress)?,
        };
        let (expression, declared_type, io_result_types) = match evaluated {
            Some((expression, type_, types)) => (expression, type_, Some(types)),
            None => (expression, declared_type, None),
        };
        // This view belongs only to the source IR compiler. Ordinary value/IO
        // preparation retains static motive and record-type metadata. Proofs
        // are classified in the original admitted contexts before this view
        // changes any type-valued source parameter to an inert runtime slot.
        let source_view = if matches!(entry, source_evaluation::Entry::SourceValue) {
            preparation
                .source_value_view(&expression, &declared_type)
                .map_err(EngineExecutionError::Ingress)?
        } else {
            None
        };
        // Closure signature preparation must inspect the same executable body
        // as expression preparation. Even without static type slots, a checked
        // companion can replace a logical fixpoint that has no executable body.
        // This private view never changes the admitted logical declaration.
        let source_declaration = (companion.is_some() || source_view.is_some()).then(|| {
            let (value, type_) = source_view
                .as_ref()
                .map_or((&expression, &declared_type), |(value, type_)| {
                    (value, type_)
                });
            let mut declaration = admission.declaration.clone();
            if let Declaration::Defn(definition) = &mut declaration {
                definition.base.type_ = type_.clone();
                definition.value = value.clone();
            }
            declaration
        });
        let (expression, declared_type) = source_view.unwrap_or((expression, declared_type));
        let runtime_type = preparation
            .normalize_type(&declared_type)
            .map_err(EngineExecutionError::Ingress)?;
        let computed_family = if matches!(entry, source_evaluation::Entry::SourceValue) {
            preparation
                .track_source_abi_computed_fields(&runtime_type)
                .map_err(EngineExecutionError::Ingress)?
        } else {
            None
        };
        let root_result = preparation.root_result(&runtime_type);
        let expression = preparation
            .expression_at_type(&expression, Some(declared_type.clone()))
            .map_err(EngineExecutionError::Ingress)?;
        let mut catalog = executable_dependencies(
            executable_environment,
            &expression,
            limits.ingress,
            &mut preparation,
        )
        .map_err(EngineExecutionError::Ingress)?;
        let local_lambda = executable_lambda(
            source_declaration
                .as_ref()
                .unwrap_or(&admission.declaration),
            &expression,
            &mut preparation,
        )
        .map_err(EngineExecutionError::Ingress)?;
        if let Some(lambda) = local_lambda {
            preparation.lambdas.push(lambda);
        }
        preparation
            .refine_expression_captures(&expression)
            .map_err(EngineExecutionError::Ingress)?;
        let interfaces = preparation
            .finalize_callables(&mut catalog.functions, &mut catalog.intrinsics)
            .map_err(EngineExecutionError::Ingress)?;
        let ingress = fln_comp::ingress::lower_closed_expr_at_result(
            &expression,
            &catalog.scalar_constructors,
            &catalog.intrinsics,
            &preparation.constructors,
            preparation.callables(&catalog.functions),
            &interfaces,
            root_result,
            limits.ingress,
        )
        .map_err(EngineExecutionError::Ingress)?;
        Ok(Outcome::Complete(PreparedDefinition {
            admission,
            runtime_type,
            io_result_types,
            fir: ingress.into_fir(),
            runtime_root,
            computed_family,
        }))
    }
}

struct PreparedDefinition {
    admission: SourceDeclarationAdmission,
    runtime_type: Expr,
    io_result_types: Option<source_evaluation::IoResultTypes>,
    fir: fln_comp::fir::ValidatedProgram,
    runtime_root: LogicalRoot,
    /// A validated computed representation reached by the source ABI itself.
    /// Private cached values use the compiler's ordinary boxed data layouts;
    /// their logical or physical representation must not cross this interface.
    /// Boxed value execution does not use this source-export capability guard.
    computed_family: Option<Name>,
}

/// Execute a validated FLBC program on the Golem VM with the given option map
/// and execution limits. Returns the VM exit outcome — `Returned`, `Panicked`,
/// or `Refused` — wrapped in `Outcome` for the usual
/// `Complete`/`Inconclusive`/`InternalFault` tri-state.
///
/// This is the lowest-level public execution primitive: one program, one run,
/// no source parsing or elaboration. The `execute_flbc_artifact` function wraps
/// decoding, validation, *and* execution in one step; use this function when
/// you already hold a `ValidatedProgram` (e.g., from your own compilation or
/// from a cached validated artifact).
pub fn execute_golem_with_options(
    executable: &ValidatedProgram,
    options: &KVMap,
    limits: VmExecutionLimits,
) -> Outcome<VmExit> {
    fln_vm::interpreter::execute_with_context(
        executable,
        limits,
        CommandExecutionContext::from_options(options),
        None,
    )
}

/// Dispatch-cache slots for one engine-compiled program run.
///
/// The cache is direct-mapped by call site and holds only immutable validation
/// metadata, so this bounds its memory, not what can execute.
const ENGINE_INLINE_CACHE_SLOTS: usize = 4096;

/// What one `#eval` action may write under the `lean` presentation, which holds the bytes
/// until the door prints them at the command's position: that door's own output bound.
const LEAN_EVALUATION_STDOUT_LIMIT: usize = 16 * 1024 * 1024;

/// Execute an engine-compiled program through Golem's inline caches.
///
/// [`execute_golem_with_options`] is the uncached semantic path. Without a
/// cache every intrinsic call scans the whole generated extern census for its
/// row and parses that row's ownership contract again; the cache resolves each
/// call site once. The cache lives for this one run and is keyed by the
/// program, the environment it was admitted in, the build profile and the mode,
/// so it can only change how fast the VM answers, never what it answers. If
/// the cache cannot be allocated the run proceeds uncached.
fn execute_golem_cached(
    executable: &ValidatedProgram,
    options: &KVMap,
    limits: VmExecutionLimits,
    cache_context: ExecutionCacheContext,
) -> Outcome<VmExit> {
    let Ok(mut caches) = InlineCaches::try_new(ENGINE_INLINE_CACHE_SLOTS) else {
        return execute_golem_with_options(executable, options, limits);
    };
    fln_vm::interpreter::execute_cached_with_context(
        executable,
        limits,
        CommandExecutionContext::from_options(options),
        None,
        cache_context,
        &mut caches,
    )
}

/// Derive the compiler catalog from declarations that already passed K1.
///
/// This deliberately supports one exact family of erased scalar/owned
/// signatures. A raw
/// caller-supplied [`FunctionBinding`] would be able to replace a checked
/// constant's body or lie about its runtime type; neither is an acceptable
/// embeddable-engine boundary.
struct ExecutableCatalog {
    scalar_constructors: Vec<ScalarConstructorBinding>,
    intrinsics: Vec<IntrinsicBinding>,
    functions: Vec<FunctionBinding>,
}

struct ExecutableValueTypes {
    nat: Expr,
    string: Expr,
    bool_: Expr,
    float: Expr,
    float32: Expr,
    uint32: Option<Expr>,
    uint64: Option<Expr>,
    /// Set only after admitting an erased type-field representation and
    /// checking that its private name is absent from the logical environment.
    boxed: Option<Expr>,
    /// Private runtime carriers registered only after checking their complete
    /// admitted source contracts and ruling out logical-name collisions.
    native: std::collections::HashMap<Expr, (ValueType, CallableResultOwnership)>,
    records: std::collections::HashSet<Expr>,
    closures: std::collections::HashMap<Expr, ValueType>,
}

impl ExecutableValueTypes {
    fn bounded_source(environment: &Environment) -> Self {
        Self {
            nat: Expr::const_(Name::from_components(["Nat"]), Vec::new()),
            string: Expr::const_(Name::from_components(["String"]), Vec::new()),
            bool_: Expr::const_(Name::from_components(["Bool"]), Vec::new()),
            float: Expr::const_(Name::from_components(["Float"]), Vec::new()),
            float32: Expr::const_(Name::from_components(["Float32"]), Vec::new()),
            uint32: native_word_type(environment, "UInt32"),
            uint64: native_word_type(environment, "UInt64"),
            boxed: None,
            native: std::collections::HashMap::new(),
            records: std::collections::HashSet::new(),
            closures: std::collections::HashMap::new(),
        }
    }
}

/// The bounded source seed models words as opaque native scalars. Imported
/// word structures retain their admitted record layouts until their complete
/// logical models have a native ABI contract; a familiar name is insufficient.
fn native_word_type(environment: &Environment, label: &str) -> Option<Expr> {
    let name = Name::from_components([label]);
    match environment.find(&name) {
        Some(ConstantInfo::Axiom(value))
            if !value.is_unsafe
                && value.base.level_params.is_empty()
                && value.base.type_ == Expr::sort(Level::one()) =>
        {
            Some(Expr::const_(name, vec![]))
        }
        _ => None,
    }
}

fn executable_dependencies(
    environment: &Environment,
    source: &Expr,
    limits: IngressLimits,
    preparation: &mut runtime::Preparation<'_>,
) -> Result<ExecutableCatalog, IngressError> {
    let mut pending = BTreeSet::new();
    let mut resolved = BTreeSet::new();
    let mut visited_nodes = 0usize;
    collect_executable_constants(source, &mut pending, &mut visited_nodes, limits)?;
    // A noncomputable declaration has no runtime binding, so code that depends on it is refused
    // as a constant outside the runtime catalogs (the pin: "failed to compile definition ...
    // because it depends on 'a', which is 'noncomputable'").
    let noncomputable =
        fln_elab::noncomputable::read(environment).map_err(|_| IngressError::UnsupportedNode {
            kind: "malformed noncomputable journal",
        })?;

    let maximum_functions = limits.fir.max_functions.saturating_sub(1);
    let mut scalar_constructors = Vec::new();
    let mut intrinsics = Vec::new();
    let mut functions = Vec::new();
    let mut scanned_lambdas = 0;
    loop {
        // A mutual closure group's peers live in the callable catalog, not
        // necessarily in the selected member's expression. They may introduce
        // otherwise invisible intrinsics or checked function dependencies.
        // Scan each newly prepared body exactly once, including peers created
        // while resolving a dependency, before deciding the worklist is empty.
        while let Some(lambda) = preparation.lambdas.get(scanned_lambdas) {
            if matches!(lambda.recursion, LambdaRecursion::MutualMember { .. }) {
                collect_executable_constants(
                    &lambda.lambda,
                    &mut pending,
                    &mut visited_nodes,
                    limits,
                )?;
            }
            scanned_lambdas += 1;
        }
        let Some(name) = pending.pop_first() else {
            break;
        };
        if !resolved.insert(name.clone()) || noncomputable.contains(&name) {
            continue;
        }
        if let Some(binding) = source_scalar_constructor_binding(environment, &name) {
            scalar_constructors
                .try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: 1,
                })?;
            scalar_constructors.push(binding);
            continue;
        }
        let intrinsic = match preparation
            .nat_primitive_intrinsic_binding(&name)
            .or_else(|| preparation.array_intrinsic_binding(&name))
            .or_else(|| preparation.st_intrinsic_binding(&name))
            .or_else(|| preparation.thunk_intrinsic_binding(&name))
            .or_else(|| preparation.task_intrinsic_binding(&name))
            .or_else(|| preparation.io_intrinsic_binding(&name))
            .or_else(|| preparation.fs_intrinsic_binding(&name))
            .or_else(|| preparation.float_intrinsic_binding(&name))
            .or_else(|| preparation.stdout_intrinsic_binding(&name))
            .or_else(|| preparation.string_push_intrinsic_binding(&name))
            .or_else(|| preparation.text_equality_intrinsic_binding(&name))
            .or_else(|| preparation.string_bootstrap_intrinsic_binding(&name))
            .or_else(|| preparation.string_bytes_intrinsic_binding(&name))
        {
            Some(binding) => Some(binding),
            None => {
                preparation.catalog_native_intrinsic_binding(&name, &mut visited_nodes, limits)?
            }
        };
        if let Some(binding) = intrinsic {
            if preparation.nat_primitive_intrinsic_alias(&binding, &intrinsics, &mut functions)?
                || preparation.array_intrinsic_alias(&binding, &mut intrinsics, &mut functions)?
                || preparation.string_bytes_intrinsic_alias(
                    &binding,
                    &intrinsics,
                    &mut functions,
                )?
            {
                continue;
            }
            intrinsics
                .try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: 1,
                })?;
            intrinsics.push(binding);
            continue;
        }
        let private_signature = match preparation.array_function_signature(&name)? {
            Some(signature) => Some(signature),
            None => match preparation.thunk_function_signature(&name)? {
                Some(signature) => Some(signature),
                None => match preparation.task_function_signature(&name)? {
                    Some(signature) => Some(signature),
                    None => preparation.partial_stage_signature(&name)?,
                },
            },
        };
        let mut signature = match private_signature {
            Some(signature) => signature,
            None => {
                let Some(definition) = preparation.catalog_definition(&name)? else {
                    continue;
                };
                let Some(signature) = preparation.signature(&definition, true)? else {
                    return Err(IngressError::UnsupportedCallableSignature { name });
                };
                signature
            }
        };
        signature.body = preparation.definition_body(&name, &signature.body)?;
        let observed = functions.len().saturating_add(1);
        if observed > maximum_functions {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ProgramTables,
                limit: maximum_functions,
                observed,
            });
        }
        functions
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: observed,
            })?;
        let parameter_ownership = borrowed_runtime_parameters(signature.parameters.len())?;
        collect_executable_constants(&signature.body, &mut pending, &mut visited_nodes, limits)?;
        functions.push(FunctionBinding {
            name,
            universe_arity: 0,
            parameters: signature.parameters,
            parameter_ownership,
            result: signature.result,
            result_ownership: signature.result_ownership,
            body: signature.body,
        });
    }
    Ok(ExecutableCatalog {
        scalar_constructors,
        intrinsics,
        functions,
    })
}

/// Look up whether `name` is one of the Bool constructors (`Bool.false`,
/// `Bool.true`) in the given environment, and if so return its
/// `ScalarConstructorBinding`. The match requires that the environment's
/// constructor metadata agrees with the seed declaration byte-for-byte.
///
/// This is the same predicate the bounded source compiler uses when deciding
/// whether a constructor reference can be lowered to a scalar value. Tooling
/// that wants to know "is this name a scalar constructor?" can call this
/// without running the full compiler ingress.
pub fn source_scalar_constructor_binding(
    environment: &Environment,
    name: &Name,
) -> Option<ScalarConstructorBinding> {
    let value = if name == &Name::from_components(["Bool", "false"]) {
        false
    } else if name == &Name::from_components(["Bool", "true"]) {
        true
    } else {
        return None;
    };
    let ConstantInfo::Ctor(actual) = environment.find(name)? else {
        return None;
    };
    let Declaration::Inductive(expected_block) = fln_elab::seed::bool_seed_declaration() else {
        return None;
    };
    let expected = expected_block
        .ctors
        .iter()
        .find(|constructor| &constructor.base.name == name)?;
    if actual != expected {
        return None;
    }
    Some(ScalarConstructorBinding {
        name: name.clone(),
        universe_arity: 0,
        value,
    })
}

#[cfg(test)]
fn executable_intrinsic_binding(
    environment: &Environment,
    name: &Name,
    visited_nodes: &mut usize,
    limits: IngressLimits,
) -> Result<Option<IntrinsicBinding>, IngressError> {
    executable_intrinsic_binding_cached(environment, name, visited_nodes, limits, &mut None)
}

fn executable_intrinsic_binding_cached(
    environment: &Environment,
    name: &Name,
    visited_nodes: &mut usize,
    limits: IngressLimits,
    externs: &mut Option<fln_elab::externs::ExternTable>,
) -> Result<Option<IntrinsicBinding>, IngressError> {
    let binding = if name == &Name::from_components(["Nat", "add"]) {
        source_intrinsics::nat_add_matches(environment, visited_nodes, limits)?
            .then(|| generated_source_intrinsic_binding(name))
            .flatten()
    } else if let Some(binding) = source_intrinsic_binding(environment, name) {
        Some(binding)
    } else if source_intrinsics::imported_string_internal_matches(
        environment,
        name,
        externs,
        visited_nodes,
        limits,
    )? || source_intrinsics::imported_string_append_matches(
        environment,
        name,
        externs,
        visited_nodes,
        limits,
    )? || source_intrinsics::imported_string_length_matches(
        environment,
        name,
        externs,
        visited_nodes,
        limits,
    )? {
        // Imported string models already require their explicit extern contracts.
        return Ok(generated_source_intrinsic_binding(name));
    } else {
        source_intrinsics::imported_nat_matches(environment, name, visited_nodes, limits)?
            .then(|| generated_source_intrinsic_binding(name))
            .flatten()
    };
    if binding.is_some() {
        source_intrinsics::check_selected_extern_attribute(
            environment,
            name,
            externs,
            visited_nodes,
            limits,
        )?;
    }
    Ok(binding)
}

fn source_intrinsic_binding(environment: &Environment, name: &Name) -> Option<IntrinsicBinding> {
    let info = environment.find(name)?;
    let expected = fln_elab::seed::source_intrinsic_seed_declaration(name)
        .or_else(|| fln_elab::seed::float_intrinsic_seed_declaration(name))?;
    let expected = match expected {
        Declaration::Axiom(value) => ConstantInfo::Axiom(value),
        Declaration::Defn(value) => ConstantInfo::Defn(value),
        _ => return None,
    };
    // A definition receives the intrinsic only when its entire checked body,
    // safety and telescope match the source seed. A familiar name is not enough.
    if info != &expected {
        return None;
    }
    if name == &Name::from_components(["Nat", "add"])
        && !fln_elab::seed::has_nat_add_seed_dependencies(environment)
    {
        return None;
    }
    let binding = generated_source_intrinsic_binding(name)?;
    // Native word operations cannot consume or produce the ordinary record
    // representation of an imported or user-defined same-named family.
    for value in binding
        .arguments
        .iter()
        .chain(std::iter::once(&binding.result))
    {
        let label = match value {
            ValueType::UInt32 => "UInt32",
            ValueType::UInt64 => "UInt64",
            _ => continue,
        };
        native_word_type(environment, label)?;
    }
    Some(binding)
}

fn generated_source_intrinsic_binding(name: &Name) -> Option<IntrinsicBinding> {
    let row_name = name.to_display_string();
    let (argument_types, result, type_family_anchor) = match row_name.as_str() {
        "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.gcd" | "Nat.land" | "Nat.lor"
        | "Nat.mod" | "Nat.pow" | "Nat.shiftLeft" | "Nat.shiftRight" | "Nat.xor" => (
            vec![ValueType::Nat, ValueType::Nat],
            ValueType::Nat,
            Some("Nat.add"),
        ),
        "Nat.log2" | "Nat.pred" => (vec![ValueType::Nat], ValueType::Nat, Some("Nat.pred")),
        "Nat.beq" | "Nat.ble" => (
            vec![ValueType::Nat, ValueType::Nat],
            ValueType::Bool,
            Some("Nat.beq"),
        ),
        "Nat.decLe" | "Nat.decLt" => (vec![ValueType::Nat, ValueType::Nat], ValueType::Bool, None),
        "String.append" | "String.Internal.append" => (
            vec![ValueType::String, ValueType::String],
            ValueType::String,
            None,
        ),
        "String.length" | "String.utf8ByteSize" | "String.Internal.length" => (
            vec![ValueType::String],
            ValueType::Nat,
            Some("String.length"),
        ),
        "String.decEq" | "String.Internal.isPrefixOf" => (
            vec![ValueType::String, ValueType::String],
            ValueType::Bool,
            None,
        ),
        _ => {
            let (family, operation) = row_name.split_once('.')?;
            let scalar = match family {
                "Float" => ValueType::Float,
                "Float32" => ValueType::Float32,
                "UInt32" => ValueType::UInt32,
                "UInt64" => ValueType::UInt64,
                _ => return None,
            };
            if let Some((arguments, result)) =
                source_intrinsics::float::scalar_math_signature(family, operation)
            {
                return generated_runtime_intrinsic_binding(name, arguments.to_vec(), result, None);
            }
            let floating = matches!(scalar, ValueType::Float | ValueType::Float32);
            match operation {
                "add" | "sub" | "mul" | "div" if floating => (vec![scalar, scalar], scalar, None),
                "neg" if floating => (vec![scalar], scalar, None),
                "beq" | "decLt" | "decLe" if floating => {
                    (vec![scalar, scalar], ValueType::Bool, None)
                }
                "toString" if floating => (vec![scalar], ValueType::String, None),
                "toBits" if floating => (
                    vec![scalar],
                    if scalar == ValueType::Float {
                        ValueType::UInt64
                    } else {
                        ValueType::UInt32
                    },
                    None,
                ),
                "ofBits" if floating => (
                    vec![if scalar == ValueType::Float {
                        ValueType::UInt64
                    } else {
                        ValueType::UInt32
                    }],
                    scalar,
                    None,
                ),
                "toUInt64" if floating => (vec![scalar], ValueType::UInt64, None),
                "toUInt32" if floating => (vec![scalar], ValueType::UInt32, None),
                "toFloat" => (vec![scalar], ValueType::Float, None),
                "toFloat32" => (vec![scalar], ValueType::Float32, None),
                "ofNat" if !floating => (vec![ValueType::Nat], scalar, None),
                "toNat" if !floating => (vec![scalar], ValueType::Nat, None),
                _ => return None,
            }
        }
    };
    generated_runtime_intrinsic_binding(name, argument_types, result, type_family_anchor)
}

/// Bind an already recognized runtime representation to the generated ABI row.
/// Recognition and proof erasure remain the caller's responsibility.
fn generated_runtime_intrinsic_binding(
    name: &Name,
    argument_types: Vec<ValueType>,
    result: ValueType,
    type_family_anchor: Option<&str>,
) -> Option<IntrinsicBinding> {
    use fln_vm::extern_row::{
        ArgumentOwnership as ContractArgumentOwnership, EffectClass as ContractEffectClass,
        Ownership as ContractOwnership, ResultOwnership as ContractResultOwnership,
    };

    let row_name = name.to_display_string();
    let arity = u32::try_from(argument_types.len()).ok()?;
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| row.name == row_name && row.levels == 0 && row.arity == arity)?;
    if matches!(
        row_name.as_str(),
        "Float.lt" | "Float.le" | "Float32.lt" | "Float32.le"
    ) && row.kind != "defn"
    {
        return None;
    }
    if let Some(anchor_name) = type_family_anchor {
        let type_anchor = fln_vm::extern_table_generated::EXTERN_ROWS
            .iter()
            .find(|candidate| candidate.name == anchor_name)?;
        if row.type_hash != type_anchor.type_hash {
            return None;
        }
    }
    if ContractEffectClass::parse(row.effect).ok()? != ContractEffectClass::Pure {
        return None;
    }
    let ownership = ContractOwnership::parse(row.ownership).ok()?;
    let argument_ownership = ownership
        .argument_ownership(argument_types.len())
        .ok()?
        .into_iter()
        .map(|argument| match argument {
            ContractArgumentOwnership::Borrowed => fln_comp::flbc::ArgumentOwnership::Borrowed,
            ContractArgumentOwnership::Owned => fln_comp::flbc::ArgumentOwnership::Owned,
            ContractArgumentOwnership::Unique => fln_comp::flbc::ArgumentOwnership::Unique,
            ContractArgumentOwnership::Scalar => fln_comp::flbc::ArgumentOwnership::Scalar,
        })
        .collect();
    let result_ownership = match ownership.result_ownership().ok()? {
        ContractResultOwnership::Owned => fln_comp::flbc::ResultOwnership::Owned,
        ContractResultOwnership::Borrowed => fln_comp::flbc::ResultOwnership::Borrowed,
        ContractResultOwnership::Scalar => fln_comp::flbc::ResultOwnership::Scalar,
        ContractResultOwnership::RawObject => fln_comp::flbc::ResultOwnership::RawObject,
    };

    Some(IntrinsicBinding {
        name: name.clone(),
        universe_arity: 0,
        row: row.id.to_owned(),
        arguments: argument_types,
        argument_ownership,
        result,
        result_ownership,
        effect: fln_comp::fir::EffectClass::Pure,
    })
}

/// Describe the definition currently being published when its full value is a
/// supported first-order runtime lambda. This lets the same compiler path
/// execute the function value itself and expose the checked successor snapshot.
fn executable_lambda(
    declaration: &Declaration,
    prepared: &Expr,
    preparation: &mut runtime::Preparation<'_>,
) -> Result<Option<LambdaBinding>, IngressError> {
    let Declaration::Defn(definition) = declaration else {
        return Ok(None);
    };
    // Projection lowering can expose an alias's actual function value. Bind
    // that prepared lambda using its checked declaration's interface. A
    // residual Const/App alias is still not a local closure: catalog eta alone
    // must not turn it into a zero-argument executable function.
    if !matches!(prepared.node(), fln_core::expr::ExprNode::Lam { .. }) {
        return Ok(None);
    }
    let Some(mut signature) = preparation.signature(definition, false)? else {
        return Ok(None);
    };
    if signature.parameters.is_empty() {
        return Ok(None);
    }
    preparation.refine_local_result(&mut signature, prepared)?;
    let parameter_ownership = borrowed_runtime_parameters(signature.parameters.len())?;
    Ok(Some(LambdaBinding {
        lambda: prepared.clone(),
        parameters: signature.parameters,
        parameter_ownership,
        result: signature.result,
        result_ownership: signature.result_ownership,
        recursion: LambdaRecursion::NonRecursive,
    }))
}

fn borrowed_runtime_parameters(
    arity: usize,
) -> Result<Vec<fln_comp::flbc::ArgumentOwnership>, IngressError> {
    let mut parameter_ownership = Vec::new();
    parameter_ownership
        .try_reserve_exact(arity)
        .map_err(|_| IngressError::AllocationFailure {
            resource: IngressResource::ProgramTables,
            requested: arity,
        })?;
    parameter_ownership.resize(arity, fln_comp::flbc::ArgumentOwnership::Borrowed);
    Ok(parameter_ownership)
}

struct ExecutableSignature {
    parameters: Vec<ValueType>,
    result: ValueType,
    result_ownership: CallableResultOwnership,
    body: Expr,
}

/// Bind one checked definition to the compiler's exact first-order runtime ABI.
///
/// Every real lambda binder must match its Pi binder structurally. A local
/// lambda may end its spine with a represented callback result: its strict body
/// runs when that prefix is applied, not when the returned callback is called.
/// Global definitions keep their existing flat ABI and eta-expansion policy.
/// K1 has already proved the declaration well typed, but this bridge still
/// requires exact runtime representations. The returned body has its real
/// top-level lambdas removed, as required by [`FunctionBinding`].
fn executable_signature(
    definition: &DefinitionVal,
    value_types: &ExecutableValueTypes,
    visited_nodes: &mut usize,
    limits: IngressLimits,
    eta_expand: bool,
) -> Result<Option<ExecutableSignature>, IngressError> {
    use fln_core::expr::ExprNode;

    if !definition.base.level_params.is_empty() {
        return Ok(None);
    }

    let mut declared_type = &definition.base.type_;
    let mut body = &definition.value;
    let mut parameters = Vec::new();
    loop {
        charge_catalog_node(visited_nodes, limits)?;
        match declared_type.node() {
            ExprNode::ForallE {
                binder_type,
                body: result_type,
                ..
            } => {
                let Some((parameter, _)) = executable_value_type(binder_type, value_types) else {
                    break;
                };
                charge_catalog_node(visited_nodes, limits)?;
                let ExprNode::Lam {
                    binder_type: value_binder_type,
                    body: value_body,
                    ..
                } = body.node()
                else {
                    // Remaining Π after zero or more real lambdas is still a
                    // first-order function (`fun ignored => copy`). Eta is
                    // sound only when the current body is closed; a body that
                    // already mentions peeled binders would need lifting.
                    // Local-closure execution must not eta: it binds the
                    // source lambda spine, whose binder count would then
                    // disagree with the expanded signature.
                    if !eta_expand
                        && !parameters.is_empty()
                        && matches!(
                            executable_value_type(declared_type, value_types),
                            Some((ValueType::Closure(_), _))
                        )
                    {
                        // This is a real stage boundary, not missing lambdas.
                        // FIR owns and returns the suffix closure. Do not move
                        // the strict prefix body beneath invented binders.
                        break;
                    }
                    if eta_expand {
                        return eta_expand_signature(
                            body,
                            declared_type,
                            parameters,
                            value_types,
                            visited_nodes,
                            limits,
                        );
                    }
                    return Ok(None);
                };
                if value_binder_type != binder_type {
                    return Ok(None);
                }
                let observed = parameters.len().saturating_add(1);
                if observed > limits.max_context_depth {
                    return Err(IngressError::ResourceLimit {
                        resource: IngressResource::ContextDepth,
                        limit: limits.max_context_depth,
                        observed,
                    });
                }
                parameters
                    .try_reserve(1)
                    .map_err(|_| IngressError::AllocationFailure {
                        resource: IngressResource::ProgramTables,
                        requested: observed,
                    })?;
                parameters.push(parameter);
                declared_type = result_type;
                body = value_body;
            }
            _ => break,
        }
    }

    let Some((result, result_ownership)) = executable_value_type(declared_type, value_types) else {
        return Ok(None);
    };
    Ok(Some(ExecutableSignature {
        parameters,
        result,
        result_ownership,
        body: body.clone(),
    }))
}

/// Compile `fun ignored => copy` as `fun ignored x => copy x` when the
/// remaining type is a first-order scalar telescope and `function` is already
/// that closed function value.
fn eta_expand_signature(
    function: &Expr,
    remaining_type: &Expr,
    mut parameters: Vec<ValueType>,
    value_types: &ExecutableValueTypes,
    visited_nodes: &mut usize,
    limits: IngressLimits,
) -> Result<Option<ExecutableSignature>, IngressError> {
    use fln_core::expr::ExprNode;

    let mut remaining = remaining_type;
    let mut extra = 0_usize;
    loop {
        charge_catalog_node(visited_nodes, limits)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = remaining.node()
        else {
            break;
        };
        if body.has_loose_bvars() {
            return Ok(None);
        }
        let Some((parameter, _)) = executable_value_type(binder_type, value_types) else {
            return Ok(None);
        };
        extra = extra.saturating_add(1);
        let observed = parameters.len().saturating_add(1);
        if observed > limits.max_context_depth {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ContextDepth,
                limit: limits.max_context_depth,
                observed,
            });
        }
        parameters
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: observed,
            })?;
        parameters.push(parameter);
        remaining = body;
    }
    if extra == 0 {
        return Ok(None);
    }
    let Some((result, result_ownership)) = executable_value_type(remaining, value_types) else {
        return Ok(None);
    };

    let extra_u32 = u32::try_from(extra).map_err(|_| IngressError::ResourceLimit {
        resource: IngressResource::ContextDepth,
        limit: limits.max_context_depth,
        observed: extra,
    })?;
    let mut eta = function
        .lift_loose(0, extra_u32)
        .map_err(|_| IngressError::ResourceLimit {
            resource: IngressResource::ContextDepth,
            limit: limits.max_context_depth,
            observed: extra,
        })?;
    for index in (0..extra).rev() {
        charge_catalog_node(visited_nodes, limits)?;
        let index = u32::try_from(index).map_err(|_| IngressError::ResourceLimit {
            resource: IngressResource::ContextDepth,
            limit: limits.max_context_depth,
            observed: extra,
        })?;
        let argument = Expr::bvar(index).map_err(|_| IngressError::ResourceLimit {
            resource: IngressResource::ContextDepth,
            limit: limits.max_context_depth,
            observed: extra,
        })?;
        eta = Expr::app(eta, argument);
    }
    Ok(Some(ExecutableSignature {
        parameters,
        result,
        result_ownership,
        body: eta,
    }))
}

fn executable_value_type(
    source: &Expr,
    value_types: &ExecutableValueTypes,
) -> Option<(ValueType, CallableResultOwnership)> {
    if let Some(value) = value_types.native.get(source) {
        Some(*value)
    } else if value_types.boxed.as_ref() == Some(source) {
        Some((ValueType::Abi, CallableResultOwnership::Erased))
    } else if source == &value_types.nat {
        Some((ValueType::Nat, CallableResultOwnership::OwnedOrScalar))
    } else if source == &value_types.string {
        Some((ValueType::String, CallableResultOwnership::Owned))
    } else if source == &value_types.bool_ {
        Some((ValueType::Bool, CallableResultOwnership::Scalar))
    } else if source == &value_types.float {
        Some((ValueType::Float, CallableResultOwnership::Owned))
    } else if source == &value_types.float32 {
        Some((ValueType::Float32, CallableResultOwnership::Owned))
    } else if value_types.uint32.as_ref() == Some(source) {
        Some((ValueType::UInt32, CallableResultOwnership::Scalar))
    } else if value_types.uint64.as_ref() == Some(source) {
        Some((ValueType::UInt64, CallableResultOwnership::Owned))
    } else if let Some(value) = value_types.closures.get(source) {
        Some((*value, CallableResultOwnership::Owned))
    } else if value_types.records.contains(source) {
        Some((ValueType::Constructor, CallableResultOwnership::Owned))
    } else {
        None
    }
}

fn charge_catalog_node(
    visited_nodes: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    let observed = visited_nodes.saturating_add(1);
    if observed > limits.max_nodes {
        return Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: limits.max_nodes,
            observed,
        });
    }
    *visited_nodes = observed;
    Ok(())
}

/// Find only constants in expression positions that compiler ingress evaluates.
/// Type annotations remain source metadata on the currently implemented path.
fn collect_executable_constants(
    source: &Expr,
    names: &mut BTreeSet<Name>,
    visited_nodes: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    use fln_core::expr::ExprNode;

    let mut pending = Vec::new();
    let mut visited = std::collections::HashSet::new();
    pending
        .try_reserve(1)
        .map_err(|_| IngressError::AllocationFailure {
            resource: IngressResource::PendingTasks,
            requested: 1,
        })?;
    pending.push(source);
    while let Some(expression) = pending.pop() {
        charge_catalog_node(visited_nodes, limits)?;
        // The borrowed root keeps every allocation alive for this walk. This
        // set is local, has no ordering role, and never enters an artifact.
        // Repeated pending edges still cost one inspection; only revisiting
        // their already-discovered descendants is avoided.
        let identity = expression.allocation_identity();
        if visited.contains(&identity) {
            continue;
        }
        visited
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: visited.len().saturating_add(1),
            })?;
        visited.insert(identity);
        match expression.node() {
            ExprNode::Const { name, .. } => {
                names.insert(name.clone());
            }
            ExprNode::App { f, a } => {
                pending
                    .try_reserve(2)
                    .map_err(|_| IngressError::AllocationFailure {
                        resource: IngressResource::PendingTasks,
                        requested: pending.len().saturating_add(2),
                    })?;
                pending.push(a);
                pending.push(f);
            }
            ExprNode::Lam { body, .. } | ExprNode::ForallE { body, .. } => {
                pending
                    .try_reserve(1)
                    .map_err(|_| IngressError::AllocationFailure {
                        resource: IngressResource::PendingTasks,
                        requested: pending.len().saturating_add(1),
                    })?;
                pending.push(body);
            }
            ExprNode::LetE { value, body, .. } => {
                pending
                    .try_reserve(2)
                    .map_err(|_| IngressError::AllocationFailure {
                        resource: IngressResource::PendingTasks,
                        requested: pending.len().saturating_add(2),
                    })?;
                pending.push(body);
                pending.push(value);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                pending
                    .try_reserve(1)
                    .map_err(|_| IngressError::AllocationFailure {
                        resource: IngressResource::PendingTasks,
                        requested: pending.len().saturating_add(1),
                    })?;
                pending.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod executable_dependency_tests;

/// Independent caller-supplied bounds for every bounded stage of one execution.
///
/// There is deliberately no `Default`: a kernel budget is calibrated to the
/// native stack on which the caller will run it, and an embeddable API cannot
/// infer that stack size honestly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EngineExecutionLimits {
    pub kernel: Budget,
    pub checker: CheckerExecutionLimits,
    pub declaration: DeclarationBudget,
    pub collisions: CollisionBudget,
    pub ingress: IngressLimits,
    /// Bounded last-use transfer, eager release, and independent validation.
    pub ownership: fln_comp::flbc::OwnershipLimits,
    pub flbc_codec: CodecLimits,
    pub vm: VmExecutionLimits,
    pub source_modules: SourceModuleLimits,
    /// Aggregate raw UTF-8 bytes retained per presented source command batch.
    /// Raw evaluation APIs keep their direct effects and do not use this cap.
    pub max_evaluation_output_bytes: usize,
}

impl EngineExecutionLimits {
    /// Use subsystem defaults around an explicitly calibrated kernel budget.
    pub fn new(kernel: Budget) -> Self {
        Self {
            kernel,
            checker: CheckerExecutionLimits::default(),
            declaration: DeclarationBudget::default(),
            collisions: CollisionBudget::default(),
            ingress: IngressLimits::default(),
            ownership: fln_comp::flbc::OwnershipLimits::default(),
            flbc_codec: CodecLimits::default(),
            vm: VmExecutionLimits::default(),
            source_modules: SourceModuleLimits::default(),
            max_evaluation_output_bytes: 16 * 1024 * 1024,
        }
    }

    /// The limits a front door applies to a user's own program.
    ///
    /// Identical to [`EngineExecutionLimits::new`] except for the VM, which
    /// takes [`VmExecutionLimits::user_program`]: no instruction ceiling and a
    /// frame ceiling sized for real recursion. `new` keeps the small probe
    /// budget that internal checks and tests rely on.
    pub fn for_user_program(kernel: Budget) -> Self {
        Self {
            vm: VmExecutionLimits::user_program(),
            ..Self::new(kernel)
        }
    }

    /// Calibrate execution limits to the specified thread stack size in bytes.
    pub fn for_stack_bytes(bytes: usize) -> Self {
        Self::new(Budget::for_stack_bytes(bytes))
    }

    /// The exact admission subset used before compiler ingress and Golem.
    pub fn admission(self) -> EngineAdmissionLimits {
        EngineAdmissionLimits {
            kernel: self.kernel,
            checker: self.checker,
            declaration: self.declaration,
            collisions: self.collisions,
            policy: VerificationPolicy::Release,
            high_risk_k1_steps: DEFAULT_HIGH_RISK_K1_STEPS,
        }
    }
}

/// Explicit planning bounds for a closed bounded-source import graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceModuleLimits {
    pub max_modules: usize,
    pub max_imports: usize,
    pub max_name_depth: usize,
    /// Maximum expression-node presentations while proving that declarations
    /// use only their own module or transitive imports.
    pub max_dependency_presentations: usize,
}

impl Default for SourceModuleLimits {
    fn default() -> Self {
        Self {
            max_modules: 4_096,
            max_imports: 65_536,
            max_name_depth: 256,
            max_dependency_presentations: 1_000_000,
        }
    }
}

/// The authoritative result of one atomic nonempty admission batch.
#[derive(Debug)]
pub struct DeclarationBatchAdmission {
    /// The immutable snapshot containing every published declaration.
    pub engine: Engine,
    /// The batch's original environment identity under the caller's options.
    pub base_logical_root: LogicalRoot,
    /// The final environment identity under the same options.
    pub result_logical_root: LogicalRoot,
    /// Every completed admission in input order, including root transitions.
    pub admissions: Vec<DeclarationAdmission>,
    /// A checked source instance to select only in the caller's current lexical
    /// scope. Its declaration and reducibility are in `engine`, but its local
    /// registration is never part of a persistent environment or module export.
    pub local_instance: Option<(Name, u32)>,
    /// Symmetry lemmas whose local registrations begin only after this whole
    /// checked source batch succeeds. Never serialized into module metadata.
    pub local_symm: Vec<fln_elab::symm::SymmLemma>,
    /// Extensionality lemmas whose local registrations begin only after this
    /// whole checked source batch succeeds. Never serialized into module metadata.
    pub local_ext: Vec<fln_elab::ext::ExtLemma>,
    /// Custom eliminators whose local registrations begin only after this whole
    /// checked source batch succeeds. Never serialized into module metadata.
    pub local_custom_eliminators: Vec<fln_elab::custom_eliminators::CustomEliminator>,
    /// Checked named simp entries selected only until the enclosing scope ends.
    pub local_named_simp: Vec<fln_elab::source::scope::simp::named::LocalRegistration>,
}

/// The authoritative outputs of one completed bounded engine run.
#[derive(Debug)]
pub struct DefinitionExecution {
    /// The immutable snapshot containing the newly published declaration.
    pub engine: Engine,
    /// The exact declaration admitted by K1 and then published.
    pub declaration: Declaration,
    /// The admitted type with safe aliases normalized by the same metered
    /// runtime preparation that produced the bytecode. Presentation uses this
    /// type, not the runtime object's tag, to distinguish Nat from Bool. The
    /// exact checked declaration above remains unchanged.
    pub runtime_type: Expr,
    /// Present only when the source command explicitly requested IO evaluation.
    /// The public projection validates the retained logical ST/EST result.
    io_result_types: Option<source_evaluation::IoResultTypes>,
    /// Set only by the opt-in source command adapter after executing a checked
    /// printer or a checked silent Unit action. Raw APIs never set this marker.
    evaluation_presentation: Option<EvaluationResultPresentation>,
    /// Isolated stdout/stderr text for an explicitly presented source evaluation.
    /// None keeps the raw API's ordinary native stream behavior.
    evaluation_output: Option<String>,
    /// The same capture's original bytes, including lean-presentation stderr and
    /// native diagnostics. None means this execution did not install a capture.
    io_stdout: Option<Vec<u8>>,
    /// The exact base-environment identity under the caller's options.
    pub base_logical_root: LogicalRoot,
    /// The exact successor-environment identity under the same options.
    pub result_logical_root: LogicalRoot,
    /// The canonical FLBC bytes decoded and executed by Golem.
    pub flbc_artifact: Vec<u8>,
    /// Golem's completed domain result.
    pub exit: VmExit,
    /// The independent checker observation that allowed the council to agree.
    pub checker: CheckerAgreement,
    /// Checked printer helpers and dictionaries admitted before an automatic
    /// `#eval` Repr fallback. Their successor belongs only to this execution;
    /// source commands and module replay retain the original predecessor.
    pub evaluation_auxiliaries: Vec<DeclarationAdmission>,
    /// Separate checked helper transitions, after the primary declaration.
    /// Empty for raw declaration execution; source APIs retain these receipts
    /// and the final engine only when the entire helper batch succeeds.
    pub local_functions: Vec<DeclarationAdmission>,
}

/// One bounded `#check` query or anonymous example validated by both checker seats.
///
/// The generated declaration is admitted only into a scratch successor.
/// Checked prerequisites can be retained privately for printing the query.
/// The command stream keeps the queried environment. Tactics can run their own bounded native
/// decisions during elaboration, but the query body itself is never compiled or executed.
#[derive(Debug)]
pub struct SourceCheck {
    /// The canonical parsed check command and its source-covered term.
    pub parsed: ParsedSourceCommand,
    /// The exact generated definition candidate reviewed by both checkers.
    pub declaration: Declaration,
    /// The inferred type K1 and the independent checker accepted for the term.
    pub checked_type: Expr,
    /// The unchanged queried-environment identity under the caller's options.
    pub environment_root: LogicalRoot,
    /// The independent checker observation that allowed the council to agree.
    pub checker: CheckerAgreement,
    /// The scope in force at the command (namespace, `open`s): its output names constants
    /// the way they resolve there, as the pin's delaborator does.
    pub scope: fln_elab::source::scope::SourceScope,
    /// The section variables the candidate is closed over, as positions in the scope's
    /// `variable` list, outermost first: `declaration`'s value and `checked_type` begin with
    /// one binder for each. The pin prints the term with these variables free.
    pub section_variables: Vec<usize>,
    /// The notations active at the command: the pin's delaborator prints an application of a
    /// notation's constant through the notation.
    pub notations: fln_parse::extensions::Notations,
    rendering_environment: Option<Box<Environment>>,
}

/// One completed definition-only source prefix followed by a terminal check.
///
/// A standalone check has no prefix. When present, the prefix successor is the
/// exact environment recorded by [`SourceCheck`]; the query's own scratch
/// successor is never exposed.
#[derive(Debug)]
pub struct TerminalSourceCheck {
    /// The completed definition prefix, absent for a standalone query.
    pub definition_prefix: Option<DefinitionBatchExecution>,
    /// Canonical dependency-first module order, empty for an import-free query.
    pub source_module_order: Vec<Name>,
    /// The terminal query checked against the prefix successor.
    pub check: SourceCheck,
}

/// One query or anonymous-check event in an ordered import-free source stream.
///
/// Definitions have no output row. Evaluation rows point into the retained
/// execution batch; checks and silent examples point into the scratch-only table.
#[derive(Debug)]
pub enum SourceCommandOutput {
    Evaluation {
        command_index: usize,
        execution_index: usize,
    },
    Check {
        command_index: usize,
        check_index: usize,
    },
    /// A checked example has no textual output, but its dependencies remain
    /// visible to the module-visibility validator until the batch is complete.
    Example {
        command_index: usize,
        check_index: usize,
    },
}

/// The completed result of an import-free mixed source command stream.
///
/// `execution_command_indices` maps every retained definition/evaluation
/// execution back to its original source command. Query candidates never enter
/// that batch or its final engine.
#[derive(Debug)]
pub struct SourceCommandBatchExecution {
    pub batch: DefinitionBatchExecution,
    /// Final source scope, including the module identity needed to present its
    /// private declarations by their source names. This grants no authority.
    pub scope: fln_elab::source::scope::SourceScope,
    pub command_count: usize,
    pub execution_command_indices: Vec<usize>,
    pub outputs: Vec<SourceCommandOutput>,
    pub checks: Vec<SourceCheck>,
    /// Commands run under `#guard_msgs`, in command order, at most one per command.
    pub guards: Vec<SourceGuard>,
    /// Warnings the pin would log, in command order, at most one per command.
    pub warnings: Vec<SourceWarning>,
    /// Raw tactic messages, captured in execution order (including backtracked branches).
    pub traces: Vec<SourceTraceMessage>,
    pub(crate) final_file_base: Environment,
}

/// Read-only messages and evaluation evidence from a completed source prefix.
///
/// This view deliberately exposes neither the successor engine nor its
/// environment. A caller may retain rendered messages, checked query candidates
/// and runtime observations; it cannot obtain a partially accepted module from
/// an unsuccessful source run. The private environment is used only for bounded
/// printing and constant metadata queries.
#[derive(Clone, Copy, Debug)]
pub struct SourceCommandObservation<'a> {
    pub command_count: usize,
    pub execution_command_indices: &'a [usize],
    pub evaluation_indices: &'a [usize],
    pub outputs: &'a [SourceCommandOutput],
    pub checks: &'a [SourceCheck],
    pub guards: &'a [SourceGuard],
    pub warnings: &'a [SourceWarning],
    pub traces: &'a [SourceTraceMessage],
    executions: &'a [DefinitionExecution],
    engine: &'a Engine,
    complete: bool,
}

impl SourceCommandBatchExecution {
    /// Borrow the completed batch's observation-only presentation surface.
    pub fn observation(&self) -> SourceCommandObservation<'_> {
        SourceCommandObservation {
            command_count: self.command_count,
            execution_command_indices: &self.execution_command_indices,
            evaluation_indices: &self.batch.source_evaluation_indices,
            outputs: &self.outputs,
            checks: &self.checks,
            guards: &self.guards,
            warnings: &self.warnings,
            traces: &self.traces,
            executions: &self.batch.executions,
            engine: &self.batch.engine,
            complete: true,
        }
    }

    /// Whether any unguarded Lean-door command error was recorded during continuation.
    pub fn has_command_errors(&self) -> bool {
        self.warnings
            .iter()
            .any(|warning| matches!(warning.severity, SourceSeverity::CommandError(_)))
    }

    /// Return the checked constants admitted by this file above its import base,
    /// in deterministic display-name order. Read-only inspection view; grants no
    /// authority.
    pub fn newly_admitted_constants(&self) -> Vec<ConstantInfo> {
        let mut constants: Vec<ConstantInfo> = self
            .batch
            .engine
            .environment()
            .constants()
            .filter(|(name, _)| !self.final_file_base.contains(name))
            .map(|(_, info)| info.clone())
            .collect();
        constants.sort_by(|a, b| {
            a.name()
                .to_display_string()
                .cmp(&b.name().to_display_string())
        });
        constants
    }

    /// Return the normalized native attribute tags introduced by this file above
    /// its import base. Read-only inspection view; grants no authority.
    pub fn newly_admitted_attributes(
        &self,
    ) -> std::collections::BTreeMap<Name, std::collections::BTreeSet<String>> {
        crate::source_check::modules::artifacts::extract_native_module_attributes(
            &self.final_file_base,
            self.batch.engine.environment(),
        )
    }
}

impl<'a> SourceCommandObservation<'a> {
    /// Whether the source command stream finished. This flag supplies no
    /// admission authority; the original typed result remains authoritative.
    pub fn is_complete(&self) -> bool {
        self.complete
    }

    /// Executed definitions and evaluations, without their successor engines.
    pub fn executions(&self) -> impl ExactSizeIterator<Item = SourceEvaluationObservation<'a>> {
        self.executions
            .iter()
            .map(SourceEvaluationObservation::from)
    }

    pub fn execution(&self, index: usize) -> Option<SourceEvaluationObservation<'a>> {
        self.executions
            .get(index)
            .map(SourceEvaluationObservation::from)
    }

    /// Only explicit evaluation commands, in source order.
    pub fn evaluations(&self) -> impl Iterator<Item = SourceEvaluationObservation<'a>> {
        self.evaluation_indices
            .iter()
            .filter_map(|index| self.execution(*index))
    }

    pub fn printer_for(&self, checked: &'a SourceCheck) -> pretty::Printer<'a> {
        let environment = checked
            .rendering_environment
            .as_deref()
            .unwrap_or_else(|| self.engine.environment());
        pretty::Printer::in_scope(environment, &checked.scope).with_notations(&checked.notations)
    }

    pub fn constant_type(&self, name: &Name) -> Option<&'a Expr> {
        self.engine
            .environment()
            .find(name)
            .map(|info| &info.constant_val().type_)
    }

    pub fn is_local_constant(&self, name: &Name) -> bool {
        match self.engine.imported_environment() {
            Some(imported) => !imported.contains(name),
            None => self.engine.imported_modules().is_empty(),
        }
    }

    /// Restrict presentation to commands preceding a failed guard or VM exit.
    /// No execution or elaboration is repeated, and no successor is published.
    pub fn before_command(self, end: usize) -> Self {
        let end = end.min(self.command_count);
        let executions = self
            .execution_command_indices
            .partition_point(|index| *index < end);
        let outputs = self
            .outputs
            .partition_point(|output| output.command_index() < end);
        let checks = self.outputs[..outputs]
            .iter()
            .filter(|output| {
                matches!(
                    output,
                    SourceCommandOutput::Check { .. } | SourceCommandOutput::Example { .. }
                )
            })
            .count();
        Self {
            command_count: end,
            execution_command_indices: &self.execution_command_indices[..executions],
            evaluation_indices: &self.evaluation_indices[..self
                .evaluation_indices
                .partition_point(|index| *index < executions)],
            outputs: &self.outputs[..outputs],
            checks: &self.checks[..checks.min(self.checks.len())],
            guards: &self.guards[..self
                .guards
                .partition_point(|guard| guard.command_index < end)],
            warnings: &self.warnings[..self
                .warnings
                .partition_point(|warning| warning.command_index < end)],
            traces: &self.traces[..self
                .traces
                .partition_point(|trace| trace.command_index < end)],
            executions: &self.executions[..executions.min(self.executions.len())],
            engine: self.engine,
            complete: self.complete && end == self.command_count,
        }
    }
}

impl SourceCommandOutput {
    pub fn command_index(&self) -> usize {
        match self {
            Self::Evaluation { command_index, .. }
            | Self::Check { command_index, .. }
            | Self::Example { command_index, .. } => *command_index,
        }
    }
}

/// A completed evaluation's presentation evidence, without its engine.
#[derive(Clone, Copy, Debug)]
pub struct SourceEvaluationObservation<'a> {
    execution: &'a DefinitionExecution,
}

impl<'a> From<&'a DefinitionExecution> for SourceEvaluationObservation<'a> {
    fn from(execution: &'a DefinitionExecution) -> Self {
        Self { execution }
    }
}

impl<'a> SourceEvaluationObservation<'a> {
    pub fn exit(&self) -> &'a VmExit {
        &self.execution.exit
    }

    pub fn runtime_type(&self) -> &'a Expr {
        &self.execution.runtime_type
    }

    pub fn constant(&self, name: &Name) -> Option<&'a ConstantInfo> {
        self.execution.engine.environment().find(name)
    }

    pub fn evaluation_output(&self) -> Option<&'a str> {
        self.execution.evaluation_output()
    }

    pub fn captured_stdout(&self) -> Option<&'a [u8]> {
        self.execution.captured_stdout()
    }

    pub fn evaluation_presentation(&self) -> Option<EvaluationResultPresentation> {
        self.execution.evaluation_presentation()
    }

    pub fn io_evaluation_outcome(
        &self,
    ) -> Result<Option<IoEvaluationOutcome>, IoEvaluationProjectionError> {
        self.execution.io_evaluation_outcome()
    }

    /// Render an already-computed Format in the checked evaluation world.
    /// This executes neither the action nor its printer again.
    pub fn render_format(
        &self,
        runtime_type: &Expr,
        exit: &VmExit,
        width: usize,
        limits: source_format::Limits,
    ) -> Result<String, source_format::Error> {
        source_format::render_vm(
            self.execution.engine.environment(),
            runtime_type,
            exit,
            width,
            limits,
        )
    }
}

pub use source_records::traces::SourceTraceMessage;

/// A warning a source command produced. The only one today is the pin's "declaration uses
/// `sorry`" (`warnIfUsesSorry`, `Lean/AddDecl.lean`): a command whose admitted declarations
/// mention `sorryAx`, while `warn.sorry` is true. `at` is the file offset the pin positions it
/// at (`fln_parse::command_scope::declaration_warning_offset`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceWarning {
    pub command_index: usize,
    pub at: fln_parse::BytePos,
    pub message: String,
    pub severity: SourceSeverity,
    /// Logged by a linter after the command ran, so after any output the command printed
    /// (`withLogging` runs the linters once the command's elaboration logged its messages).
    pub follows_output: bool,
}

/// The severity a [`SourceWarning`] is logged at. An error is logged only for a command
/// whose `#guard_msgs` checks errors: the command is then judged by its message, as at the
/// pin, instead of failing the batch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceSeverity {
    Warning,
    Error,
    /// An unguarded Lean-door command error logged while continuing through
    /// later commands of the entry module; carries the pin's diagnostic tag
    /// (`"error"`, `"error(lean.unknownIdentifier)"`, etc.).
    CommandError(&'static str),
}

/// The pin's message for `error`, when `guard` is the `#guard_msgs` of `command_index`,
/// checks errors, and expects one, and `error` is an elaboration refusal (not a resource
/// stop, an inconclusive or kernel answer, or an internal fault).
fn guarded_elaboration_error(
    guard: Option<&SourceGuard>,
    command_index: usize,
    error: &EngineExecutionError,
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Option<String> {
    if !guard_checks_expected_error(guard, command_index)
        || source_check::classify(error).0 != "elaboration"
    {
        return None;
    }
    match error {
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(error)) => {
            if let fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(Some(failure)),
            ) = error
                && let Some(message) = instance_synthesis_message(env, scope, failure, notations)
            {
                return Some(message);
            }
            if let fln_elab::NatDefinitionElabError::Inference(inference) = error
                && let Some(message) = inference.unknown_identifier_lean_message()
            {
                return Some(message);
            }
            if let fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InvalidFieldReceiver(refusal),
            ) = error
                && let Some(message) = field_receiver_message(env, scope, refusal, notations)
            {
                return Some(message);
            }
            if let fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InvalidFieldType(refusal),
            ) = error
                && let Some(message) = invalid_field_type_message(env, scope, refusal, notations)
            {
                return Some(message);
            }
            // `elabNativeDecideCore` and `diagnose` print the proposition on
            // separate indented lines (`Lean/Elab/Tactic/Decide.lean`).
            use fln_elab::NatDefinitionElabError::Inference;
            use fln_elab::source::SourceInferenceError::Tactic;
            use fln_elab::source::TacticError;
            let (tactic, verb, proposition) = match error {
                Inference(Tactic(TacticError::NativeDecideFalse {
                    tactic,
                    proposition,
                    ..
                })) => (tactic.to_display_string(), "evaluated", proposition),
                Inference(Tactic(TacticError::KernelDecideFalse { proposition, .. })) => {
                    ("decide".to_owned(), "proved", proposition)
                }
                _ => return Some(error.to_string()),
            };
            decision_false_message(env, scope, notations, &tactic, verb, proposition)
        }
        _ => None,
    }
}

fn decision_false_message(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    notations: Option<&fln_parse::extensions::Notations>,
    tactic: &str,
    verb: &str,
    proposition: &Expr,
) -> Option<String> {
    let proposition =
        pretty::goals::term_in_locals_with_notations(env, scope, &[], proposition, notations)
            .ok()?;
    Some(format!(
        "Tactic `{tactic}` {verb} that the proposition\n  {}\nis false",
        proposition.replace('\n', "\n  ")
    ))
}

/// The pin's `lean.synthInstanceFailed` message body (vendored
/// `Lean/Elab/Term/TermElabM.lean:1248-1261` and `Lean/Elab/BuiltinTerm.lean:229-248`).
fn instance_synthesis_message(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    failure: &fln_elab::source::InstanceSynthesisFailure,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Option<String> {
    if let Some(existing) = &failure.lean_message {
        return Some(existing.clone());
    }
    let locals = failure.locals.decls();
    let goal =
        pretty::goals::term_in_locals_with_notations(env, scope, locals, &failure.goal, notations)
            .ok()?;
    let mut message = format!(
        "failed to synthesize instance of type class\n  {}",
        goal.replace('\n', "\n  ")
    );
    if let Some((numeral, expected)) = &failure.numeral {
        let expected =
            pretty::goals::term_in_locals_with_notations(env, scope, locals, expected, notations)
                .ok()?;
        let digits = pretty::nat_decimal(numeral);
        message.push_str(&format!(
            "\nnumerals are polymorphic in Lean, but the numeral `{digits}` cannot be used in a \
             context where the expected type is\n  {}\ndue to the absence of the instance above",
            expected.replace('\n', "\n  ")
        ));
    }
    message.push_str(
        "\n\nHint: Type class instance resolution failures can be inspected with the \
         `set_option trace.Meta.synthInstance true` command.",
    );
    Some(message)
}

pub(crate) fn attach_lean_elaboration_diagnostics(
    error: &mut EngineExecutionError,
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
) {
    attach_lean_elaboration_diagnostics_with_notations(error, env, scope, None);
}

pub(crate) fn attach_lean_elaboration_diagnostics_with_notations(
    error: &mut EngineExecutionError,
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    notations: Option<&fln_parse::extensions::Notations>,
) {
    match error {
        EngineExecutionError::BatchCommand { error, .. } => {
            attach_lean_elaboration_diagnostics_with_notations(error, env, scope, notations);
        }
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(Some(failure)),
            ),
        )) if failure.lean_message.is_none() => {
            failure.lean_message = instance_synthesis_message(env, scope, failure, notations);
        }
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InvalidFieldType(refusal),
            ),
        )) if refusal.lean_message.is_none() => {
            refusal.lean_message = invalid_field_type_message(env, scope, refusal, notations);
        }
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::Tactic(
                    fln_elab::source::TacticError::KernelDecideFalse {
                        proposition,
                        lean_message,
                        ..
                    },
                ),
            ),
        )) if lean_message.is_none() => {
            *lean_message =
                decision_false_message(env, scope, notations, "decide", "proved", proposition);
        }
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::Tactic(
                    fln_elab::source::TacticError::NativeDecideFalse {
                        tactic,
                        proposition,
                        lean_message,
                        ..
                    },
                ),
            ),
        )) if lean_message.is_none() => {
            *lean_message = decision_false_message(
                env,
                scope,
                notations,
                &tactic.to_display_string(),
                "evaluated",
                proposition,
            );
        }
        _ => {}
    }
}

fn batch_command_error(
    index: usize,
    at: fln_parse::BytePos,
    mut error: EngineExecutionError,
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    notations: Option<&fln_parse::extensions::Notations>,
) -> EngineExecutionError {
    if let EngineExecutionError::Frontend(DefinitionFrontendError::Parse(parse)) = error {
        error = EngineExecutionError::Frontend(DefinitionFrontendError::Parse(
            parse.with_original_offset(at),
        ));
    }
    attach_lean_elaboration_diagnostics_with_notations(&mut error, env, scope, notations);
    EngineExecutionError::BatchCommand {
        index,
        error: Box::new(error),
        at: Some(at),
    }
}

/// The pin's refusal of a field-notation receiver (vendored
/// `Lean/Elab/App.lean:1786-1796`, `Lean/Message.lean:782-792`): the selected
/// function by name, the receiver's type head with ` ...` when that head takes
/// arguments, and the receiver inline when its display is one line of at most
/// thirty characters, otherwise indented on the next line. `None` when a part
/// cannot be printed as the pin prints it.
fn field_receiver_message(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    refusal: &fln_elab::source::FieldReceiverRefusal,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Option<String> {
    let locals = refusal.locals.decls();
    let mut printer = pretty::Printer::in_scope(env, scope);
    if let Some(notations) = notations {
        printer = printer.with_notations(notations);
    }
    let function = match refusal.function.node() {
        ExprNode::Const { name, .. } => printer.display_name(name),
        _ => pretty::goals::term_in_locals_with_notations(
            env,
            scope,
            locals,
            &refusal.function,
            notations,
        )
        .ok()?,
    };
    let takes_arguments = matches!(
        env.find(&refusal.base)?.constant_val().type_.node(),
        ExprNode::ForallE { .. }
    );
    let base = printer.display_name(&refusal.base);
    let dots = if takes_arguments { " ..." } else { "" };
    let receiver = pretty::goals::term_in_locals_with_notations(
        env,
        scope,
        locals,
        &refusal.receiver,
        notations,
    )
    .ok()?;
    let receiver = if receiver.chars().count() > 30 || receiver.contains('\n') {
        format!("\n  {}", receiver.replace('\n', "\n  "))
    } else {
        format!(" `{receiver}`")
    };
    Some(format!(
        "Invalid field notation: Function `{function}` does not have a usable parameter of \
         type `{base}{dots}` for which to substitute{receiver}\n\nNote: Such a parameter \
         must be explicit, or implicit with a unique name, to be used by field notation"
    ))
}

/// The pin's `lean.invalidField` diagnostic when a field-projection receiver's
/// type is not of the form `C ...` (`resolveLValAux`, vendored `Lean/Elab/App.lean`).
fn invalid_field_type_message(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    refusal: &fln_elab::source::InvalidFieldTypeRefusal,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Option<String> {
    if let Some(existing) = &refusal.lean_message {
        return Some(existing.clone());
    }
    let locals = refusal.locals.decls();
    let receiver = pretty::goals::term_in_locals_with_notations(
        env,
        scope,
        locals,
        &refusal.receiver,
        notations,
    )
    .ok()?;
    let receiver_type = pretty::goals::term_in_locals_with_notations(
        env,
        scope,
        locals,
        &refusal.receiver_type,
        notations,
    )
    .ok()?;
    let receiver_type = if receiver_type.chars().count() > 30 || receiver_type.contains('\n') {
        format!("\n  {}\n", receiver_type.replace('\n', "\n  "))
    } else {
        format!(" `{receiver_type}` ")
    };
    Some(format!(
        "Invalid field notation: Field projection operates on types of the form `C ...` where C \
         is a constant. The expression\n  {}\nhas type{receiver_type}which does not have the \
         necessary form.",
        receiver.replace('\n', "\n  "),
    ))
}

/// Whether a `#guard_msgs` docstring line is a warning this engine prints with the pin's text, so
/// the guard over it is judged rather than refused: "declaration uses `sorry`", the two
/// reducibility warnings of [`linters`] (`warn.classDefReducibility`, vendored
/// `Lean/Elab/MutualDef.lean:1246-1256`, and `addInstance`'s, `Lean/Meta/Instances.lean:281-289`),
/// the old `:=` forms' notes (`Lean/Elab/Structure.lean:341`, `Lean/Elab/Inductive.lean:88`),
/// `@[deprecated]`'s own two warnings (`Lean/Linter/Deprecated.lean:41-44`), and
/// `Linter.checkDeprecated`'s for a constant `environment` records as deprecated
/// ([`linters::deprecation_message`]). A deprecated option's warning has the same first line
/// and is not reproduced: its name is no deprecated constant. `addInstance`'s `@[expose]`
/// warning is not reproduced, and its text does not match here.
fn reproduced_warning(line: &str, environment: &Environment) -> bool {
    const CLASS_DEF_SEMIR: &str = "` of class type is semireducible. Most type class instances \
        should be instance-reducible, so consider marking this";
    const EXACT: [&str; 5] = [
        "warning: `inductive ... :=` has been deprecated in favor of `inductive ... where`",
        "warning: `structure ... :=` has been deprecated in favor of `structure ... where`.",
        "warning: `class ... :=` has been deprecated in favor of `class ... where`.",
        "warning: `[deprecated]` attribute should specify either a new name or a deprecation message",
        "warning: `[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
    ];
    let deprecated_constant = || {
        let Some((name, rest)) = line
            .strip_prefix("warning: `")
            .and_then(|rest| rest.split_once("` has been deprecated"))
        else {
            return false;
        };
        (rest.is_empty() || rest.starts_with(": "))
            && !name.contains(['«', '»', '`'])
            && fln_elab::deprecations::Deprecations::read(environment).is_ok_and(|entries| {
                entries
                    .get(&Name::from_components(name.split('.')))
                    .is_some()
            })
    };
    line == "warning: declaration uses `sorry`"
        || line == "warning: This simp argument is unused:"
        || line.starts_with("warning: missing doc string for ")
        || line.starts_with("warning: empty doc string for ")
        || EXACT.contains(&line)
        || deprecated_constant()
        || line
            .strip_prefix("warning: Definition `")
            .and_then(|rest| rest.strip_suffix(CLASS_DEF_SEMIR))
            .is_some()
}

/// `scope` with the command's engine as `native_decide`'s evaluator (`fln_elab::native`), for a
/// route that admits the axioms it adds before the declaration citing them. The evaluation reads
/// the options `set_option` set in this scope over the batch's, as an `#eval` does.
fn native_scope(
    scope: &fln_elab::source::scope::SourceScope,
    engine: &Engine,
    options: &KVMap,
    limits: EngineExecutionLimits,
    capture: Option<std::sync::Arc<std::sync::Mutex<source_execution::NativeCaptureBuffer>>>,
) -> fln_elab::source::scope::SourceScope {
    let mut merged = options.clone();
    for (name, value) in scope.options.entries() {
        merged.insert(name.clone(), value.clone());
    }
    let mut scope = scope.clone();
    scope.computability = engine.computability_provider();
    scope.native = Some(source_execution::CommandEvaluator::provider(
        engine, &merged, limits, capture,
    ));
    scope
}

fn flush_native_capture(
    capture: Option<&std::sync::Arc<std::sync::Mutex<source_execution::NativeCaptureBuffer>>>,
    evaluation_output_bytes: &mut usize,
    trace_messages: &mut Vec<SourceTraceMessage>,
    trace_bytes: &mut usize,
    command_index: usize,
    offset: fln_parse::BytePos,
    bypass_guard: bool,
) -> Result<(), EngineExecutionError> {
    let Some(capture) = capture else {
        return Ok(());
    };
    let (used_bytes, text, follows_output) = {
        let mut guard =
            capture
                .lock()
                .map_err(|_| EngineExecutionError::UnexpectedPublication {
                    detail: "native capture buffer mutex poisoned",
                })?;
        (
            guard.used_bytes,
            std::mem::take(&mut guard.text),
            guard.follows_output,
        )
    };
    *evaluation_output_bytes = used_bytes;
    source_records::traces::append_captured_info(
        trace_messages,
        trace_bytes,
        text,
        command_index,
        offset,
        bypass_guard,
        follows_output,
    )
}

/// Whether `guard` is the `#guard_msgs` of `command_index`, checks errors, and expects one.
fn guard_checks_expected_error(guard: Option<&SourceGuard>, command_index: usize) -> bool {
    use fln_parse::command_scope::guard_spec::{Action, Severity};
    guard.is_some_and(|guard| {
        guard.command_index == command_index
            && guard.spec.action(Severity::Error) == Action::Check
            && guard
                .expected
                .lines()
                .any(|line| line.trim_start().starts_with("error:"))
    })
}

/// The pin's `Linter.checkDeprecated` warnings for the uses a command's elaborations published
/// ([`linters::deprecation_message`], merged by
/// [`fln_elab::deprecations::UseSink::take`]), in the order they were logged, at the syntax each
/// use reports, offset by where the command's source starts. A use whose syntax has no position
/// is refused rather than placed by guessing.
fn deprecation_warnings(
    uses: Vec<fln_elab::deprecations::DeprecatedUse>,
    command_index: usize,
    offset: fln_parse::BytePos,
    environment: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    kernel: Budget,
) -> Result<Vec<SourceWarning>, EngineExecutionError> {
    let refusal = |feature| EngineExecutionError::BatchCommand {
        index: command_index,
        error: Box::new(EngineExecutionError::NotImplemented { feature }),
        at: Some(offset),
    };
    let mut warnings = Vec::new();
    for used in uses {
        let Some((at, _)) = used.span else {
            return Err(refusal(
                "a deprecation warning at syntax without a source position",
            ));
        };
        let Some(message) =
            linters::deprecation_message(environment, scope, &used.constant, kernel)
                .map_err(refusal)?
        else {
            continue;
        };
        warnings.push(SourceWarning {
            command_index,
            at: fln_parse::BytePos(offset.0 + at),
            message,
            severity: SourceSeverity::Warning,
            follows_output: false,
        });
    }
    Ok(warnings)
}

/// Per-declaration `declaration uses \`sorry\`` warnings matching Lean's `warnIfUsesSorry`
/// (`Lean/AddDecl.lean`) and `WF.mkUnfoldEq` (`Lean/Elab/PreDefinition/WF/Main.lean:88-89`,
/// `Main.lean:331-337`; bead `fln-sorry-warning-per-declaration-zzlc`).
///
/// Returns `(sorry_commands, warnings)` where `sorry_commands` records every command whose
/// admitted declarations mention `sorryAx` (used to suppress `linter.unusedVariables`, even when
/// `warn.sorry` is false).
fn sorry_warnings_for_declarations(
    declarations: &[(usize, &Declaration)],
    warning_sites: &BTreeMap<usize, (fln_parse::BytePos, &[u8], bool)>,
    lint_sites: &BTreeMap<(usize, usize), LintSite>,
    environment: &Environment,
    pin_world: bool,
) -> Result<(BTreeSet<usize>, Vec<SourceWarning>), EngineExecutionError> {
    use fln_core::name::LeafView;

    let mut by_command: BTreeMap<usize, Vec<&Declaration>> = BTreeMap::new();
    for &(command, declaration) in declarations {
        by_command.entry(command).or_default().push(declaration);
    }

    let name_depth = |name: &Name| -> usize {
        let mut depth = 0usize;
        let mut current = name.clone();
        while !current.is_anonymous() {
            depth += 1;
            current = current.parent();
        }
        depth
    };
    let ends_with = |name: &Name, suffix: &Name| {
        let (mut name, mut suffix) = (name.clone(), suffix.clone());
        while !suffix.is_anonymous() {
            if name.is_anonymous() || name.leaf_view() != suffix.leaf_view() {
                return false;
            }
            (name, suffix) = (name.parent(), suffix.parent());
        }
        true
    };
    let strip_aux_suffix = |name: &Name| -> Name {
        match name.leaf_view() {
            LeafView::Str("_sunfold" | "_unsafe_rec" | "_mutual" | "_unary" | "_f") => {
                name.parent()
            }
            _ => name.clone(),
        }
    };

    let mut reducibility_table = None;

    let mut sorry_commands = BTreeSet::new();
    let mut warnings = Vec::new();
    for (command, decls) in by_command {
        let site = warning_sites.get(&command).copied();
        let default_at = site.map(|(offset, source, _)| {
            fln_parse::BytePos(
                offset.0
                    + fln_parse::command_scope::declaration_warning_offset(source).unwrap_or(0),
            )
        });
        let warn = site.is_some_and(|(_, _, warn)| warn);

        let members: Vec<&LintSite> = lint_sites
            .range((command, 0)..=(command, usize::MAX))
            .map(|(_, entry)| entry)
            .collect();
        let is_mutual = members.len() > 1 || members.first().is_some_and(|m| m.3.is_some());
        let explicit_wf = members
            .iter()
            .any(|(_, syntax, _, _, _)| linters::has_explicit_wf_clause(syntax));
        let all_noncomputable = !members.is_empty()
            && members
                .iter()
                .all(|(_, syntax, _, _, _)| linters::has_noncomputable_modifier(syntax));

        let mut unsafe_rec_parents: BTreeSet<Name> = BTreeSet::new();
        let mut unsafe_rec_non_prop_with_sorry: Vec<Name> = Vec::new();
        let mut eq_def_parents: BTreeSet<Name> = BTreeSet::new();
        for decl in &decls {
            match decl {
                Declaration::Mutual(values) => {
                    for value in values {
                        if matches!(value.base.name.leaf_view(), LeafView::Str("_unsafe_rec")) {
                            let parent = value.base.name.parent();
                            unsafe_rec_parents.insert(parent.clone());
                            if !linters::type_is_proposition(&value.base.type_, environment)
                                && source_execution::uses_sorry(&Declaration::Defn(value.clone()))?
                            {
                                unsafe_rec_non_prop_with_sorry.push(parent);
                            }
                        }
                    }
                }
                Declaration::Thm(value)
                    if matches!(value.base.name.leaf_view(), LeafView::Str("eq_def")) =>
                {
                    eq_def_parents.insert(value.base.name.parent());
                }
                _ => {}
            }
        }

        let matching_member = |decl_name: &Name| -> Option<(&LintSite, usize)> {
            let base = strip_aux_suffix(decl_name);
            let mut best: Option<(&LintSite, usize, usize)> = None;
            for member in &members {
                if let Some((declared, ident_pos)) =
                    linters::declaration_id_name_and_offset(&member.1)
                    && ends_with(&base, &declared)
                {
                    let depth = name_depth(&declared);
                    if best.is_none_or(|(_, _, best_depth)| depth > best_depth) {
                        best = Some((member, ident_pos, depth));
                    }
                }
            }
            best.map(|(member, ident_pos, _)| (member, ident_pos))
        };

        let decl_warning_at = |decl_name: &Name| -> Option<fln_parse::BytePos> {
            if is_mutual && let Some((member, ident_pos)) = matching_member(decl_name) {
                return Some(fln_parse::BytePos(member.0.0 + ident_pos));
            }
            default_at
        };

        let command_start_at = || -> Option<fln_parse::BytePos> {
            if let Some(block) = members.first().and_then(|m| m.3) {
                return Some(block);
            }
            if let Some((member_offset, syntax, _, _, _)) = members.first() {
                return Some(fln_parse::BytePos(
                    member_offset.0 + linters::first_position(syntax).unwrap_or(0),
                ));
            }
            site.map(|(offset, _, _)| offset)
        };

        let mut pending_wf_eq_def: Vec<fln_parse::BytePos> = Vec::new();
        for decl in &decls {
            if !source_execution::uses_sorry(decl)? {
                continue;
            }
            sorry_commands.insert(command);
            if !warn {
                continue;
            }
            let at = match decl {
                Declaration::Defn(value) => decl_warning_at(&value.base.name),
                Declaration::Thm(value) => decl_warning_at(&value.base.name),
                Declaration::Opaque(value) => decl_warning_at(&value.base.name),
                Declaration::Axiom(value) => decl_warning_at(&value.base.name),
                Declaration::Mutual(values) => values
                    .first()
                    .and_then(|value| decl_warning_at(&value.base.name))
                    .or(default_at),
                Declaration::Inductive(_) | Declaration::Quotient(_) => default_at,
            };
            if let Some(at) = at {
                warnings.push(SourceWarning {
                    command_index: command,
                    at,
                    message: "declaration uses `sorry`".to_owned(),
                    severity: SourceSeverity::Warning,
                    follows_output: false,
                });
                // Lean's `addAndCompilePartialRec` admits `<f>._unsafe_rec` for every computable
                // non-theorem structurally recursive definition (direct `Nat.rec` as well as
                // `brecOn`; `Basic.lean:134-135, 283`). This engine admits `<f>._sunfold` for all
                // of them, but only emits `<f>._unsafe_rec` for course-of-values (`brecOn`) and
                // mutual blocks; when a computable `<f>._sunfold` uses `sorry` without an admitted
                // `<f>._unsafe_rec`, emit the matching `<f>._unsafe_rec` warning at `<f>`.
                if pin_world
                    && let Declaration::Defn(defn) = decl
                    && matches!(defn.base.name.leaf_view(), LeafView::Str("_sunfold"))
                    && !unsafe_rec_parents.contains(&defn.base.name.parent())
                    && !matching_member(&defn.base.name)
                        .is_some_and(|(member, _)| linters::has_noncomputable_modifier(&member.1))
                {
                    warnings.push(SourceWarning {
                        command_index: command,
                        at,
                        message: "declaration uses `sorry`".to_owned(),
                        severity: SourceSeverity::Warning,
                        follows_output: false,
                    });
                }
            }
            // Lean's `wfRecursion` eagerly adds `<f>.eq_def` via `WF.mkUnfoldEq` for every
            // non-Prop well-founded definition (`WF/Main.lean:88-89`), plus `WF.mkBinaryUnfoldEq`
            // for each non-Prop member projected from `_unary`/`_mutual` (`WF/Main.lean:90-94`),
            // after `<f>` and `<f>._unsafe_rec`. When `shouldUseWF`
            // (`termination_by`/`decreasing_by`) holds, it runs at the command's start ref
            // (`Main.lean:331-332`); otherwise under `withRef preDefs[0]!.ref` (`Main.lean:334`).
            if pin_world
                && let Declaration::Defn(defn) = decl
                && unused_variables::applies_well_founded_fixpoint(&defn.value)
                && !linters::type_is_proposition(&defn.base.type_, environment)
                && !eq_def_parents.contains(&defn.base.name)
            {
                let is_packed_wf = matches!(
                    defn.base.name.leaf_view(),
                    LeafView::Str("_unary" | "_mutual")
                );
                let is_wf_def = unsafe_rec_parents.contains(&defn.base.name)
                    || (is_packed_wf && (!unsafe_rec_parents.is_empty() || all_noncomputable))
                    || (all_noncomputable
                        && (explicit_wf
                            || reducibility_table
                                .get_or_insert_with(|| {
                                    fln_elab::reducibility::table(environment).ok()
                                })
                                .as_ref()
                                .is_some_and(|table| {
                                    table.get(&defn.base.name)
                                        == Some(fln_elab::reducibility::Reducibility::Irreducible)
                                })));
                if is_wf_def {
                    let eq_def_at = if explicit_wf {
                        command_start_at()
                    } else {
                        decl_warning_at(&defn.base.name)
                    };
                    if let Some(eq_def_at) = eq_def_at {
                        pending_wf_eq_def.push(eq_def_at);
                        if is_packed_wf {
                            for parent in &unsafe_rec_non_prop_with_sorry {
                                if !eq_def_parents.contains(parent) {
                                    pending_wf_eq_def.push(eq_def_at);
                                }
                            }
                        }
                    }
                }
            }
        }
        for eq_def_at in pending_wf_eq_def {
            warnings.push(SourceWarning {
                command_index: command,
                at: eq_def_at,
                message: "declaration uses `sorry`".to_owned(),
                severity: SourceSeverity::Warning,
                follows_output: false,
            });
        }
    }

    Ok((sorry_commands, warnings))
}

/// A declaration the linters read: its offset in the file, its syntax, the options in force,
/// and the offset of the `mutual` keyword of a block it is a member of.
type LintSite = (
    fln_parse::BytePos,
    fln_syntax::tree::Syntax,
    KVMap,
    Option<fln_parse::BytePos>,
    // Where the command's identifiers resolve, for telling its pattern variables from
    // constructors.
    fln_elab::source::scope::SourceScope,
);

/// Per-command state for `linter.unusedSimpArgs` (`fln-unused-simp-args-linter-fdk7`).
struct SimpArgLintSite<'a> {
    offset: fln_parse::BytePos,
    command_source: &'a [u8],
    options: KVMap,
    source_site: Option<fln_elab::source::scope::SourceSite>,
    sink: fln_elab::source::scope::simp::lint::SimpArgLintSink,
}

/// The pin's warnings while each declaration command's attributes apply and after, in command
/// order: in attribute order, the `instance` attributes of its members' own lists that find a
/// definition unmarked ([`linters::unmarked_instance_attributes`]) and a `@[deprecated]`'s own
/// warnings (`deprecatedAttr`'s `getParam`, vendored `Lean/Linter/Deprecated.lean:41-44`); then
/// its members' class-typed `def`s ([`linters::class_definition_reducibility`]), which the pin
/// checks once every member is elaborated, at a `mutual` block's keyword.
fn declaration_reducibility_warnings(
    lint_sites: &BTreeMap<(usize, usize), LintSite>,
    linted: &[(usize, &Declaration)],
    environment: &Environment,
) -> Vec<SourceWarning> {
    let mut registry: Option<Option<fln_elab::instances::InstanceRegistry>> = None;
    let warning = |command_index, at, message| SourceWarning {
        command_index,
        at,
        message,
        severity: SourceSeverity::Warning,
        follows_output: false,
    };
    let mut warnings = Vec::new();
    // The current command's class-typed definitions, which follow all its members' attributes.
    let mut classes = Vec::new();
    let mut current = None;
    for (&(command, _), (offset, syntax, options, block, _)) in lint_sites {
        if current != Some(command) {
            warnings.append(&mut classes);
            current = Some(command);
        }
        let Some((name, type_, _, _)) = linted_declaration(syntax, linted, command) else {
            continue;
        };
        let mut attributes: Vec<(usize, String)> = Vec::new();
        if matches!(environment.find(name), Some(ConstantInfo::Defn(_))) {
            attributes.extend(
                linters::unmarked_instance_attributes(syntax, options)
                    .into_iter()
                    .map(|at| (at, linters::unmarked_instance_message(name))),
            );
        }
        if let Ok(Some(deprecated)) = fln_elab::source::deprecated_registration(syntax) {
            attributes.extend(
                deprecated
                    .warnings()
                    .into_iter()
                    .map(|message| (deprecated.at, message.to_owned())),
            );
        }
        if let Ok(deprecated_args) = fln_elab::source::deprecated_arg_registrations(syntax) {
            for entry in deprecated_args {
                attributes.extend(
                    entry
                        .warnings()
                        .into_iter()
                        .map(|message| (entry.at, message.to_owned())),
                );
            }
        }
        // Stable: one attribute's own warnings keep their order.
        attributes.sort_by_key(|(at, _)| *at);
        for (at, message) in attributes {
            warnings.push(warning(command, fln_parse::BytePos(offset.0 + at), message));
        }
        let is_class = |class: &Name| {
            registry
                .get_or_insert_with(|| {
                    fln_elab::instances::InstanceRegistry::read(environment).ok()
                })
                .as_ref()
                .is_some_and(|registry| registry.is_class(class))
        };
        if let Some(lint) = linters::class_definition_reducibility(
            syntax,
            name,
            type_,
            environment,
            is_class,
            options,
        ) {
            classes.push(warning(
                command,
                block.unwrap_or(fln_parse::BytePos(offset.0 + lint.at)),
                lint.message,
            ));
        }
    }
    warnings.append(&mut classes);
    warnings
}

/// The admitted type and value `command` declares: the declaration named by its `declId`
/// (an `example` has one declaration), or `None` when that is not determined.
/// The declarations a command names, each with its type, as `getNewDecls` finds them (vendored
/// `Lean/Linter/Util.lean:68-76`): every admitted definition, theorem, opaque and axiom, and an
/// inductive block's types and constructors, not its recursors.
fn universe_linted(declaration: &Declaration) -> Vec<(&Name, &Expr)> {
    match declaration {
        Declaration::Axiom(value) => vec![(&value.base.name, &value.base.type_)],
        Declaration::Defn(value) => vec![(&value.base.name, &value.base.type_)],
        Declaration::Thm(value) => vec![(&value.base.name, &value.base.type_)],
        Declaration::Opaque(value) => vec![(&value.base.name, &value.base.type_)],
        Declaration::Mutual(values) => values
            .iter()
            .map(|value| (&value.base.name, &value.base.type_))
            .collect(),
        Declaration::Inductive(block) => block
            .types
            .iter()
            .map(|value| (&value.base.name, &value.base.type_))
            .chain(
                block
                    .ctors
                    .iter()
                    .map(|value| (&value.base.name, &value.base.type_)),
            )
            .collect(),
        Declaration::Quotient(_) => Vec::new(),
    }
}

fn linted_declaration<'a>(
    command: &fln_syntax::tree::Syntax,
    declarations: &[(usize, &'a Declaration)],
    command_index: usize,
) -> Option<(&'a Name, &'a Expr, &'a Expr, bool)> {
    let ends_with = |name: &Name, suffix: &Name| {
        let (mut name, mut suffix) = (name.clone(), suffix.clone());
        while !suffix.is_anonymous() {
            if name.is_anonymous() || name.leaf_view() != suffix.leaf_view() {
                return false;
            }
            (name, suffix) = (name.parent(), suffix.parent());
        }
        true
    };
    let fln_syntax::tree::Syntax::Node { args, .. } = command else {
        return None;
    };
    let fln_syntax::tree::Syntax::Node { args: parts, .. } = args.get(1)? else {
        return None;
    };
    let declared = parts.iter().find_map(|part| match part {
        fln_syntax::tree::Syntax::Node { kind, args, .. }
            if kind == &unused_variables::parser_kind(&["Command", "declId"]) =>
        {
            match args.first()? {
                fln_syntax::tree::Syntax::Ident { val, .. } => Some(val.clone()),
                _ => None,
            }
        }
        _ => None,
    });
    let mut own = declarations
        .iter()
        .filter(|(index, _)| *index == command_index)
        .filter_map(|(_, declaration)| match declaration {
            Declaration::Defn(value) => Some((
                &value.base,
                &value.value,
                value.hints == ReducibilityHints::Abbrev,
            )),
            Declaration::Thm(value) => Some((&value.base, &value.value, false)),
            _ => None,
        });
    let (base, value, abbreviation) = match declared {
        Some(declared) => own.find(|(base, _, _)| ends_with(&base.name, &declared))?,
        None => {
            let first = own.next()?;
            own.next().is_none().then_some(first)?
        }
    };
    Some((&base.name, &base.type_, value, abbreviation))
}

/// Whether a constant's type or value mentions `sorryAx`, the pin's `hasSorry`
/// (`Lean/Util/Sorry.lean`). A reference walk that cannot finish answers `true`, so a report
/// built on it never hides a `sorry` it could not rule out.
pub fn constant_uses_sorry(info: &ConstantInfo) -> bool {
    let sorry = Name::from_components(["sorryAx"]);
    let value = match info {
        ConstantInfo::Defn(value) => Some(&value.value),
        ConstantInfo::Thm(value) => Some(&value.value),
        ConstantInfo::Opaque(value) => Some(&value.value),
        _ => None,
    };
    let mut spent = 0;
    std::iter::once(&info.constant_val().type_)
        .chain(value)
        .any(|expr| {
            let mut references = BTreeSet::new();
            collect_constant_references(expr, &mut references, &mut spent, usize::MAX)
                .map_or(true, |()| references.contains(&sorry))
        })
}

/// `#guard_msgs` around one source command (bead `fln-guard-msgs-lls1`). The command ran as
/// written; a presentation judges its messages against `expected`, the pin's expected text,
/// instead of printing them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceGuard {
    pub command_index: usize,
    pub expected: String,
    /// Parsed comparison/filter policy, retained for the presentation that judges messages.
    pub spec: fln_parse::command_scope::guard_spec::GuardSpec,
}

/// A closed dependency graph followed by its selected entry command stream.
#[derive(Debug)]
pub struct SourceModuleCommandBatchExecution {
    /// Completed silent dependency definition/evaluation execution, absent for
    /// an entry with no executable dependency commands.
    pub dependency_prefix: Option<DefinitionBatchExecution>,
    /// Number of source commands in the flattened dependency prefix, including
    /// silent scratch checks that do not enter `dependency_prefix`.
    pub dependency_command_count: usize,
    /// Original flattened dependency command index for every retained prefix
    /// execution. This table includes gaps for scratch-only checks.
    pub dependency_execution_command_indices: Vec<usize>,
    /// Canonical dependency-first module order, including the entry last.
    pub source_module_order: Vec<Name>,
    /// The selected entry's ordered definition/evaluation/check result.
    pub entry: SourceCommandBatchExecution,
}

/// One exact source module in a caller-supplied closed import set.
///
/// `name` is resolver authority supplied by the caller. The source header must
/// agree by importing only other names present in the same closed set; the
/// engine never invents a missing predecessor environment.
#[derive(Debug, Clone, Copy)]
pub struct SourceModuleInput<'source> {
    pub name: &'source Name,
    pub source: &'source [u8],
}

/// The authoritative result of one atomic nonempty definition batch.
#[derive(Debug)]
pub struct DefinitionBatchExecution {
    /// The immutable snapshot containing every published definition.
    pub engine: Engine,
    /// The batch's original environment identity under the caller's options.
    pub base_logical_root: LogicalRoot,
    /// The final environment identity under the same options.
    pub result_logical_root: LogicalRoot,
    /// Completed definitions and evaluations in input order, each retaining
    /// its checked root transition. Pure and mapped IO printer evaluations
    /// keep private scratch successors as execution evidence; those successors
    /// are absent from `engine` and do not form part of the published command-
    /// stream chain. Silent Unit actions retain their ordinary IO transition.
    pub executions: Vec<DefinitionExecution>,
    /// Canonical dependency order for a closed source-module execution.
    /// Empty for declaration batches and legacy caller-ordered source batches.
    pub source_module_order: Vec<Name>,
    /// Strictly increasing execution indices for source `#eval` commands
    /// lowered through checked generated definitions. Empty for
    /// already-elaborated and definition-only batches.
    pub source_evaluation_indices: Vec<usize>,
    /// Checked admission-only declarations and checked predecessors of executed
    /// source commands. Includes generated structures, equations, and auxiliaries.
    pub source_admissions: Vec<SourceCommandAdmission>,
    /// Original source command index for each execution, including gaps for
    /// admission-only commands and scratch checks. Empty for raw declaration batches.
    pub source_execution_command_indices: Vec<usize>,
}

/// A source command's dual-checked admission or checked execution predecessors.
#[derive(Debug)]
pub struct SourceCommandAdmission {
    pub command_index: usize,
    pub admission: DeclarationBatchAdmission,
}

const SOURCE_RUN_EPOCH_ID: EpochId = EpochId::new(4_036_000);
const SOURCE_RUN_CGSE_POLICY_ID: CgsePolicyId = CgsePolicyId::new(1);
const SOURCE_RUN_TARGET_X86_64_LINUX_GNU_ID: TargetId = TargetId::new(1);
const SOURCE_RUN_DEBUG_PROFILE_ID: BuildProfileId = BuildProfileId::new(1);
const SOURCE_RUN_RELEASE_PROFILE_ID: BuildProfileId = BuildProfileId::new(2);
const SOURCE_RUN_TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";
const SOURCE_RUN_POLICY_TAG: &str = "fln.source-run.product-policy/1";

fn source_run_build_profile() -> (BuildProfileId, &'static str) {
    if cfg!(debug_assertions) {
        (SOURCE_RUN_DEBUG_PROFILE_ID, "debug")
    } else {
        (SOURCE_RUN_RELEASE_PROFILE_ID, "release")
    }
}

/// `mode` is the producing engine's: a frontier run (direct recursor code, bead
/// `franken_lean-z8j.1.6.6`) binds the frontier tag, which a Sound consumer refuses (D-18).
fn current_source_run_coordinates(
    mode: Mode,
) -> Result<StandardProductCoordinatesV1, SourceRunSidecarBuildError> {
    if !cfg!(all(
        target_arch = "x86_64",
        target_os = "linux",
        target_env = "gnu"
    )) {
        return Err(SourceRunSidecarBuildError::UnsupportedTarget {
            target: format!(
                "{}-{}-{}",
                std::env::consts::ARCH,
                std::env::consts::OS,
                std::env::consts::FAMILY
            ),
        });
    }
    Ok(StandardProductCoordinatesV1 {
        mode,
        epoch: SOURCE_RUN_EPOCH_ID,
        cgse_policy: SOURCE_RUN_CGSE_POLICY_ID,
        determinism: DeterminismClass::D1Canonicalized,
        target: SOURCE_RUN_TARGET_X86_64_LINUX_GNU_ID,
        build_profile: source_run_build_profile().0,
    })
}

fn material_bytes(tag: &str, write: impl FnOnce(&mut CanonWriter)) -> Vec<u8> {
    let mut writer = CanonWriter::new();
    writer.str(tag);
    write(&mut writer);
    writer.into_bytes()
}

fn source_material(sources: &[&[u8]]) -> Vec<u8> {
    material_bytes("fln.source-run.sources/1", |writer| {
        writer.u64(sources.len() as u64);
        for source in sources {
            writer.bytes(source);
        }
    })
}

fn suite_lock_material() -> Vec<u8> {
    material_bytes("fln.source-run.suite-lock/1", |writer| {
        writer.bytes(include_bytes!("../../../SUITE.lock"));
    })
}

fn options_material(options: &KVMap) -> Vec<u8> {
    material_bytes("fln.source-run.options/1", |writer| {
        writer.bytes(&options.to_canonical_bytes());
    })
}

fn empty_set_material(tag: &str) -> Vec<u8> {
    material_bytes(tag, |writer| writer.u64(0))
}

fn mode_material(mode: Mode) -> Vec<u8> {
    material_bytes("fln.source-run.mode/1", |writer| {
        writer.u8(mode.tag());
    })
}

fn epoch_material() -> Vec<u8> {
    material_bytes("fln.source-run.epoch/1", |writer| {
        writer.bytes(&SOURCE_RUN_EPOCH_ID.get().to_le_bytes());
        writer.str(OLEAN_PIN_TAG);
        writer.str(OLEAN_PIN_COMMIT);
    })
}

fn target_material() -> Vec<u8> {
    material_bytes("fln.source-run.target/1", |writer| {
        writer.bytes(&SOURCE_RUN_TARGET_X86_64_LINUX_GNU_ID.get().to_le_bytes());
        writer.str(SOURCE_RUN_TARGET_TRIPLE);
    })
}

fn build_profile_material() -> Vec<u8> {
    let (profile, name) = source_run_build_profile();
    material_bytes("fln.source-run.build-profile/1", |writer| {
        writer.bytes(&profile.get().to_le_bytes());
        writer.str(name);
    })
}

fn policy_material() -> Vec<u8> {
    material_bytes("fln.source-run.policy-epochs/1", |writer| {
        writer.str(SOURCE_RUN_POLICY_TAG);
        writer.bytes(&SOURCE_RUN_CGSE_POLICY_ID.get().to_le_bytes());
        writer.u16(fln_comp::flbc::FLBC_SCHEMA_VERSION);
        writer.u16(fln_comp::flbc::FLBC_WIRE_VERSION);
        writer.u16(fln_comp::flbc::OWNERSHIP_WITNESS_VERSION);
    })
}

fn semantic_input_material(completed: &DefinitionBatchExecution) -> Vec<u8> {
    material_bytes("fln.source-run.semantic-inputs/1", |writer| {
        writer.u64(completed.executions.len() as u64);
        writer.bytes(&completed.base_logical_root.0.0);
        writer.bytes(&completed.result_logical_root.0.0);
        for execution in &completed.executions {
            writer.bytes(&execution.base_logical_root.0.0);
            writer.bytes(&execution.result_logical_root.0.0);
            writer.bytes(&flbc_product_root(&execution.flbc_artifact).bytes());
        }
    })
}

fn source_run_material<'a>(
    sources: &[&[u8]],
    options: &KVMap,
    toolchain_image: &'a [u8],
    completed: &DefinitionBatchExecution,
) -> Vec<(ClosureComponent, std::borrow::Cow<'a, [u8]>)> {
    vec![
        (
            ClosureComponent::Sources,
            std::borrow::Cow::Owned(source_material(sources)),
        ),
        (
            ClosureComponent::Toolchain,
            std::borrow::Cow::Borrowed(toolchain_image),
        ),
        (
            ClosureComponent::SuiteLock,
            std::borrow::Cow::Owned(suite_lock_material()),
        ),
        (
            ClosureComponent::Options,
            std::borrow::Cow::Owned(options_material(options)),
        ),
        (
            ClosureComponent::Plugins,
            std::borrow::Cow::Owned(empty_set_material("fln.source-run.plugins/1")),
        ),
        (
            ClosureComponent::Mode,
            std::borrow::Cow::Owned(mode_material(completed.engine.mode())),
        ),
        (
            ClosureComponent::Epoch,
            std::borrow::Cow::Owned(epoch_material()),
        ),
        (
            ClosureComponent::Target,
            std::borrow::Cow::Owned(target_material()),
        ),
        (
            ClosureComponent::BuildProfile,
            std::borrow::Cow::Owned(build_profile_material()),
        ),
        (
            ClosureComponent::Features,
            std::borrow::Cow::Owned(empty_set_material("fln.source-run.features/1")),
        ),
        (
            ClosureComponent::PolicyEpochs,
            std::borrow::Cow::Owned(policy_material()),
        ),
        (
            ClosureComponent::SemanticInputs,
            std::borrow::Cow::Owned(semantic_input_material(completed)),
        ),
        (
            ClosureComponent::ReplayInputs,
            std::borrow::Cow::Owned(empty_set_material("fln.source-run.replay-inputs/1")),
        ),
    ]
}

/// Bind the bounded source runner's exact final FLBC bytes to its standard-profile
/// closure. The toolchain component is the caller-supplied current executable image;
/// this API makes no certified/reproducible claim and cannot construct that profile.
pub fn build_source_run_flbc_sidecar(
    sources: &[&[u8]],
    options: &KVMap,
    toolchain_image: &[u8],
    completed: &DefinitionBatchExecution,
) -> Result<FlbcProductSidecarV1, SourceRunSidecarBuildError> {
    let final_execution = completed
        .executions
        .last()
        .ok_or(SourceRunSidecarBuildError::EmptyExecutionBatch)?;
    let coordinates = current_source_run_coordinates(completed.engine.mode())?;
    let material = source_run_material(sources, options, toolchain_image, completed);
    let entries: Vec<_> = material
        .iter()
        .map(|(component, bytes)| ClosureMaterialV1 {
            component: *component,
            bytes: bytes.as_ref(),
        })
        .collect();
    FlbcProductSidecarV1::build_standard(coordinates, &entries, &final_execution.flbc_artifact)
        .map_err(SourceRunSidecarBuildError::Closure)
}

/// Bind an explicit import program's final entry execution to every source
/// module and admitted artifact part that produced it. Module executions keep
/// their own roots: sibling import worlds are never flattened into a fictitious
/// batch. Imported metadata and private declarations are bound by the original
/// artifact bytes as well as the checked logical roots. This is the same
/// standard product binding as [`build_source_run_flbc_sidecar`], not a
/// certificate of source reproducibility or permission to execute the Reference.
/// The caller must supply the complete artifact inventory used for admission;
/// the public execution report cannot reconstruct omitted import bytes. The
/// CLI supplies its resolver's entire retained closure, including companions.
pub fn build_source_program_flbc_sidecar(
    sources: &[SourceModuleInput<'_>],
    imports: &[OleanModuleInput<'_>],
    options: &KVMap,
    toolchain_image: &[u8],
    completed: &source_check::modules::execution::SourceProgramExecution,
) -> Result<FlbcProductSidecarV1, SourceRunSidecarBuildError> {
    let entry = completed
        .modules
        .last()
        .ok_or(SourceRunSidecarBuildError::EmptyExecutionBatch)?;
    let final_execution = entry
        .commands
        .batch
        .executions
        .last()
        .ok_or(SourceRunSidecarBuildError::EmptyExecutionBatch)?;
    let mismatch = |reason| SourceRunSidecarBuildError::SourceProgramInputs { reason };
    let mut by_name = BTreeMap::new();
    for source in sources {
        if by_name.insert(source.name, source.source).is_some() {
            return Err(mismatch("duplicate source module"));
        }
    }
    if by_name.len() != completed.modules.len() {
        return Err(mismatch(
            "source modules do not cover the completed program",
        ));
    }
    let mut ordered_sources = Vec::new();
    for module in &completed.modules {
        let source = by_name
            .remove(&module.module)
            .ok_or_else(|| mismatch("completed module has no unique source input"))?;
        if module.commands.batch.engine.mode() != entry.commands.batch.engine.mode() {
            return Err(mismatch("module modes disagree"));
        }
        ordered_sources.push((module, source));
    }
    let mut ordered_imports = BTreeMap::new();
    for import in imports {
        if ordered_imports.insert(import.name, import).is_some() {
            return Err(mismatch("duplicate imported artifact module"));
        }
    }
    let source_bytes = material_bytes("fln.source-program.sources/1", |writer| {
        writer.u64(ordered_sources.len() as u64);
        for (module, source) in &ordered_sources {
            writer.bytes(&module.module.to_canonical_bytes());
            writer.bytes(source);
        }
    });
    let semantic_bytes = material_bytes("fln.source-program.semantic-inputs/1", |writer| {
        writer.u64(ordered_sources.len() as u64);
        for (module, _) in &ordered_sources {
            writer.bytes(&module.module.to_canonical_bytes());
            writer.bytes(&semantic_input_material(&module.commands.batch));
            writer.u64(module.commands.checks.len() as u64);
            for check in &module.commands.checks {
                writer.bytes(&check.environment_root.0.0);
            }
        }
        writer.u64(ordered_imports.len() as u64);
        for (name, import) in &ordered_imports {
            writer.bytes(&name.to_canonical_bytes());
            for part in [
                Some(import.artifact),
                import.server_artifact,
                import.private_artifact,
            ] {
                writer.u8(u8::from(part.is_some()));
                if let Some(bytes) = part {
                    writer.u64(bytes.len() as u64);
                    // Hash in place: a large Init closure must not be copied
                    // merely to build its bounded standard-profile sidecar.
                    writer.bytes(
                        &fln_hash::domain::hash(
                            fln_hash::domain::Domain::ArtifactClosureComponent,
                            bytes,
                        )
                        .0,
                    );
                }
            }
        }
    });
    let coordinates = current_source_run_coordinates(entry.commands.batch.engine.mode())?;
    let mut material = source_run_material(&[], options, toolchain_image, &entry.commands.batch);
    for (component, bytes) in &mut material {
        match component {
            ClosureComponent::Sources => {
                *bytes = std::borrow::Cow::Borrowed(source_bytes.as_slice());
            }
            ClosureComponent::SemanticInputs => {
                *bytes = std::borrow::Cow::Borrowed(semantic_bytes.as_slice());
            }
            _ => {}
        }
    }
    let entries: Vec<_> = material
        .iter()
        .map(|(component, bytes)| ClosureMaterialV1 {
            component: *component,
            bytes: bytes.as_ref(),
        })
        .collect();
    FlbcProductSidecarV1::build_standard(coordinates, &entries, &final_execution.flbc_artifact)
        .map_err(SourceRunSidecarBuildError::Closure)
}

/// Validate a sidecar against exact FLBC bytes and every current source-run component
/// the consumer can independently rederive. Source bytes and elaborated logical roots
/// are intentionally not reconstructed from executable output; v1 is a standard
/// binding, not a certified source-reproducibility proof.
pub fn verify_source_run_flbc_sidecar(
    sidecar_bytes: &[u8],
    flbc_product: &[u8],
    toolchain_image: &[u8],
) -> Result<FlbcProductSidecarV1, SourceRunSidecarVerificationError> {
    let sidecar = decode_flbc_product_sidecar(sidecar_bytes)
        .map_err(SourceRunSidecarVerificationError::Codec)?;
    // The consumer is Sound: a frontier-bound sidecar is refused here (D-18).
    let expected = current_source_run_coordinates(Mode::Sound).map_err(|error| match error {
        SourceRunSidecarBuildError::UnsupportedTarget { target } => {
            SourceRunSidecarVerificationError::UnsupportedTarget { target }
        }
        SourceRunSidecarBuildError::EmptyExecutionBatch
        | SourceRunSidecarBuildError::SourceProgramInputs { .. }
        | SourceRunSidecarBuildError::Closure(_) => {
            unreachable!("coordinate derivation cannot inspect an execution closure")
        }
    })?;
    sidecar
        .verify_coordinates(expected)
        .map_err(SourceRunSidecarVerificationError::Binding)?;
    sidecar
        .verify_product(flbc_product, Mode::Sound)
        .map_err(SourceRunSidecarVerificationError::Binding)?;
    sidecar
        .verify_component_material(ClosureComponent::Toolchain, toolchain_image)
        .map_err(SourceRunSidecarVerificationError::Binding)?;
    let options = KVMap::new();
    for (component, material) in [
        (ClosureComponent::SuiteLock, suite_lock_material()),
        (ClosureComponent::Options, options_material(&options)),
        (
            ClosureComponent::Plugins,
            empty_set_material("fln.source-run.plugins/1"),
        ),
        (ClosureComponent::Mode, mode_material(Mode::Sound)),
        (ClosureComponent::Epoch, epoch_material()),
        (ClosureComponent::Target, target_material()),
        (ClosureComponent::BuildProfile, build_profile_material()),
        (
            ClosureComponent::Features,
            empty_set_material("fln.source-run.features/1"),
        ),
        (ClosureComponent::PolicyEpochs, policy_material()),
        (
            ClosureComponent::ReplayInputs,
            empty_set_material("fln.source-run.replay-inputs/1"),
        ),
    ] {
        sidecar
            .verify_component_material(component, &material)
            .map_err(SourceRunSidecarVerificationError::Binding)?;
    }
    Ok(sidecar)
}

/// A refusal before Golem execution. Inference failures retain typed causes,
/// including complete kernel nonanswers from speculative assignment checks.
#[derive(Debug, Clone, PartialEq)]
pub enum EngineExecutionError {
    EmptyBatch,
    SourceModuleLimit {
        observed: usize,
        limit: usize,
    },
    SourceImportLimit {
        observed: usize,
        limit: usize,
    },
    SourceModuleNameLimit {
        module: Name,
        observed: usize,
        limit: usize,
    },
    InvalidSourceModuleName {
        module: Name,
    },
    ImportsRequireResolver {
        imports: Vec<Name>,
    },
    DuplicateSourceModule {
        module: Name,
    },
    MissingSourceEntry {
        module: Name,
    },
    EmptySourceEntry {
        module: Name,
    },
    MissingSourceImports {
        module: Name,
        imports: Vec<Name>,
    },
    UnreachableSourceModules {
        entry: Name,
        modules: Vec<Name>,
    },
    SourceModuleCycle {
        modules: Vec<Name>,
    },
    SourceDependencyPresentationLimit {
        observed: usize,
        limit: usize,
    },
    SourceModuleVisibility {
        module: Name,
        declaration: Name,
        referenced: Name,
        owner: Name,
    },
    AllocationFailure {
        resource: &'static str,
        requested: usize,
    },
    BatchCommand {
        index: usize,
        error: Box<EngineExecutionError>,
        /// Byte offset (file coordinates) of the command that failed, when the
        /// caller knew it. Locates an elaboration or kernel refusal — which carry
        /// no source position of their own — to the command's line; a parse
        /// refusal keeps its own token-precise offset in preference.
        at: Option<fln_parse::BytePos>,
    },
    StandaloneCheckRequired,
    TerminalCheckRequired,
    /// A source feature the pin implements and this engine does not: a non-answer, never a
    /// verdict on the source (FL-INV-07).
    NotImplemented {
        feature: &'static str,
    },
    /// `#eval` of an expression that depends on `sorryAx`, which the pin refuses before running it
    /// (`addAndCompileExprForEval`, vendored `Lean/Elab/BuiltinEvalCommand.lean:104-113`).
    EvaluationDependsOnSorry,
    /// Logical admission succeeded, but the source function's runtime signature
    /// needs a compiler marker absent from this module's admitted import world.
    MissingCompilerConstant {
        name: Name,
    },
    /// A `namespace`/`section`/`end`/`open` command the scope stack refused (an
    /// unmatched `end`, an unknown namespace), in the pin's words where it has them.
    ScopeTransition {
        message: String,
    },
    /// Bounded lexical or metadata work stopped before the command completed.
    SourceScopeLimit {
        resource: &'static str,
        limit: usize,
    },
    TerminalCheckDefinitionPrefix {
        index: usize,
    },
    TerminalCheckModuleDefinitionPrefix {
        module: Name,
        index: usize,
    },
    Frontend(NatDefinitionFrontendError),
    /// Source-check adapters retain the full typed macro error. Execution
    /// adapters preserve its classification and diagnostic in this cloneable
    /// error envelope instead of turning a capability/resource stop into rejection.
    ImportedMacro {
        message: String,
        disposition: (&'static str, bool, u8),
    },
    KernelRejected {
        class: RejectClass,
        message: String,
    },
    /// A council seat disagreed with the kernel's acceptance.
    CouncilHalted {
        summary: String,
    },
    /// Every objecting seat was silent or ran out: nothing was learned about the
    /// declaration (FL-INV-07), and it was not published.
    CouncilNoAnswer {
        summary: String,
    },
    CheckerBridge {
        detail: String,
    },
    DuplicateName {
        name: Name,
    },
    UnsupportedDeclaration {
        kind: &'static str,
    },
    UnexpectedPublication {
        detail: &'static str,
    },
    Ingress(IngressError),
    Lowering(LoweringError),
    Codec(CodecError),
}

/// Disposition-relevant category of an elaborator eliminator-tag failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EliminatorTagErrorKind {
    UnsupportedEliminator,
    Limit,
    Malformed,
    Execution,
}

impl EngineExecutionError {
    /// Classification of a frontend eliminator-tag elaboration error, if any,
    /// without requiring downstream CLI crates to depend directly on `fln-elab`.
    pub fn eliminator_tag_error_kind(&self) -> Option<EliminatorTagErrorKind> {
        match self {
            Self::BatchCommand { error, .. } => error.eliminator_tag_error_kind(),
            Self::Frontend(NatDefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::EliminatorTags(error),
                ),
            )) => Some(match error {
                fln_elab::eliminator_tags::EliminatorTagError::UnsupportedEliminator(_) => {
                    EliminatorTagErrorKind::UnsupportedEliminator
                }
                fln_elab::eliminator_tags::EliminatorTagError::Limit => {
                    EliminatorTagErrorKind::Limit
                }
                fln_elab::eliminator_tags::EliminatorTagError::Malformed => {
                    EliminatorTagErrorKind::Malformed
                }
                _ => EliminatorTagErrorKind::Execution,
            }),
            _ => None,
        }
    }

    /// The primary source byte offset this failure points at, or `None`.
    ///
    /// A frontend refusal delegates to [`NatDefinitionFrontendError::primary_offset`]
    /// for a token-precise byte in the original source file. A per-command failure
    /// retains that inner position or falls back to the command's known start.
    /// Errors with neither a token position nor a source-command start return `None`.
    pub fn primary_source_offset(&self) -> Option<fln_parse::BytePos> {
        match self {
            // Prefer the inner error's own token-precise offset (a parse refusal
            // has one) and fall back to the command-level offset the loop
            // attached — the only position an elaboration or kernel refusal can
            // offer.
            Self::BatchCommand { error, at, .. } => error.primary_source_offset().or(*at),
            Self::Frontend(error) => error.primary_offset(),
            _ => None,
        }
    }

    /// The pin's named diagnostic header (`error(<name>)`) and delaborated body
    /// when a frontend elaboration refusal carries a rendered Lean message.
    pub fn lean_diagnostic(&self) -> Option<(&'static str, &str)> {
        match self {
            Self::BatchCommand { error, .. } => error.lean_diagnostic(),
            Self::Frontend(NatDefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(Some(
                        failure,
                    )),
                ),
            )) => failure
                .lean_message
                .as_deref()
                .map(|msg| ("error(lean.synthInstanceFailed)", msg)),
            Self::Frontend(NatDefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::InvalidFieldType(refusal),
                ),
            )) => refusal
                .lean_message
                .as_deref()
                .map(|msg| ("error(lean.invalidField)", msg)),
            Self::Frontend(NatDefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::Tactic(
                        fln_elab::source::TacticError::KernelDecideFalse { lean_message, .. }
                        | fln_elab::source::TacticError::NativeDecideFalse { lean_message, .. },
                    ),
                ),
            )) => lean_message.as_deref().map(|message| ("error", message)),
            _ => None,
        }
    }

    /// A frontend diagnostic's file byte position, Lean severity tag and body.
    ///
    /// `command_start` is the original file offset of the command slice. Parse
    /// refusals have already been rebased into that file; elaborator positions
    /// are relative to the slice. When the error carries no token position,
    /// the known command start is retained instead of guessing at an occurrence
    /// of a name in the source. This is presentation only: callers must retain
    /// the typed error's disposition, including capability and resource stops.
    pub fn lean_source_diagnostic(
        &self,
        command_start: fln_parse::BytePos,
    ) -> Option<(fln_parse::BytePos, &'static str, String)> {
        let frontend = match self {
            Self::BatchCommand { error, at, .. } => {
                return error.lean_source_diagnostic(at.unwrap_or(command_start));
            }
            Self::Frontend(frontend) => frontend,
            _ => return None,
        };
        let at = match frontend {
            NatDefinitionFrontendError::Parse(error) => error.primary_offset(),
            NatDefinitionFrontendError::Elaborate(_) => frontend
                .primary_offset()
                .and_then(|relative| command_start.0.checked_add(relative.0))
                .map(fln_parse::BytePos),
        }
        .unwrap_or(command_start);
        if let Some((tag, message)) = self.lean_diagnostic() {
            return Some((at, tag, message.to_owned()));
        }
        let (tag, message) = match frontend {
            NatDefinitionFrontendError::Elaborate(error) => match error {
                fln_elab::NatDefinitionElabError::Inference(inference)
                    if inference.unknown_identifier_lean_message().is_some() =>
                {
                    (
                        "error(lean.unknownIdentifier)",
                        inference
                            .unknown_identifier_lean_message()
                            .expect("checked unknown identifier message"),
                    )
                }
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::Tactic(
                        fln_elab::source::TacticError::NoGoals { .. },
                    ),
                ) => ("error", "No goals to be solved".to_owned()),
                _ => ("error", error.to_string()),
            },
            NatDefinitionFrontendError::Parse(error) => ("error", error.to_string()),
        };
        Some((at, tag, message))
    }

    /// Convert an exit-1 Lean-door command rejection into `(at, tag, message)`
    /// for multi-command error continuation. Nonanswers (exit 3/4/5) and errors
    /// without a positioned Lean diagnostic return `None` so callers always stop
    /// and preserve their exact typed disposition (FL-INV-07).
    pub fn lean_command_diagnostic(
        &self,
        source: &[u8],
        fallback_start: fln_parse::BytePos,
    ) -> Option<(fln_parse::BytePos, &'static str, String)> {
        let (class, _, exit) = source_check::classify(self);
        if exit != 1 {
            return None;
        }
        let mut unwrapped = self;
        let mut cmd_start = fallback_start.0;
        while let Self::BatchCommand { error, at, .. } = unwrapped {
            if let Some(at) = at {
                cmd_start = at.0;
            }
            unwrapped = error;
        }
        if let Self::ScopeTransition { message } = unwrapped {
            return Some(lean_scope_diagnostic(
                source,
                fln_parse::BytePos(cmd_start),
                message,
            ));
        }
        if matches!(unwrapped, Self::EvaluationDependsOnSorry) {
            return Some((
                fln_parse::BytePos(cmd_start),
                "error",
                unwrapped.to_string(),
            ));
        }
        if class == "elaboration"
            && let Some((at, mut tag, message)) = self.lean_source_diagnostic(fallback_start)
        {
            let mut at = at.0;
            if tag == "error"
                && message.starts_with(
                    "failed to compile definition, consider marking it as 'noncomputable'",
                )
            {
                tag = "error(lean.dependsOnNoncomputable)";
                if at == cmd_start
                    && let Some(name_at) = lean_declaration_name_offset(source, cmd_start)
                {
                    at = name_at;
                }
            }
            return Some((fln_parse::BytePos(at), tag, message));
        }
        if class == "compilation"
            && let Self::MissingCompilerConstant { name } = unwrapped
        {
            let at = lean_declaration_name_offset(source, cmd_start).unwrap_or(cmd_start);
            return Some((
                fln_parse::BytePos(at),
                "error(lean.unknownIdentifier)",
                format!("Unknown constant `{}`", name.to_display_string()),
            ));
        }
        if let Self::Frontend(DefinitionFrontendError::Parse(parse_error)) = unwrapped
            && let Some((at, tag, message)) = lean_parse_diagnostic(parse_error)
        {
            return Some((fln_parse::BytePos(at.0.max(cmd_start)), tag, message));
        }
        None
    }
}

pub(crate) fn is_unexpected_trailing_input_parse_error(
    error: &fln_parse::NatDefinitionParseError,
) -> bool {
    matches!(
        error,
        fln_parse::NatDefinitionParseError::GeneratedParser {
            error: fln_parse::builtin_interpreter::ParserFailure::Syntax { unexpected, .. },
            ..
        } if unexpected == "unexpected trailing input"
    )
}

pub(crate) fn is_splittable_trailing_parse_error(
    error: &fln_parse::NatDefinitionParseError,
) -> bool {
    is_unexpected_trailing_input_parse_error(error)
        || matches!(
            error,
            fln_parse::NatDefinitionParseError::OutsideSeedGrammar {
                expected: fln_parse::NatDefinitionExpectation::EndOfCommand,
                ..
            }
        )
}

fn is_unexpected_trailing_input_error(error: &EngineExecutionError) -> bool {
    let mut current = error;
    while let EngineExecutionError::BatchCommand { error, .. } = current {
        current = error;
    }
    matches!(
        current,
        EngineExecutionError::Frontend(DefinitionFrontendError::Parse(parse_error))
            if is_splittable_trailing_parse_error(parse_error)
    )
}

/// Authoritative parse rejections that Lean prints as positioned `error:` lines
/// on stdout. Engine-side stops (`OutsideSeedGrammar`, `Lexical`, `NotUtf8`,
/// `Build`, parser resource/boundary stops) return `None` to keep operational
/// nonanswer reporting (FL-INV-07).
pub fn lean_parse_diagnostic(
    error: &fln_parse::NatDefinitionParseError,
) -> Option<(fln_parse::BytePos, &'static str, String)> {
    match error {
        fln_parse::NatDefinitionParseError::GeneratedParser { at, error }
            if matches!(
                error,
                fln_parse::builtin_interpreter::ParserFailure::Syntax { .. }
                    | fln_parse::builtin_interpreter::ParserFailure::Recovered { .. }
            ) =>
        {
            Some((*at, "error", error.to_string()))
        }
        fln_parse::NatDefinitionParseError::ModuleHeader { at, reason } => {
            Some((*at, "error", reason.to_string()))
        }
        fln_parse::NatDefinitionParseError::Lexical { diagnostics }
            if !diagnostics.is_empty() && diagnostics.iter().all(|d| d.message != "token") =>
        {
            diagnostics
                .first()
                .map(|first| (first.at, "error", first.message.to_owned()))
        }
        _ => None,
    }
}

/// Convert a Lean scope-transition refusal (`open`, `export`, `attribute`) at
/// `command_start` into its positioned `(at, tag, message)` diagnostic.
pub fn lean_scope_diagnostic(
    source: &[u8],
    command_start: fln_parse::BytePos,
    message: &str,
) -> (fln_parse::BytePos, &'static str, String) {
    let (tag, target) = if let Some(rest) = message.strip_prefix("Unknown constant `")
        && let Some(target) = rest.strip_suffix('`')
    {
        ("error(lean.unknownIdentifier)", Some(target))
    } else if let Some(rest) = message.strip_prefix("unknown namespace `")
        && let Some(target) = rest.strip_suffix('`')
    {
        ("error", Some(target))
    } else {
        ("error", None)
    };
    let at = target
        .and_then(|target| lean_scope_target_offset(source, command_start.0, target))
        .unwrap_or(command_start.0);
    (fln_parse::BytePos(at), tag, message.to_owned())
}

fn lean_skip_trivia(bytes: &[u8], i: &mut usize) {
    loop {
        while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
            *i += 1;
        }
        if bytes.get(*i..*i + 2) == Some(b"--") {
            *i += 2;
            while *i < bytes.len() && bytes[*i] != b'\n' {
                *i += 1;
            }
            continue;
        }
        if bytes.get(*i..*i + 2) == Some(b"/-") {
            *i += 2;
            let mut depth = 1usize;
            while *i < bytes.len() && depth > 0 {
                if bytes.get(*i..*i + 2) == Some(b"/-") {
                    depth += 1;
                    *i += 2;
                } else if bytes.get(*i..*i + 2) == Some(b"-/") {
                    depth -= 1;
                    *i += 2;
                } else {
                    *i += 1;
                }
            }
            continue;
        }
        break;
    }
}

fn lean_declaration_name_offset(source: &[u8], command_start: usize) -> Option<usize> {
    let text = std::str::from_utf8(source.get(command_start..)?).ok()?;
    let bytes = text.as_bytes();
    let mut i = 0usize;
    loop {
        lean_skip_trivia(bytes, &mut i);
        if bytes.get(i..i + 2) == Some(b"@[") {
            i += 2;
            let mut depth = 1usize;
            let mut in_string = false;
            while i < bytes.len() && depth > 0 {
                let b = bytes[i];
                if in_string {
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if b == b'"' {
                        in_string = false;
                    }
                    i += 1;
                    continue;
                }
                match b {
                    b'"' => in_string = true,
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        let word_start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        match &text[word_start..i] {
            "private" | "protected" | "public" | "meta" | "noncomputable" | "unsafe"
            | "partial" | "scoped" | "local" | "nonrec" => continue,
            "def" | "abbrev" | "theorem" | "opaque" | "axiom" | "instance" | "structure"
            | "class" | "inductive" => {
                lean_skip_trivia(bytes, &mut i);
                let next = text[i..].chars().next()?;
                return (next.is_alphabetic() || next == '_' || next == '«')
                    .then_some(command_start + i);
            }
            _ => return None,
        }
    }
}

fn lean_scope_target_offset(source: &[u8], command_start: usize, target: &str) -> Option<usize> {
    let text = std::str::from_utf8(source.get(command_start..)?).ok()?;
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let read_ident = |i: &mut usize| -> Option<(usize, &str)> {
        lean_skip_trivia(bytes, i);
        let start = *i;
        let first = text[*i..].chars().next()?;
        if !(first.is_alphabetic() || first == '_' || first == '«') {
            return None;
        }
        while let Some(ch) = text[*i..].chars().next() {
            if ch == '«' {
                *i += ch.len_utf8();
                while let Some(inner) = text[*i..].chars().next() {
                    *i += inner.len_utf8();
                    if inner == '»' {
                        break;
                    }
                }
                continue;
            }
            if ch.is_alphanumeric() || matches!(ch, '_' | '\'' | '.' | '!' | '?') {
                *i += ch.len_utf8();
            } else {
                break;
            }
        }
        Some((start, &text[start..*i]))
    };
    let (_, head) = read_ident(&mut i)?;
    match head {
        "attribute" => {
            lean_skip_trivia(bytes, &mut i);
            if bytes.get(i) != Some(&b'[') {
                return None;
            }
            i += 1;
            let mut depth = 1usize;
            let mut in_string = false;
            while i < bytes.len() && depth > 0 {
                let b = bytes[i];
                if in_string {
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if b == b'"' {
                        in_string = false;
                    }
                    i += 1;
                    continue;
                }
                match b {
                    b'"' => in_string = true,
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            while let Some((start, ident)) = read_ident(&mut i) {
                if ident == target {
                    return Some(command_start + start);
                }
            }
            None
        }
        "open" | "export" => {
            while let Some((start, ident)) = read_ident(&mut i) {
                if head == "open" && matches!(ident, "scoped" | "hiding" | "renaming") {
                    continue;
                }
                if ident == target {
                    return Some(command_start + start);
                }
            }
            None
        }
        _ => None,
    }
}

impl fmt::Display for EngineExecutionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyBatch => write!(formatter, "definition batch must not be empty"),
            Self::NotImplemented { feature } => write!(formatter, "not implemented: {feature}"),
            // The pin's words (`addAndCompileExprForEval`, vendored
            // `Lean/Elab/BuiltinEvalCommand.lean:110-113`).
            Self::EvaluationDependsOnSorry => formatter.write_str(
                "Aborting evaluation since the expression depends on the 'sorry' axiom, which can \
                 lead to runtime instability and crashes.\n\nTo attempt to evaluate anyway \
                 despite the risks, use the '#eval!' command.",
            ),
            Self::MissingCompilerConstant { name } => {
                write!(formatter, "Unknown constant `{}`", name.to_display_string())
            }
            Self::ScopeTransition { message } => formatter.write_str(message),
            Self::SourceScopeLimit { resource, limit } => {
                write!(formatter, "source command exceeds {resource} limit {limit}")
            }
            Self::SourceModuleLimit { observed, limit } => write!(
                formatter,
                "source set contains {observed} modules; planning limit is {limit}"
            ),
            Self::SourceImportLimit { observed, limit } => write!(
                formatter,
                "source set presents {observed} imports; planning limit is {limit}"
            ),
            Self::SourceModuleNameLimit {
                module,
                observed,
                limit,
            } => write!(
                formatter,
                "source module name `{}` has {observed} components; planning limit is {limit}",
                module.to_display_string()
            ),
            Self::InvalidSourceModuleName { module } => write!(
                formatter,
                "source module name `{}` is not a nonempty string-component name",
                module.to_display_string()
            ),
            Self::ImportsRequireResolver { imports } => write!(
                formatter,
                "source imports require a closed module resolver: {}",
                display_names(imports)
            ),
            Self::DuplicateSourceModule { module } => write!(
                formatter,
                "source set repeats module `{}`",
                module.to_display_string()
            ),
            Self::MissingSourceEntry { module } => write!(
                formatter,
                "source entry module `{}` is absent from the closed set",
                module.to_display_string()
            ),
            Self::EmptySourceEntry { module } => write!(
                formatter,
                "source entry module `{}` contains no supported command to execute",
                module.to_display_string()
            ),
            Self::MissingSourceImports { module, imports } => write!(
                formatter,
                "source module `{}` imports modules absent from the closed set: {}",
                module.to_display_string(),
                display_names(imports)
            ),
            Self::UnreachableSourceModules { entry, modules } => write!(
                formatter,
                "source modules are outside entry `{}`'s import closure: {}",
                entry.to_display_string(),
                display_names(modules)
            ),
            Self::SourceModuleCycle { modules } => write!(
                formatter,
                "source import graph contains a cycle: {}",
                display_names(modules)
            ),
            Self::SourceDependencyPresentationLimit { observed, limit } => write!(
                formatter,
                "source declarations presented {observed} expression nodes while checking import visibility; planning limit is {limit}"
            ),
            Self::SourceModuleVisibility {
                module,
                declaration,
                referenced,
                owner,
            } => write!(
                formatter,
                "source declaration `{}` in module `{}` references `{}` from module `{}` without a transitive import",
                declaration.to_display_string(),
                module.to_display_string(),
                referenced.to_display_string(),
                owner.to_display_string(),
            ),
            Self::AllocationFailure {
                resource,
                requested,
            } => write!(
                formatter,
                "could not reserve {requested} entries for {resource}"
            ),
            Self::BatchCommand { index, error, .. } => {
                write!(
                    formatter,
                    "definition batch command {index} failed: {error}"
                )
            }
            Self::StandaloneCheckRequired => write!(
                formatter,
                "#check requires the ordered import-free native lean command stream or one terminal entry query over a definition-only import closure, not this executable batch"
            ),
            Self::TerminalCheckRequired => write!(
                formatter,
                "bounded terminal-check execution requires #check as the final source command"
            ),
            Self::TerminalCheckDefinitionPrefix { index } => write!(
                formatter,
                "bounded terminal #check permits only definitions before it; command {index} is not a definition"
            ),
            Self::TerminalCheckModuleDefinitionPrefix { module, index } => write!(
                formatter,
                "bounded terminal #check permits only definitions in its import closure; command {index} in module `{}` is not a definition",
                module.to_display_string(),
            ),
            Self::Frontend(error) => write!(formatter, "frontend refused source: {error}"),
            Self::ImportedMacro { message, .. } => write!(formatter, "{message}"),
            Self::KernelRejected { class, message } => {
                write!(
                    formatter,
                    "kernel rejected declaration ({class:?}): {message}"
                )
            }
            Self::CouncilHalted { summary } => write!(formatter, "council halted: {summary}"),
            Self::CouncilNoAnswer { summary } => {
                write!(formatter, "council had no answer: {summary}")
            }
            Self::CheckerBridge { detail } => {
                write!(formatter, "independent checker bridge failed: {detail}")
            }
            Self::DuplicateName { name } => {
                write!(
                    formatter,
                    "environment already contains {}",
                    name.to_display_string()
                )
            }
            Self::UnsupportedDeclaration { kind } => {
                write!(formatter, "cannot execute {kind}: no definition body")
            }
            Self::UnexpectedPublication { detail } => {
                write!(formatter, "unexpected publication result: {detail}")
            }
            Self::Ingress(error) => write!(formatter, "compiler ingress refused term: {error}"),
            Self::Lowering(error) => write!(formatter, "FIR lowering refused term: {error}"),
            Self::Codec(error) => write!(formatter, "FLBC codec refused artifact: {error:?}"),
        }
    }
}

impl std::error::Error for EngineExecutionError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::BatchCommand { error, .. } => Some(error.as_ref()),
            _ => None,
        }
    }
}

impl From<EngineAdmissionError> for EngineExecutionError {
    fn from(error: EngineAdmissionError) -> Self {
        match error {
            EngineAdmissionError::EmptyBatch => Self::EmptyBatch,
            EngineAdmissionError::AllocationFailure {
                resource,
                requested,
            } => Self::AllocationFailure {
                resource,
                requested,
            },
            EngineAdmissionError::BatchDeclaration { index, error } => Self::BatchCommand {
                index,
                error: Box::new(Self::from(*error)),
                at: None,
            },
            EngineAdmissionError::UnsupportedDeclaration { kind } => {
                Self::UnsupportedDeclaration { kind }
            }
            EngineAdmissionError::KernelRejected { class, message } => {
                Self::KernelRejected { class, message }
            }
            EngineAdmissionError::CouncilHalted { summary } => Self::CouncilHalted { summary },
            EngineAdmissionError::CouncilNoAnswer { summary } => Self::CouncilNoAnswer { summary },
            EngineAdmissionError::CheckerBridge { detail } => Self::CheckerBridge { detail },
            EngineAdmissionError::DuplicateName { name } => Self::DuplicateName { name },
            EngineAdmissionError::UnexpectedPublication { detail } => {
                Self::UnexpectedPublication { detail }
            }
        }
    }
}

/// Every field of two engines, one assertion each so a failure names the field.
/// Environments are compared by value, never printed: a closure's is too large.
#[cfg(test)]
pub(crate) fn assert_engines_identical(left: &Engine, right: &Engine, what: &str) {
    assert!(
        left.environment == right.environment,
        "{what}: environments differ ({} vs {} constants)",
        left.environment.len(),
        right.environment.len()
    );
    assert!(
        left.checker_environment == right.checker_environment,
        "{what}: retained checker projections differ ({:?} vs {:?} constants)",
        left.checker_environment
            .as_ref()
            .map(CheckerConstantEnvironment::len),
        right
            .checker_environment
            .as_ref()
            .map(CheckerConstantEnvironment::len)
    );
    assert_eq!(
        left.imported_modules, right.imported_modules,
        "{what}: imported modules"
    );
    assert!(
        left.imported_environment == right.imported_environment,
        "{what}: imported environment snapshots differ"
    );
    assert_eq!(
        left.imported_module_dependencies, right.imported_module_dependencies,
        "{what}: import edges"
    );
    assert_eq!(
        left.executable_opaques, right.executable_opaques,
        "{what}: executable opaques"
    );
    assert_eq!(
        left.runtime_initializers, right.runtime_initializers,
        "{what}: runtime initializers"
    );
    assert_eq!(left.epoch, right.epoch, "{what}: epoch");
    assert_eq!(left.mode, right.mode, "{what}: mode");
    assert_eq!(
        left.reproducibility, right.reproducibility,
        "{what}: reproducibility"
    );
    assert_eq!(left.options, right.options, "{what}: options");
}

/// Two checked `.olean` sets, field by field and module by module.
#[cfg(test)]
pub(crate) fn assert_checked_sets_identical(
    left: &CheckedOleanSet,
    right: &CheckedOleanSet,
    what: &str,
) {
    assert_engines_identical(&left.engine, &right.engine, what);
    assert_eq!(
        left.base_logical_root, right.base_logical_root,
        "{what}: base root"
    );
    assert_eq!(
        left.result_logical_root, right.result_logical_root,
        "{what}: result root"
    );
    let names = |set: &CheckedOleanSet| -> Vec<Name> {
        set.modules
            .iter()
            .map(|module| module.name.clone())
            .collect()
    };
    assert_eq!(names(left), names(right), "{what}: module order");
    for (left, right) in left.modules.iter().zip(&right.modules) {
        let module = left.name.to_display_string();
        assert!(
            left.decoded == right.decoded,
            "{what}: {module}: decoded artifact"
        );
        assert_eq!(
            left.base_logical_root, right.base_logical_root,
            "{what}: {module}: base root"
        );
        assert_eq!(
            left.result_logical_root, right.result_logical_root,
            "{what}: {module}: result root"
        );
        assert_eq!(
            left.declarations, right.declarations,
            "{what}: {module}: checker rows"
        );
    }
}

#[cfg(test)]
mod tests {
    mod olean_cancellation;

    use super::{
        AxiomVal, BinderInfo, Budget, CheckerAdmissionBudget, CheckerAdmissionGround,
        ClosedVmValue, ClosedVmValueError, ConstantInfo, ConstantVal, ConstructorVal, Declaration,
        DefinitionSafety, DefinitionVal, DiagnosticChannel, DiagnosticColorPolicy, DiagnosticEpoch,
        DiagnosticFormat, DiagnosticFrontend, DiagnosticOrderPolicy, DiagnosticPathPolicy, Engine,
        EngineAdmissionError, EngineAdmissionLimits, EngineBvDecideError,
        EngineBvDecideInconclusive, EngineBvDecideLimits, EngineBvDecideOutcome,
        EngineExecutionError, EngineExecutionLimits, Environment, ExitClass, Expr, ExprNode,
        FlbcExecutionLimits, InductiveVal, IngressError, IngressResource, KVMap, Level, Literal,
        Name, NatDefinitionFrontendError, NatLit, OleanCheckError, OleanCheckLimits,
        OleanDeclarationError, OleanDecodeError, OleanDecodeLimits, OleanModuleImport,
        OleanModuleInput, OleanRebuildError, OleanRegionError, OleanWalkBudget, OpaqueVal, Outcome,
        ProjectionRefusal, ProjectionRequest, ProjectionSnapshot, ReadingCheck, RecursorRule,
        RecursorVal, ReducibilityHints, RejectClass, ScalarConstructorBinding, SourceCommandOutput,
        SourceModuleInput, TheoremVal, VmExecutionLimits, closed_vm_value, decode_olean_artifact,
        execute_flbc_artifact, execute_golem_with_options, fresh_generated_command_name,
        project_lsp_diagnostics, rebuild_olean_artifact, source_scalar_constructor_binding,
    };
    use fln_comp::flbc::{
        ArgumentOwnership, CallableResultOwnership, CodecError, CodecLimits, Function, FunctionId,
        Instruction, Program, Register, ResultOwnership, ValidatedProgram, encode_canonical,
        validate,
    };
    use fln_core::diag::ResourceReason;
    use fln_core::mode::{Mode, ReproducibilityProfile};
    use fln_core::options::DataValue;
    use fln_core::outcome::{Authority, InconclusiveCause};
    use fln_env::constants::{QuotKind, QuotVal};
    use fln_verdict::{BoolExpr, BvDecideRequest};
    use fln_vm::interpreter::{ExecutionUsage, ValueKind, VmExit, value_kind};

    fn test_budget() -> Budget {
        Budget::for_stack_bytes(2 * 1024 * 1024)
    }

    fn test_limits() -> EngineExecutionLimits {
        EngineExecutionLimits::new(test_budget())
    }

    /// The pin-worded message of an elaboration-time unknown name, if `error` is one (also
    /// through a batch command). `None` for every other refusal, K1's included.
    fn unknown_name_message(error: &EngineExecutionError) -> Option<String> {
        use fln_elab::source::SourceInferenceError;
        match error {
            EngineExecutionError::BatchCommand { error, .. } => unknown_name_message(error),
            EngineExecutionError::Frontend(super::DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    inference @ (SourceInferenceError::UnknownConstant(_)
                    | SourceInferenceError::UnknownConstantAt { .. }
                    | SourceInferenceError::UnknownMemberConstant(_)
                    | SourceInferenceError::UnknownMemberConstantAt { .. }),
                ),
            )) => Some(inference.to_string()),
            _ => None,
        }
    }

    fn seeded_engine() -> Engine {
        Engine::with_nat_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the Nat seed council does not reject")
            .into_complete()
            .expect("the bounded Nat seed council answers completely")
    }

    fn strict_header_options() -> KVMap {
        let mut options = KVMap::new();
        options.insert(
            Name::from_components(["autoImplicit"]),
            DataValue::OfBool(false),
        );
        options
    }

    #[test]
    fn caller_options_reach_source_headers_and_file_local_overrides_do_not_leak() {
        let engine = seeded_engine();
        let strict = strict_header_options();
        let limits = test_limits();
        let implicit = b"def identitySeed (x : SeedType) : SeedType := x";
        let before = engine.logical_root(&strict);
        let expected = Some("Unknown identifier `SeedType`");
        let declaration = engine
            .admit_source_declaration(implicit, &strict, limits.admission())
            .unwrap_err();
        assert_eq!(unknown_name_message(&declaration).as_deref(), expected);
        let command = engine
            .admit_source_command(implicit, &strict, limits.admission())
            .unwrap_err();
        assert_eq!(unknown_name_message(&command).as_deref(), expected);
        let local = b"set_option autoImplicit true\ndef localId (x : LocalType) : LocalType := x";
        let batch = engine
            .execute_source_definitions(&[local, implicit], &strict, limits)
            .unwrap_err();
        assert_eq!(
            unknown_name_message(&batch).as_deref(),
            expected,
            "{batch:?}"
        );
        for jobs in [1, 4] {
            let files = engine.check_source_files_with_jobs(
                &[local, implicit],
                &strict,
                crate::SourceCheckLimits::new(limits.admission()),
                jobs,
            );
            let Err(crate::SourceCheckError::Command { file: 1, error, .. }) = files else {
                panic!("only the second file should refuse at {jobs} workers: {files:?}");
            };
            assert_eq!(unknown_name_message(&error).as_deref(), expected);
        }
        assert_eq!(engine.logical_root(&strict), before);
    }

    fn engine_with_string_type() -> Engine {
        let seeded = seeded_engine();
        seeded
            .admit_declaration(
                typed_axiom("String", Expr::sort(Level::one())),
                &KVMap::new(),
                EngineAdmissionLimits::new(test_budget()),
            )
            .expect("the String type stand-in reaches both council seats")
            .into_complete()
            .expect("the bounded String type admission answers completely")
            .engine
    }

    fn bv_identity_type() -> Expr {
        Expr::forall_e(
            Name::from_components(["p"]),
            Expr::sort(Level::zero()),
            Expr::forall_e(
                Name::from_components(["h"]),
                Expr::bvar(0).expect("test bound variable is in range"),
                Expr::bvar(1).expect("test bound variable is in range"),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        )
    }

    fn bv_identity_proof() -> Expr {
        Expr::lam(
            Name::from_components(["p"]),
            Expr::sort(Level::zero()),
            Expr::lam(
                Name::from_components(["h"]),
                Expr::bvar(0).expect("test bound variable is in range"),
                Expr::bvar(0).expect("test bound variable is in range"),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        )
    }

    fn bv_request(proposition: BoolExpr, theorem: &str) -> BvDecideRequest {
        BvDecideRequest::new(
            proposition,
            Name::from_components([theorem]),
            Vec::new(),
            bv_identity_type(),
            bv_identity_proof(),
            Mode::Sound,
            ReproducibilityProfile::Standard,
        )
    }

    fn c3_fixture_path() -> std::path::PathBuf {
        // Resolve the invoking tree at run time. A cached test binary from a
        // different checkout must never silently read that checkout's fixture.
        let manifest_dir = std::env::var_os("CARGO_MANIFEST_DIR")
            .map(std::path::PathBuf::from)
            .expect("cargo identifies the invoking crate directory");
        manifest_dir.join("../../tribunal/fixtures/c3")
    }

    fn olean_fixture(name: &str) -> Vec<u8> {
        let path = c3_fixture_path().join(super::OLEAN_PIN_TAG).join(name);
        std::fs::read(&path)
            .unwrap_or_else(|error| panic!("cannot read fixture {}: {error}", path.display()))
    }

    #[test]
    fn public_olean_readers_distinguish_current_and_historical_c3_releases() {
        for (name, relative) in [
            ("Init.olean", "Init.olean"),
            ("Init.BinderNameHint.olean", "Init/BinderNameHint.olean"),
            ("Init.SizeOfLemmas.olean", "Init/SizeOfLemmas.olean"),
        ] {
            let old = std::fs::read(c3_fixture_path().join(name)).unwrap();
            assert_eq!(
                super::OleanView::parse(&old).unwrap().header.githash,
                "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
            );
            assert!(matches!(
                decode_olean_artifact(&old, OleanDecodeLimits::new(old.len())),
                Err(OleanDecodeError::HeaderNotPinned { part: None, .. })
            ));
            assert!(matches!(
                rebuild_olean_artifact(&old, old.len()),
                Err(OleanRebuildError::HeaderNotPinned {
                    part: super::OleanModulePart::Exported,
                    ..
                })
            ));
            let current = olean_fixture(name);
            if let Some(lib) = std::env::var_os("FLN_REFERENCE_LIB") {
                let installed =
                    std::fs::read(std::path::PathBuf::from(lib).join(relative)).unwrap();
                assert!(
                    installed == current,
                    "{name} differs from the installed Reference"
                );
            }
            let decoded =
                decode_olean_artifact(&current, OleanDecodeLimits::new(current.len())).unwrap();
            assert_eq!(decoded.header.githash, super::OLEAN_PIN_COMMIT);
            let (rebuilt, _) = rebuild_olean_artifact(&current, current.len()).unwrap();
            assert!(rebuilt == current, "{name} did not round-trip");
        }
    }

    fn standalone_olean(constants: &[ConstantInfo]) -> Vec<u8> {
        olean_with_imports(constants, &[])
    }

    fn olean_with_imports(constants: &[ConstantInfo], imports: &[OleanModuleImport]) -> Vec<u8> {
        framed_olean(constants, imports, super::OLEAN_ACCEPTED_VERSIONS[0])
    }

    fn framed_olean(
        constants: &[ConstantInfo],
        imports: &[OleanModuleImport],
        version: u8,
    ) -> Vec<u8> {
        let lean_version = super::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the extracted pin tag carries its v prefix");
        super::encode_olean_module(
            super::OleanModuleWriteInput {
                is_module: false,
                imports,
                constants,
                extra_const_names: &[],
            },
            super::OleanWriteHeader {
                version,
                flags: 1,
                lean_version,
                githash: super::OLEAN_PIN_COMMIT,
                base_addr: (super::OLEAN_REGION_ALIGN as u64) * 2,
            },
            super::OleanWriteBudget::default(),
        )
        .expect("the public writer emits the standalone checking fixture")
        .bytes
    }

    fn standalone_declarations() -> Vec<ConstantInfo> {
        let proposition = Name::from_components(["Fixture", "P"]);
        let witness = Name::from_components(["Fixture", "p"]);
        let theorem = Name::from_components(["Fixture", "t"]);
        let proposition_expr = Expr::const_(proposition.clone(), Vec::new());
        let witness_expr = Expr::const_(witness.clone(), Vec::new());
        vec![
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: theorem,
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr,
                all: Vec::new(),
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: witness,
                    level_params: Vec::new(),
                    type_: proposition_expr,
                },
                is_unsafe: false,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: proposition,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                is_unsafe: false,
            }),
        ]
    }

    fn mutual_olean_declarations() -> Vec<ConstantInfo> {
        let base = Name::from_components(["Fixture", "mutualBase"]);
        let left = Name::from_components(["Fixture", "mutualLeft"]);
        let right = Name::from_components(["Fixture", "mutualRight"]);
        let members = vec![left.clone(), right.clone()];
        vec![
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: right.clone(),
                    level_params: Vec::new(),
                    type_: Expr::const_(base.clone(), Vec::new()),
                },
                value: Expr::const_(left.clone(), Vec::new()),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Partial,
                all: members.clone(),
            }),
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: left.clone(),
                    level_params: Vec::new(),
                    type_: Expr::const_(base.clone(), Vec::new()),
                },
                value: Expr::const_(right, Vec::new()),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Partial,
                all: members,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: base,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                is_unsafe: false,
            }),
        ]
    }

    fn enumeration_declarations(recursor_motive_binder: BinderInfo) -> Vec<ConstantInfo> {
        let color = Name::from_components(["Fixture", "Color"]);
        let red = Name::from_components(["Fixture", "Color", "red"]);
        let blue = Name::from_components(["Fixture", "Color", "blue"]);
        let recursor = Name::from_components(["Fixture", "Color", "rec"]);
        let u_name = Name::from_components(["u"]);
        let u = Level::param(u_name.clone());
        let color_expr = || Expr::const_(color.clone(), Vec::new());
        let red_expr = || Expr::const_(red.clone(), Vec::new());
        let blue_expr = || Expr::const_(blue.clone(), Vec::new());
        let bv = |index| Expr::bvar(index).expect("packs");
        let motive_type = pi(
            "t",
            BinderInfo::Default,
            color_expr(),
            Expr::sort(u.clone()),
        );
        let recursor_type = pi(
            "motive",
            recursor_motive_binder,
            motive_type.clone(),
            pi(
                "red",
                BinderInfo::Default,
                Expr::app(bv(0), red_expr()),
                pi(
                    "blue",
                    BinderInfo::Default,
                    Expr::app(bv(1), blue_expr()),
                    pi(
                        "t",
                        BinderInfo::Default,
                        color_expr(),
                        Expr::app(bv(3), bv(0)),
                    ),
                ),
            ),
        );
        let rule_rhs = |selected: u32| {
            Expr::lam(
                Name::from_components(["motive"]),
                motive_type.clone(),
                Expr::lam(
                    Name::from_components(["red"]),
                    Expr::app(bv(0), red_expr()),
                    Expr::lam(
                        Name::from_components(["blue"]),
                        Expr::app(bv(1), blue_expr()),
                        bv(selected),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            )
        };
        vec![
            ConstantInfo::Rec(RecursorVal {
                base: ConstantVal {
                    name: recursor,
                    level_params: vec![u_name],
                    type_: recursor_type,
                },
                all: vec![color.clone()],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                rules: vec![
                    RecursorRule {
                        ctor: red.clone(),
                        nfields: 0,
                        rhs: rule_rhs(1),
                    },
                    RecursorRule {
                        ctor: blue.clone(),
                        nfields: 0,
                        rhs: rule_rhs(0),
                    },
                ],
                k: false,
                is_unsafe: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: blue.clone(),
                    level_params: Vec::new(),
                    type_: color_expr(),
                },
                induct: color.clone(),
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
            ConstantInfo::Induct(InductiveVal {
                base: ConstantVal {
                    name: color.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                num_params: 0,
                num_indices: 0,
                all: vec![color.clone()],
                ctors: vec![red.clone(), blue],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: red,
                    level_params: Vec::new(),
                    type_: color_expr(),
                },
                induct: color,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }),
        ]
    }

    fn dependent_field_inductive_declarations() -> Vec<ConstantInfo> {
        let witness = Name::from_components(["Fixture", "Witness"]);
        let make = Name::from_components(["Fixture", "Witness", "mk"]);
        let recursor = Name::from_components(["Fixture", "Witness", "rec"]);
        let u_name = Name::from_components(["u"]);
        let u = Level::param(u_name.clone());
        let witness_expr = || Expr::const_(witness.clone(), Vec::new());
        let make_expr = || Expr::const_(make.clone(), Vec::new());
        let bv = |index| Expr::bvar(index).expect("packs");
        let constructor_type = pi(
            "proposition",
            BinderInfo::Default,
            Expr::sort(Level::zero()),
            pi("proof", BinderInfo::Default, bv(0), witness_expr()),
        );
        let motive_type = pi(
            "t",
            BinderInfo::Default,
            witness_expr(),
            Expr::sort(u.clone()),
        );
        let minor_type = pi(
            "proposition",
            BinderInfo::Default,
            Expr::sort(Level::zero()),
            pi(
                "proof",
                BinderInfo::Default,
                bv(0),
                Expr::app(bv(2), Expr::app(Expr::app(make_expr(), bv(1)), bv(0))),
            ),
        );
        let recursor_type = pi(
            "motive",
            BinderInfo::Implicit,
            motive_type.clone(),
            pi(
                "mk",
                BinderInfo::Default,
                minor_type.clone(),
                pi(
                    "t",
                    BinderInfo::Default,
                    witness_expr(),
                    Expr::app(bv(2), bv(0)),
                ),
            ),
        );
        let rule_rhs = Expr::lam(
            Name::from_components(["motive"]),
            motive_type,
            Expr::lam(
                Name::from_components(["mk"]),
                minor_type,
                Expr::lam(
                    Name::from_components(["proposition"]),
                    Expr::sort(Level::zero()),
                    Expr::lam(
                        Name::from_components(["proof"]),
                        bv(0),
                        Expr::app(Expr::app(bv(2), bv(1)), bv(0)),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        vec![
            ConstantInfo::Rec(RecursorVal {
                base: ConstantVal {
                    name: recursor,
                    level_params: vec![u_name],
                    type_: recursor_type,
                },
                all: vec![witness.clone()],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: vec![RecursorRule {
                    ctor: make.clone(),
                    nfields: 2,
                    rhs: rule_rhs,
                }],
                k: false,
                is_unsafe: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: make.clone(),
                    level_params: Vec::new(),
                    type_: constructor_type,
                },
                induct: witness.clone(),
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }),
            ConstantInfo::Induct(InductiveVal {
                base: ConstantVal {
                    name: witness.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                num_params: 0,
                num_indices: 0,
                all: vec![witness],
                ctors: vec![make],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
        ]
    }

    fn arrow(domain: Expr, codomain: Expr) -> Expr {
        Expr::forall_e(
            Name::from_components(["a"]),
            domain,
            codomain,
            BinderInfo::Default,
        )
    }

    fn pi(name: &str, info: BinderInfo, type_: Expr, body: Expr) -> Expr {
        Expr::forall_e(Name::from_components([name]), type_, body, info)
    }

    fn equality_environment() -> Environment {
        let eq = Name::from_components(["Eq"]);
        let refl = Name::from_components(["Eq", "refl"]);
        let u_name = Name::from_components(["uEq"]);
        let u = Level::param(u_name.clone());
        let eq_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            arrow(
                Expr::bvar(0).expect("packs"),
                arrow(Expr::bvar(1).expect("packs"), Expr::sort(Level::zero())),
            ),
        );
        let refl_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            pi(
                "a",
                BinderInfo::Default,
                Expr::bvar(0).expect("packs"),
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::const_(eq.clone(), vec![u]),
                            Expr::bvar(1).expect("packs"),
                        ),
                        Expr::bvar(0).expect("packs"),
                    ),
                    Expr::bvar(0).expect("packs"),
                ),
            ),
        );
        let inductive = ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: eq.clone(),
                level_params: vec![u_name.clone()],
                type_: eq_type,
            },
            num_params: 1,
            num_indices: 0,
            all: vec![eq.clone()],
            ctors: vec![refl.clone()],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: true,
        });
        let constructor = ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: refl,
                level_params: vec![u_name],
                type_: refl_type,
            },
            induct: eq,
            cidx: 0,
            num_params: 1,
            num_fields: 0,
            is_unsafe: false,
        });
        Environment::new()
            .add_decl(inductive)
            .expect("test equality type enters the imported base")
            .add_decl(constructor)
            .expect("test equality constructor enters the imported base")
    }

    fn quotient_declarations() -> Vec<ConstantInfo> {
        let quot = Name::from_components(["Quot"]);
        let u_name = Name::from_components(["u"]);
        let v_name = Name::from_components(["v"]);
        let u = Level::param(u_name.clone());
        let v = Level::param(v_name.clone());
        let prop = || Expr::sort(Level::zero());
        let bv = |index| Expr::bvar(index).expect("packs");
        let quot_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            arrow(arrow(bv(0), arrow(bv(1), prop())), Expr::sort(u.clone())),
        );
        let quot_app = |alpha: Expr, relation: Expr| {
            Expr::app(
                Expr::app(Expr::const_(quot.clone(), vec![u.clone()]), alpha),
                relation,
            )
        };
        let quot_mk_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            pi(
                "r",
                BinderInfo::Default,
                arrow(bv(0), arrow(bv(1), prop())),
                pi("a", BinderInfo::Default, bv(1), quot_app(bv(2), bv(1))),
            ),
        );
        let sanity = pi(
            "a",
            BinderInfo::Default,
            bv(3),
            pi(
                "b",
                BinderInfo::Default,
                bv(4),
                arrow(
                    Expr::app(Expr::app(bv(4), bv(1)), bv(0)),
                    Expr::app(
                        Expr::app(
                            Expr::app(
                                Expr::const_(Name::from_components(["Eq"]), vec![v.clone()]),
                                bv(4),
                            ),
                            Expr::app(bv(3), bv(2)),
                        ),
                        Expr::app(bv(3), bv(1)),
                    ),
                ),
            ),
        );
        let quot_lift_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            pi(
                "r",
                BinderInfo::Implicit,
                arrow(bv(0), arrow(bv(1), prop())),
                pi(
                    "β",
                    BinderInfo::Implicit,
                    Expr::sort(v.clone()),
                    pi(
                        "f",
                        BinderInfo::Default,
                        arrow(bv(2), bv(1)),
                        arrow(sanity, arrow(quot_app(bv(4), bv(3)), bv(3))),
                    ),
                ),
            ),
        );
        let quot_mk = Name::from_components(["Quot", "mk"]);
        let quot_ind_type = pi(
            "α",
            BinderInfo::Implicit,
            Expr::sort(u.clone()),
            pi(
                "r",
                BinderInfo::Implicit,
                arrow(bv(0), arrow(bv(1), prop())),
                pi(
                    "β",
                    BinderInfo::Implicit,
                    arrow(quot_app(bv(1), bv(0)), prop()),
                    pi(
                        "mk",
                        BinderInfo::Default,
                        pi(
                            "a",
                            BinderInfo::Default,
                            bv(2),
                            Expr::app(
                                bv(1),
                                Expr::app(
                                    Expr::app(
                                        Expr::app(Expr::const_(quot_mk, vec![u.clone()]), bv(3)),
                                        bv(2),
                                    ),
                                    bv(0),
                                ),
                            ),
                        ),
                        pi(
                            "q",
                            BinderInfo::Default,
                            quot_app(bv(3), bv(2)),
                            Expr::app(bv(2), bv(0)),
                        ),
                    ),
                ),
            ),
        );
        vec![
            ConstantInfo::Quot(QuotVal {
                base: ConstantVal {
                    name: quot.clone(),
                    level_params: vec![u_name.clone()],
                    type_: quot_type,
                },
                kind: QuotKind::Type,
            }),
            ConstantInfo::Quot(QuotVal {
                base: ConstantVal {
                    name: Name::from_components(["Quot", "mk"]),
                    level_params: vec![u_name.clone()],
                    type_: quot_mk_type,
                },
                kind: QuotKind::Ctor,
            }),
            ConstantInfo::Quot(QuotVal {
                base: ConstantVal {
                    name: Name::from_components(["Quot", "lift"]),
                    level_params: vec![u_name.clone(), v_name],
                    type_: quot_lift_type,
                },
                kind: QuotKind::Lift,
            }),
            ConstantInfo::Quot(QuotVal {
                base: ConstantVal {
                    name: Name::from_components(["Quot", "ind"]),
                    level_params: vec![u_name],
                    type_: quot_ind_type,
                },
                kind: QuotKind::Ind,
            }),
        ]
    }

    fn heartbeat_program(new_count: u64, check_system: bool) -> ValidatedProgram {
        let mut code = vec![
            Instruction::Nat {
                dst: Register::new(0),
                value: new_count,
            },
            Instruction::Intrinsic {
                dst: Register::new(1),
                row: "extern:IO.setNumHeartbeats".to_string(),
                args: vec![Register::new(0)],
                argument_ownership: vec![ArgumentOwnership::Borrowed],
                result_ownership: ResultOwnership::Owned,
            },
        ];
        if check_system {
            code.push(Instruction::CheckSystem {
                module_name: "Facade.Options".to_string(),
            });
        }
        code.extend([
            Instruction::Nat {
                dst: Register::new(2),
                value: 7,
            },
            Instruction::Return {
                src: Register::new(2),
            },
        ]);
        validate(Program::new(
            FunctionId::new(0),
            vec![Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::Scalar,
                register_count: 3,
                code,
            }],
        ))
        .expect("the command-options fixture is valid FLBC")
    }

    fn reset_runtime_heartbeats() {
        assert!(matches!(
            fln_vm::interpreter::execute(
                &heartbeat_program(0, false),
                VmExecutionLimits::default(),
                None,
            ),
            Outcome::Complete(VmExit::Returned(_))
        ));
    }

    #[test]
    fn public_lsp_projection_is_reachable_through_the_embeddable_facade() {
        let request = ProjectionRequest {
            epoch: DiagnosticEpoch::V4_32_0,
            mode: Mode::Sound,
            frontend: DiagnosticFrontend::Lsp,
            format: DiagnosticFormat::Lsp,
            channel: DiagnosticChannel::Protocol,
            color: DiagnosticColorPolicy::Never,
            path: DiagnosticPathPolicy::Preserve,
            ordering: DiagnosticOrderPolicy::SourcePositionV1,
        };
        let snapshot = ProjectionSnapshot::Complete {
            diagnostics: Vec::new(),
        };
        let projection = project_lsp_diagnostics(request, &snapshot)
            .expect("the registered LSP tuple projects through fln-server");
        assert_eq!(projection.disposition, ExitClass::Success);
        assert_eq!(projection.semantic, snapshot);
        assert_eq!(projection.messages.len(), 1);
        assert!(projection.messages[0].contains("\"method\":\"$/lean/diagnosticOutcome\""));
        assert!(projection.messages[0].contains("\"outcome\":\"complete\""));
        assert!(projection.messages[0].contains("\"authority\":true"));

        let wrong_frontend = ProjectionRequest {
            frontend: DiagnosticFrontend::Library,
            format: DiagnosticFormat::Typed,
            channel: DiagnosticChannel::ReturnValue,
            ..request
        };
        assert!(matches!(
            project_lsp_diagnostics(wrong_frontend, &snapshot),
            Err(ProjectionRefusal::Frontend {
                expected: DiagnosticFrontend::Lsp,
                actual: DiagnosticFrontend::Library,
            })
        ));
    }

    #[test]
    fn public_flbc_artifact_door_validates_executes_and_preserves_nonanswers() {
        let program = validate(Program::new(
            FunctionId::new(0),
            vec![Function {
                id: FunctionId::new(0),
                arity: 0,
                parameter_ownership: Vec::new(),
                result_ownership: CallableResultOwnership::Scalar,
                register_count: 1,
                code: vec![
                    Instruction::Nat {
                        dst: Register::new(0),
                        value: 41,
                    },
                    Instruction::Return {
                        src: Register::new(0),
                    },
                ],
            }],
        ))
        .expect("the public-door fixture is valid FLBC");
        let artifact = encode_canonical(&program, CodecLimits::default())
            .expect("the validated fixture has a canonical encoding");

        let Outcome::Complete(VmExit::Returned(returned)) =
            execute_flbc_artifact(&artifact, &KVMap::new(), FlbcExecutionLimits::default())
                .expect("canonical bytes pass decoder validation")
        else {
            panic!("the small valid artifact must return normally");
        };
        assert_eq!(returned.value.unbox(), 41);
        drop(returned);

        let mut malformed = artifact.clone();
        malformed[0] ^= u8::MAX;
        assert!(matches!(
            execute_flbc_artifact(&malformed, &KVMap::new(), FlbcExecutionLimits::default()),
            Err(CodecError::BadMagic)
        ));

        let mut limits = FlbcExecutionLimits::default();
        limits.vm.max_steps = 0;
        assert!(matches!(
            execute_flbc_artifact(&artifact, &KVMap::new(), limits),
            Ok(Outcome::Inconclusive(_))
        ));
    }

    #[test]
    fn public_olean_artifact_door_audits_and_decodes_real_reference_bytes() {
        let bytes = olean_fixture("Init.BinderNameHint.olean");
        let decoded = decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len()))
            .expect("the real pinned artifact passes every public read stage");

        assert_eq!(decoded.header.githash, fln_olean::format::PIN_COMMIT);
        assert!(decoded.walk.objects > 0);
        assert_eq!(decoded.module.constants as usize, decoded.constants.len());
        assert_eq!(decoded.constants.len(), 2);
        assert!(decoded.constants.iter().any(|constant| {
            constant.name().to_display_string() == "binderNameHint"
                && matches!(constant, ConstantInfo::Defn(_))
        }));
    }

    #[test]
    fn public_olean_write_and_ilean_doors_are_live() {
        let lean_version = super::OLEAN_PIN_TAG
            .strip_prefix('v')
            .expect("the extracted pin tag carries its v prefix");
        let encoded = super::encode_olean_module(
            super::OleanModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            super::OleanWriteHeader {
                version: super::OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version,
                githash: super::OLEAN_PIN_COMMIT,
                base_addr: (super::OLEAN_REGION_ALIGN as u64) * 2,
            },
            super::OleanWriteBudget::default(),
        )
        .expect("the public facade writes an empty basic module image");
        let decoded =
            decode_olean_artifact(&encoded.bytes, OleanDecodeLimits::new(encoded.bytes.len()))
                .expect("the public reader accepts the public writer's image");
        assert_eq!(decoded.module.constants, 0);
        assert!(decoded.constants.is_empty());

        let semantic = super::Ilean {
            version: super::ILEAN_VERSION,
            module: "Facade.Probe".to_owned(),
            direct_imports: Vec::new(),
            references: Default::default(),
            decls: Default::default(),
        };
        let bytes = super::encode_ilean(&semantic, super::IleanBudget::default())
            .expect("the public facade writes compact ilean JSON");
        assert_eq!(
            super::decode_ilean(&bytes, super::IleanBudget::default())
                .expect("the public facade reads its ilean JSON"),
            semantic
        );
    }

    #[test]
    fn standalone_olean_check_derives_dependency_order_and_uses_both_checkers() {
        let constants = standalone_declarations();
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let outcome = engine
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("the import-free artifact reaches admission");
        let Outcome::Complete(checked) = outcome else {
            panic!("the fixture must complete: {outcome:?}");
        };

        let names: Vec<String> = checked
            .declarations
            .iter()
            .map(|declaration| declaration.name.to_display_string())
            .collect();
        assert_eq!(names, ["Fixture.P", "Fixture.p", "Fixture.t"]);
        assert_eq!(checked.engine.environment().len(), 3);
        assert_eq!(checked.decoded.constants, constants);
        assert_ne!(checked.base_logical_root, checked.result_logical_root);
        assert!(checked.declarations.iter().all(|declaration| {
            declaration
                .checker
                .is_some_and(|c| c.schema == fln_checker::admit::ADMISSION_SCHEMA)
        }));
    }

    /// `Fixture.P : Prop` and `Fixture.self : ∀ (h : P), P := fun h => h`. The binder's
    /// style plays no part in typing, so a reading that flips it is still a declaration
    /// both seats accept: only comparing the two readings can see the flip (bead
    /// `franken_lean-z8j.1.14`).
    fn binder_declarations(style: BinderInfo) -> Vec<ConstantInfo> {
        let proposition = Name::from_components(["Fixture", "P"]);
        let theorem = Name::from_components(["Fixture", "self"]);
        let p = Expr::const_(proposition.clone(), Vec::new());
        let h = Name::from_components(["h"]);
        vec![
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: proposition,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                is_unsafe: false,
            }),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: theorem.clone(),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(h.clone(), p.clone(), p.clone(), style),
                },
                value: Expr::lam(
                    h,
                    p,
                    Expr::bvar(0).expect("index 0 is in range"),
                    BinderInfo::Default,
                ),
                all: vec![theorem],
            }),
        ]
    }

    fn council_halt(error: &OleanCheckError) -> String {
        let leaf = match error {
            OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                error, ..
            }) => error.as_ref(),
            OleanCheckError::Admission(error) => error,
            other => panic!("expected a council halt, got {other:?}"),
        };
        match leaf {
            EngineAdmissionError::CouncilHalted { summary } => summary.clone(),
            other => panic!("expected a council halt, got {other:?}"),
        }
    }

    #[test]
    fn the_checker_reads_every_fixture_as_the_primary_decodes_it() {
        let budget = super::CheckerExecutionLimits::default().decode;
        let mut artifacts: Vec<(String, Vec<u8>)> = [
            "Init.BinderNameHint.olean",
            "Init.SizeOfLemmas.olean",
            "Init.olean",
        ]
        .into_iter()
        .map(|name| (name.to_owned(), olean_fixture(name)))
        .collect();
        for (name, constants) in [
            ("standalone", standalone_declarations()),
            ("mutual", mutual_olean_declarations()),
            ("binder", binder_declarations(BinderInfo::InstImplicit)),
        ] {
            artifacts.push((name.to_owned(), standalone_olean(&constants)));
            for &version in super::OLEAN_ACCEPTED_VERSIONS {
                artifacts.push((
                    format!("{name} v{version}"),
                    framed_olean(&constants, &[], version),
                ));
            }
        }
        let mut compared = 0;
        for (name, bytes) in &artifacts {
            let decoded = decode_olean_artifact(bytes, OleanDecodeLimits::new(bytes.len()))
                .unwrap_or_else(|error| panic!("{name}: the primary decodes: {error}"));
            let readings = super::ArtifactReadings::new(&decoded.independent)
                .unwrap_or_else(|reason| panic!("{name}: {reason}"));
            assert_eq!(readings.0.len(), decoded.constants.len(), "{name}");
            for info in &decoded.constants {
                if let Some(
                    super::ReadingObjection::Differs(detail)
                    | super::ReadingObjection::Unprojected(detail),
                ) = readings.objection(info, budget)
                {
                    panic!("{name}: {detail}");
                }
                compared += 1;
            }
        }
        assert!(
            compared > 0,
            "a comparison over no declaration proves nothing"
        );
    }

    /// The decoder differential of bead `franken_lean-z8j.1.14`: every declaration of every
    /// module under the roots, decoded by `fln-olean` (what K1 judges) and read by the
    /// checker from the bytes, compared exactly as the council's checker seat compares them.
    /// Roots: `FLN_READING_DIFF_ROOTS` (`:`-separated `lib/lean` directories), else the
    /// pinned toolchain's. Prints a receipt; refuses on any difference or unread module.
    #[test]
    #[ignore = "walks a whole library; run in release with --ignored"]
    fn every_declaration_under_the_roots_reads_the_same_to_both_decoders() {
        use fln_hash::domain::{Domain, DomainHasher};
        use std::path::{Path, PathBuf};

        fn oleans(dir: &Path, out: &mut Vec<PathBuf>) {
            let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
                .unwrap_or_else(|error| panic!("cannot list {}: {error}", dir.display()))
                .map(|entry| entry.expect("a directory entry").path())
                .collect();
            entries.sort();
            for path in entries {
                if path.is_dir() {
                    oleans(&path, out);
                } else if path
                    .extension()
                    .is_some_and(|extension| extension == "olean")
                {
                    out.push(path);
                }
            }
        }

        let roots: Vec<PathBuf> = match std::env::var("FLN_READING_DIFF_ROOTS") {
            Ok(roots) => roots.split(':').map(PathBuf::from).collect(),
            Err(_) => vec![
                PathBuf::from(std::env::var("HOME").expect("HOME"))
                    .join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"),
            ],
        };
        let mut modules = Vec::new();
        for root in &roots {
            oleans(root, &mut modules);
        }
        assert!(!modules.is_empty(), "no .olean under {roots:?}");

        let budget = super::CheckerExecutionLimits::default().decode;
        let started = std::time::Instant::now();
        let mut reading_time = std::time::Duration::ZERO;
        let mut decode_time = std::time::Duration::ZERO;
        let mut receipt = DomainHasher::new(Domain::CacheKey);
        receipt.update(b"fln.reading-differential/1\0");
        let (mut parts, mut constants, mut agree) = (0_usize, 0_usize, 0_usize);
        let mut refused: Vec<String> = Vec::new();
        for path in &modules {
            let exported = std::fs::read(path).expect("readable part");
            let server_path = path.with_extension("olean.server");
            let private_path = path.with_extension("olean.private");
            let chain: Vec<Vec<u8>> = if server_path.is_file() && private_path.is_file() {
                vec![
                    exported,
                    std::fs::read(&server_path).expect("readable part"),
                    std::fs::read(&private_path).expect("readable part"),
                ]
            } else {
                vec![exported]
            };
            parts += chain.len();
            let total: usize = chain.iter().map(Vec::len).sum();
            let limits = OleanDecodeLimits::new(total);
            let timed = std::time::Instant::now();
            let decoded = match chain.as_slice() {
                [only] => decode_olean_artifact(only, limits),
                [exported, server, private] => {
                    super::decode_olean_module_artifacts(exported, server, private, limits)
                }
                _ => unreachable!("one part or three"),
            }
            .unwrap_or_else(|error| panic!("{}: the primary decodes: {error}", path.display()));
            decode_time += timed.elapsed();
            let slices: Vec<&[u8]> = chain.iter().map(Vec::as_slice).collect();
            let timed = std::time::Instant::now();
            let again = super::independent_reading(&slices, limits);
            reading_time += timed.elapsed();
            assert_eq!(
                again, decoded.independent,
                "the checker's reading is deterministic"
            );

            let label = path.display().to_string();
            receipt.update(&(label.len() as u64).to_le_bytes());
            receipt.update(label.as_bytes());
            let readings = match super::ArtifactReadings::new(&decoded.independent) {
                Ok(readings) => readings,
                Err(reason) => {
                    refused.push(format!("{label}: {reason}"));
                    continue;
                }
            };
            if let super::IndependentReading::Read(entries) = &decoded.independent {
                for (_, digest) in entries {
                    receipt.update(&digest.0);
                }
            }
            for info in &decoded.constants {
                constants += 1;
                match readings.objection(info, budget) {
                    None => agree += 1,
                    Some(
                        super::ReadingObjection::Differs(detail)
                        | super::ReadingObjection::Unprojected(detail),
                    ) => refused.push(format!("{label}: {detail}")),
                }
            }
        }
        println!(
            "reading-differential: roots {roots:?}; modules {}; parts {parts}; constants \
             {constants}; identical {agree}; refused {}; reading-set digest {}; elapsed {:.1}s; \
             decode with the reading {:.1}s, the checker's reading alone {:.1}s",
            modules.len(),
            refused.len(),
            receipt
                .finalize()
                .0
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>(),
            started.elapsed().as_secs_f64(),
            decode_time.as_secs_f64(),
            reading_time.as_secs_f64(),
        );
        assert!(
            refused.is_empty(),
            "{} declaration(s) or module(s) read differently:\n  {}",
            refused.len(),
            refused
                .iter()
                .take(20)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n  ")
        );
        assert_eq!(agree, constants);
    }

    #[test]
    fn a_planted_primary_misreading_of_a_binder_is_a_council_disagreement() {
        let written = binder_declarations(BinderInfo::Default);
        let bytes = standalone_olean(&written);
        let limits = OleanCheckLimits::new(bytes.len(), test_budget());
        let options = KVMap::new();
        let engine = Engine::from_environment(Environment::new());

        // Control, end to end from the bytes: the two readings agree and the council
        // admits. A defect in either decoder's binder reading fails here.
        let checked = engine.check_olean_artifact(&bytes, &options, limits);
        let Ok(Outcome::Complete(admitted)) = checked else {
            panic!("the faithful artifact must be admitted: {checked:?}");
        };
        let decoded = admitted.decoded.clone();
        assert_eq!(
            decoded.constants, written,
            "the primary reads what was written"
        );

        // The planted defect: the primary decodes the binder as implicit.
        let misread = binder_declarations(BinderInfo::Implicit);
        let mut planted = decoded.clone();
        planted.constants = misread.clone();
        let refusal = engine
            .check_decoded_olean(planted, &options, limits)
            .expect_err("a misread declaration must not be admitted");
        let summary = council_halt(&refusal);
        assert!(
            summary.contains("fln-checker's own reading") && summary.contains("Fixture.self"),
            "the halt must be the checker's reading objection: {summary}"
        );

        // Where nothing caught it before: judged on the primary's reading alone, as both
        // seats were, the misread declaration is accepted by K1 and the checker alike.
        let declarations: Vec<Declaration> = misread
            .iter()
            .map(|info| super::checked_olean_declaration(info).expect("a plain declaration"))
            .collect();
        assert!(
            matches!(
                engine.admit_declarations_unrooted(
                    &declarations,
                    &options,
                    limits.admission,
                    ReadingCheck::Unread,
                ),
                Ok(Outcome::Complete(_))
            ),
            "without the comparison both seats agree on the misreading"
        );

        // The other direction: the checker's reading is the one that differs.
        let mut checker_misread = decoded.clone();
        checker_misread.independent =
            super::independent_reading(&[&standalone_olean(&misread)], limits.decode);
        let refusal = engine
            .check_decoded_olean(checker_misread, &options, limits)
            .expect_err("readings that differ in either direction are not admitted");
        assert!(council_halt(&refusal).contains("Fixture.self"));

        // An artifact the checker could not read leaves it without an answer.
        let mut unread = decoded.clone();
        unread.independent = super::IndependentReading::Unread("planted".to_owned());
        assert!(matches!(
            engine.check_decoded_olean(unread, &options, limits),
            Ok(Outcome::Inconclusive(_))
        ));

        // A declaration no council reviews. Checked again, the module's constants are all
        // already present; a primary that misread a different binder as the admitted one
        // would report the module checked, and the checker's reading refuses it.
        let true_repeat = standalone_olean(&binder_declarations(BinderInfo::StrictImplicit));
        let mut present = decode_olean_artifact(&true_repeat, limits.decode).expect("decodes");
        present.constants = written.clone();
        match admitted
            .engine
            .check_decoded_olean(present, &options, limits)
        {
            Err(OleanCheckError::IndependentReadingDiffers { name, .. }) => {
                assert_eq!(name.to_display_string(), "Fixture.self");
            }
            other => panic!("an unreviewed misreading must be refused: {other:?}"),
        }
        assert!(matches!(
            admitted
                .engine
                .check_decoded_olean(decoded.clone(), &options, limits),
            Ok(Outcome::Complete(_))
        ));

        // A subsumed theorem repeat is renamed before its council; its reading is
        // compared as the artifact states it. The true repeat (strict implicit) rechecks;
        // the same bytes misread as implicit halt the repeat's council.
        let repeat = decode_olean_artifact(&true_repeat, limits.decode).expect("decodes");
        assert!(matches!(
            admitted
                .engine
                .check_decoded_olean(repeat.clone(), &options, limits),
            Ok(Outcome::Complete(_))
        ));
        let mut misread_repeat = repeat;
        misread_repeat.constants = misread;
        let refusal = admitted
            .engine
            .check_decoded_olean(misread_repeat, &options, limits)
            .expect_err("a misread repeat must not be counted as checked");
        assert!(council_halt(&refusal).contains("Fixture.self"));
    }

    #[test]
    fn standalone_olean_check_reconstructs_non_safe_mutual_definition_units() {
        let constants = mutual_olean_declarations();
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let outcome = engine
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("the complete non-safe mutual envelope reaches both checkers");
        let Outcome::Complete(checked) = outcome else {
            panic!("the mutual fixture must complete: {outcome:?}");
        };

        let names: Vec<String> = checked
            .declarations
            .iter()
            .map(|declaration| declaration.name.to_display_string())
            .collect();
        assert_eq!(
            names,
            [
                "Fixture.mutualBase",
                "Fixture.mutualLeft",
                "Fixture.mutualRight"
            ]
        );
        assert_eq!(checked.engine.environment().len(), 3);
        assert_eq!(checked.decoded.constants, constants);
        assert_eq!(
            checked.declarations[0]
                .checker
                .expect("release agreement")
                .ground,
            CheckerAdmissionGround::AxiomPreamble
        );
        assert_eq!(
            checked.declarations[2].checker, checked.declarations[1].checker,
            "one mutual authority transition reports its agreement on every member"
        );
        assert_eq!(
            checked.declarations[1]
                .checker
                .expect("release agreement")
                .ground,
            CheckerAdmissionGround::PartialQuarantine
        );
    }

    /// Bead fln-r0yh: Mathlib's `compile_inductive` admits its compiled
    /// recursors as one `mutualDefnDecl` whose members carry the inductive's
    /// `all` (`{ rv with .. }`), never their own names. Such definitions are
    /// grouped by that `all` and safety: a mutually recursive pair and a
    /// self-recursive singleton each check as the block they were admitted as,
    /// and definitions of different safety are never merged.
    #[test]
    fn standalone_olean_check_groups_definitions_whose_all_names_a_recursor_block() {
        let recursor_block = vec![Name::from_components(["Fixture", "Tree"])];
        let mut pair = mutual_olean_declarations();
        for info in &mut pair[..2] {
            let ConstantInfo::Defn(definition) = info else {
                panic!("the first two fixture rows are mutual definitions")
            };
            definition.all = recursor_block.clone();
        }
        let base = Name::from_components(["Fixture", "mutualBase"]);
        let lone = Name::from_components(["Fixture", "compiledRec"]);
        pair.push(ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: lone.clone(),
                level_params: Vec::new(),
                type_: Expr::const_(base.clone(), Vec::new()),
            },
            value: Expr::const_(lone.clone(), Vec::new()),
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Partial,
            all: vec![Name::from_components(["Fixture", "List"])],
        }));
        let bytes = standalone_olean(&pair);
        let outcome = Engine::from_environment(Environment::new())
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("definitions carrying their recursor block's `all` reach both checkers");
        let Outcome::Complete(checked) = outcome else {
            panic!("the compiled-recursor fixture must complete: {outcome:?}");
        };
        assert_eq!(checked.engine.environment().len(), 4);
        assert_eq!(checked.decoded.constants, pair);
        let checker_of = |name: &str| {
            checked
                .declarations
                .iter()
                .find(|declaration| declaration.name.to_display_string() == name)
                .and_then(|declaration| declaration.checker)
                .expect("every row is reported under release policy")
        };
        assert_eq!(
            checker_of("Fixture.mutualLeft"),
            checker_of("Fixture.mutualRight"),
            "the mutually recursive pair is one authority transition"
        );
        assert_eq!(
            checker_of("Fixture.compiledRec").ground,
            CheckerAdmissionGround::PartialQuarantine
        );

        // A different `all` is a different admission: a pair referring to each
        // other across two `all` lists is a dependency cycle between two units,
        // refused as unplannable rather than admitted as a block nobody built.
        let mut crossed = pair.clone();
        let ConstantInfo::Defn(left) = &mut crossed[1] else {
            panic!("the second fixture row is the left mutual definition")
        };
        left.all = vec![Name::from_components(["Fixture", "Other"])];
        let bytes = standalone_olean(&crossed);
        assert!(
            matches!(
                Engine::from_environment(Environment::new()).check_olean_artifact(
                    &bytes,
                    &KVMap::new(),
                    OleanCheckLimits::new(bytes.len(), test_budget()),
                ),
                Err(OleanCheckError::DependencyCycle { .. })
            ),
            "definitions with different `all` lists are never merged into one block"
        );

        // A definition whose `all` names itself keeps the ordinary envelope, even
        // when another definition's foreign `all` names it too: the two are not
        // one block unless their own records say so.
        let mut self_named = pair.clone();
        let left_name = Name::from_components(["Fixture", "mutualLeft"]);
        for info in &mut self_named[..2] {
            let ConstantInfo::Defn(definition) = info else {
                panic!("the first two fixture rows are mutual definitions")
            };
            definition.all = vec![left_name.clone()];
        }
        let bytes = standalone_olean(&self_named);
        assert!(
            matches!(
                Engine::from_environment(Environment::new()).check_olean_artifact(
                    &bytes,
                    &KVMap::new(),
                    OleanCheckLimits::new(bytes.len(), test_budget()),
                ),
                Err(OleanCheckError::DependencyCycle { .. })
            ),
            "a self-named definition is not absorbed into a foreign group"
        );

        // Different safety under one `all` is not one admission (the pin's
        // `add_mutual` refuses a block that mixes safeties): given closed
        // bodies, the partial and the unsafe definition each check alone.
        let witness = Name::from_components(["Fixture", "baseWitness"]);
        let mut mixed = pair.clone();
        for (position, info) in mixed[..2].iter_mut().enumerate() {
            let ConstantInfo::Defn(definition) = info else {
                panic!("the first two fixture rows are mutual definitions")
            };
            definition.value = Expr::const_(witness.clone(), Vec::new());
            if position == 1 {
                definition.safety = DefinitionSafety::Unsafe;
            }
        }
        mixed.push(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: witness,
                level_params: Vec::new(),
                type_: Expr::const_(base, Vec::new()),
            },
            is_unsafe: false,
        }));
        let bytes = standalone_olean(&mixed);
        let outcome = Engine::from_environment(Environment::new())
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("a partial and an unsafe definition sharing one `all` are two units");
        assert!(
            matches!(outcome, Outcome::Complete(_)),
            "mixed safety must not be merged into one refused block: {outcome:?}"
        );
    }

    #[test]
    fn standalone_olean_check_retains_acyclic_multi_name_body_metadata() {
        let proposition = Name::from_components(["Fixture", "Metadata", "P"]);
        let witness = Name::from_components(["Fixture", "Metadata", "p"]);
        let definition_left = Name::from_components(["Fixture", "Metadata", "defLeft"]);
        let definition_right = Name::from_components(["Fixture", "Metadata", "defRight"]);
        let theorem_left = Name::from_components(["Fixture", "Metadata", "thmLeft"]);
        let theorem_right = Name::from_components(["Fixture", "Metadata", "thmRight"]);
        let opaque_left = Name::from_components(["Fixture", "Metadata", "opaqueLeft"]);
        let opaque_right = Name::from_components(["Fixture", "Metadata", "opaqueRight"]);
        let definition_members = vec![definition_left.clone(), definition_right.clone()];
        let theorem_members = vec![theorem_left.clone(), theorem_right.clone()];
        let opaque_members = vec![opaque_left.clone(), opaque_right.clone()];
        let proposition_expr = Expr::const_(proposition.clone(), Vec::new());
        let witness_expr = Expr::const_(witness.clone(), Vec::new());
        let constants = vec![
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: definition_right.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: Expr::const_(definition_left.clone(), Vec::new()),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: definition_members.clone(),
            }),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: theorem_right.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr.clone(),
                all: theorem_members.clone(),
            }),
            ConstantInfo::Opaque(OpaqueVal {
                base: ConstantVal {
                    name: opaque_right.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr.clone(),
                is_unsafe: false,
                all: opaque_members.clone(),
            }),
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: definition_left.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr.clone(),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: definition_members.clone(),
            }),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: theorem_left.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr.clone(),
                all: theorem_members.clone(),
            }),
            ConstantInfo::Opaque(OpaqueVal {
                base: ConstantVal {
                    name: opaque_left.clone(),
                    level_params: Vec::new(),
                    type_: proposition_expr.clone(),
                },
                value: witness_expr,
                is_unsafe: false,
                all: opaque_members.clone(),
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: witness,
                    level_params: Vec::new(),
                    type_: proposition_expr,
                },
                is_unsafe: false,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: proposition,
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                is_unsafe: false,
            }),
        ];
        let bytes = standalone_olean(&constants);
        let outcome = Engine::from_environment(Environment::new())
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("acyclic multi-name body rows reach both checkers");
        let Outcome::Complete(checked) = outcome else {
            panic!("the metadata fixture must complete: {outcome:?}");
        };
        assert_eq!(checked.declarations.len(), constants.len());
        assert_eq!(checked.engine.environment().len(), constants.len());
        assert!(checked.declarations.iter().all(|declaration| {
            declaration
                .checker
                .is_some_and(|c| c.schema == fln_checker::admit::ADMISSION_SCHEMA)
        }));

        let environment = checked.engine.environment();
        assert!(matches!(
            environment.find(&definition_left),
            Some(ConstantInfo::Defn(value)) if value.all == definition_members
        ));
        assert!(matches!(
            environment.find(&definition_right),
            Some(ConstantInfo::Defn(value)) if value.all == definition_members
        ));
        assert!(matches!(
            environment.find(&theorem_left),
            Some(ConstantInfo::Thm(value)) if value.all == theorem_members
        ));
        assert!(matches!(
            environment.find(&theorem_right),
            Some(ConstantInfo::Thm(value)) if value.all == theorem_members
        ));
        assert!(matches!(
            environment.find(&opaque_left),
            Some(ConstantInfo::Opaque(value)) if value.all == opaque_members
        ));
        assert!(matches!(
            environment.find(&opaque_right),
            Some(ConstantInfo::Opaque(value)) if value.all == opaque_members
        ));
    }

    #[test]
    fn standalone_olean_check_refuses_malformed_or_rejected_mutual_units_atomically() {
        let engine = Engine::from_environment(Environment::new());
        let limits_for = |bytes: &[u8]| OleanCheckLimits::new(bytes.len(), test_budget());

        let mut mismatched = mutual_olean_declarations();
        let ConstantInfo::Defn(right) = &mut mismatched[0] else {
            panic!("the fixture's first row is the right mutual definition")
        };
        right.all.reverse();
        let bytes = standalone_olean(&mismatched);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::MutualEnvelopeUnsupported { ref name, .. })
                if name == &Name::from_components(["Fixture", "mutualRight"])
        ));

        let mut missing = mutual_olean_declarations();
        missing.remove(1);
        let bytes = standalone_olean(&missing);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::MutualEnvelopeUnsupported { .. })
        ));

        let mut mixed = mutual_olean_declarations();
        let left = Name::from_components(["Fixture", "mutualLeft"]);
        mixed[1] = ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: left,
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        });
        let bytes = standalone_olean(&mixed);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::MutualEnvelopeUnsupported { .. })
        ));

        let mut duplicate = mutual_olean_declarations();
        let ConstantInfo::Defn(right) = &mut duplicate[0] else {
            panic!("the fixture's first row is the right mutual definition")
        };
        right.all[1] = right.all[0].clone();
        let bytes = standalone_olean(&duplicate);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::MutualEnvelopeUnsupported { .. })
        ));

        let mut safe = mutual_olean_declarations();
        for info in &mut safe[..2] {
            let ConstantInfo::Defn(definition) = info else {
                panic!("the first two fixture rows are mutual definitions")
            };
            definition.safety = DefinitionSafety::Safe;
        }
        let bytes = standalone_olean(&safe);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::DependencyCycle { declarations })
                if declarations.len() == 2
                    && declarations.contains(&Name::from_components(["Fixture", "mutualLeft"]))
                    && declarations.contains(&Name::from_components(["Fixture", "mutualRight"]))
        ));

        let bounded = mutual_olean_declarations();
        let bytes = standalone_olean(&bounded);
        let mut limits = limits_for(&bytes);
        limits.max_dependency_presentations = 0;
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits),
            Err(OleanCheckError::DependencyPresentationLimit {
                observed: 1,
                limit: 0
            })
        ));

        let cycle_left = Name::from_components(["Fixture", "cycleLeft"]);
        let cycle_right = Name::from_components(["Fixture", "cycleRight"]);
        let unbound_cycle = [
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: cycle_left.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                value: Expr::const_(cycle_right.clone(), Vec::new()),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Partial,
                all: vec![cycle_left.clone()],
            }),
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: cycle_right.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::zero()),
                },
                value: Expr::const_(cycle_left.clone(), Vec::new()),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Partial,
                all: vec![cycle_right.clone()],
            }),
        ];
        let bytes = standalone_olean(&unbound_cycle);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::DependencyCycle { declarations })
                if declarations == vec![cycle_left, cycle_right]
        ));

        let mut rejected = mutual_olean_declarations();
        let ConstantInfo::Defn(right) = &mut rejected[0] else {
            panic!("the fixture's first row is the right mutual definition")
        };
        right.value = Expr::sort(Level::zero());
        let bytes = standalone_olean(&rejected);
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), limits_for(&bytes)),
            Err(OleanCheckError::Admission(
                EngineAdmissionError::BatchDeclaration { index: 1, .. }
            ))
        ));
        assert!(engine.environment().is_empty());
    }

    #[test]
    fn standalone_olean_check_is_atomic_on_kernel_rejection() {
        let mut constants = standalone_declarations();
        let ConstantInfo::Thm(theorem) = &mut constants[0] else {
            panic!("fixture starts with its theorem")
        };
        theorem.value = Expr::sort(Level::zero());
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let result = engine.check_olean_artifact(
            &bytes,
            &KVMap::new(),
            OleanCheckLimits::new(bytes.len(), test_budget()),
        );

        assert!(matches!(
            result,
            Err(OleanCheckError::Admission(
                EngineAdmissionError::BatchDeclaration { index: 2, .. }
            ))
        ));
        assert_eq!(
            engine.environment().len(),
            0,
            "a failed batch cannot expose its two successful prefixes"
        );
    }

    #[test]
    fn standalone_olean_check_refuses_unresolved_imports_and_incomplete_units() {
        let reference = olean_with_imports(
            &[],
            &[OleanModuleImport {
                module: Name::from_components(["Fixture", "Missing"]),
                import_all: false,
                is_exported: false,
                is_meta: false,
            }],
        );
        let engine = Engine::from_environment(Environment::new());
        let imported = engine.check_olean_artifact(
            &reference,
            &KVMap::new(),
            OleanCheckLimits::new(reference.len(), test_budget()),
        );
        assert!(matches!(
            imported,
            Err(OleanCheckError::ImportsRequireResolver { ref imports }) if !imports.is_empty()
        ));

        let quotient_name = Name::from_components(["Fixture", "Quot"]);
        let quotient = ConstantInfo::Quot(QuotVal {
            base: ConstantVal {
                name: quotient_name.clone(),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            kind: QuotKind::Type,
        });
        let bytes = standalone_olean(&[quotient]);
        assert!(matches!(
            engine.check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            ),
            Err(OleanCheckError::QuotientEnvelopeUnsupported { ref names })
                if names == &vec![quotient_name]
        ));
    }

    #[test]
    fn standalone_olean_check_reconstructs_the_quotient_authority_unit() {
        let mut constants = quotient_declarations();
        constants.rotate_left(2);
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(equality_environment());
        let checked = engine
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("the fixed quotient envelope is reconstructible")
            .into_complete()
            .expect("both checkers complete the fixed quotient judgment");

        assert_eq!(checked.declarations.len(), 4);
        assert!(checked.declarations.iter().all(|declaration| {
            declaration
                .checker
                .is_some_and(|c| c.ground == CheckerAdmissionGround::QuotientPrimitiveChecked)
        }));
        for name in [
            Name::from_components(["Quot"]),
            Name::from_components(["Quot", "mk"]),
            Name::from_components(["Quot", "lift"]),
            Name::from_components(["Quot", "ind"]),
        ] {
            assert!(checked.engine.environment().contains(&name));
            assert!(!engine.environment().contains(&name));
        }

        let mut candidate_only = EngineAdmissionLimits::new(test_budget());
        candidate_only.checker.environment = fln_checker::environment::EnvironmentBudget::new(
            u64::MAX,
            1,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        );
        let retained = checked
            .engine
            .admit_declaration(
                typed_axiom("AfterColor", Expr::sort(Level::zero())),
                &KVMap::new(),
                candidate_only,
            )
            .expect("the retained four-row checker block leaves one row for its consumer")
            .into_complete()
            .expect("the follower admission answers completely");
        assert!(
            retained
                .engine
                .environment()
                .contains(&Name::from_components(["AfterColor"]))
        );

        let uncached = Engine::from_environment(checked.engine.environment().clone());
        assert!(matches!(
            uncached.admit_declaration(
                typed_axiom("UncachedAfterColor", Expr::sort(Level::zero())),
                &KVMap::new(),
                candidate_only,
            ),
            Err(EngineAdmissionError::CouncilNoAnswer { .. })
        ));
        assert!(
            !uncached
                .environment()
                .contains(&Name::from_components(["UncachedAfterColor"]))
        );
    }

    #[test]
    fn standalone_olean_check_reconstructs_a_nullary_inductive_authority_unit() {
        let constants = enumeration_declarations(BinderInfo::Implicit);
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let checked = engine
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("the complete inductive envelope is reconstructible")
            .into_complete()
            .expect("K1 and the independent inductive judgment complete");

        assert_eq!(checked.declarations.len(), 4);
        assert!(checked.declarations.iter().all(|declaration| {
            declaration
                .checker
                .is_some_and(|c| c.ground == CheckerAdmissionGround::InductiveNonrecursiveChecked)
        }));
        for name in [
            Name::from_components(["Fixture", "Color"]),
            Name::from_components(["Fixture", "Color", "red"]),
            Name::from_components(["Fixture", "Color", "blue"]),
            Name::from_components(["Fixture", "Color", "rec"]),
        ] {
            assert!(checked.engine.environment().contains(&name));
            assert!(!engine.environment().contains(&name));
        }
    }

    #[test]
    fn standalone_olean_check_reconstructs_dependent_nonrecursive_fields() {
        let constants = dependent_field_inductive_declarations();
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let checked = engine
            .check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            )
            .expect("the complete dependent-field inductive is reconstructible")
            .into_complete()
            .expect("K1 and the independent field-bearing judgment complete");

        assert_eq!(checked.declarations.len(), 3);
        assert!(checked.declarations.iter().all(|declaration| {
            declaration
                .checker
                .is_some_and(|c| c.ground == CheckerAdmissionGround::InductiveNonrecursiveChecked)
        }));
        for name in [
            Name::from_components(["Fixture", "Witness"]),
            Name::from_components(["Fixture", "Witness", "mk"]),
            Name::from_components(["Fixture", "Witness", "rec"]),
        ] {
            assert!(checked.engine.environment().contains(&name));
            assert!(!engine.environment().contains(&name));
        }

        let mut exhausted_limits = OleanCheckLimits::new(bytes.len(), test_budget());
        exhausted_limits.admission.checker.environment =
            fln_checker::environment::EnvironmentBudget::new(0, 0, 0, 0, 0, 0);
        let exhausted_engine = Engine::from_environment(Environment::new());
        assert!(matches!(
            exhausted_engine.check_olean_artifact(&bytes, &KVMap::new(), exhausted_limits,),
            Err(OleanCheckError::Admission(
                EngineAdmissionError::BatchDeclaration { .. }
            ))
        ));
        assert!(
            exhausted_engine.environment().is_empty(),
            "checker staging exhaustion cannot publish any K1 prefix"
        );
    }

    #[test]
    fn enumeration_envelope_and_checker_nonanswers_are_failure_atomic() {
        let mut incomplete = enumeration_declarations(BinderInfo::Implicit);
        incomplete.pop();
        let bytes = standalone_olean(&incomplete);
        let engine = Engine::from_environment(Environment::new());
        assert!(matches!(
            engine.check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            ),
            Err(OleanCheckError::InductiveEnvelopeUnsupported { .. })
        ));
        assert!(engine.environment().is_empty());

        let constants = enumeration_declarations(BinderInfo::Implicit);
        let constant_count = constants.len();
        let mut types = Vec::new();
        let mut constructors = Vec::new();
        let mut recursors = Vec::new();
        for constant in constants {
            match constant {
                ConstantInfo::Induct(value) => types.push(value),
                ConstantInfo::Ctor(value) => constructors.push(value),
                ConstantInfo::Rec(value) => recursors.push(value),
                _ => {}
            }
        }
        assert_eq!(
            types.len() + constructors.len() + recursors.len(),
            constant_count,
            "the enumeration fixture must contain only inductive authority rows"
        );
        constructors.sort_by_key(|constructor| constructor.cidx);
        let declaration = Declaration::Inductive(fln_kernel::InductiveBlock {
            types,
            ctors: constructors,
            recursors,
        });
        let mut limits = EngineAdmissionLimits::new(test_budget());
        limits.checker.admission.conversion.quick.max_comparisons = 0;
        let result = engine.admit_declaration(declaration, &KVMap::new(), limits);
        assert!(
            matches!(result, Err(EngineAdmissionError::CouncilNoAnswer { .. })),
            "checker exhaustion is a council non-answer, not a halt, got {result:?}"
        );
        assert!(engine.environment().is_empty());
    }

    #[test]
    fn malformed_quotient_unit_is_atomic_and_checker_exhaustion_is_not_rejection() {
        let mut malformed = quotient_declarations();
        let lift = malformed
            .get_mut(2)
            .and_then(|constant| match constant {
                ConstantInfo::Quot(value) => Some(value),
                _ => None,
            })
            .expect("fixture row 2 must be Quot.lift");
        lift.base.type_ = Expr::sort(Level::zero());
        let bytes = standalone_olean(&malformed);
        let engine = Engine::from_environment(equality_environment());
        assert!(matches!(
            engine.check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            ),
            Err(OleanCheckError::Admission(
                EngineAdmissionError::BatchDeclaration { index: 0, .. }
            ))
        ));
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["Quot"]))
        );

        let quotient_rows: Option<Vec<_>> = quotient_declarations()
            .into_iter()
            .map(|constant| match constant {
                ConstantInfo::Quot(value) => Some(value),
                _ => None,
            })
            .collect();
        let declaration = Declaration::Quotient(
            quotient_rows.expect("the quotient fixture must contain only quotient rows"),
        );
        let mut limits = EngineAdmissionLimits::new(test_budget());
        limits.checker.admission.conversion.quick.max_comparisons = 0;
        assert!(matches!(
            engine.admit_declaration(declaration, &KVMap::new(), limits),
            Err(EngineAdmissionError::CouncilNoAnswer { .. })
        ));
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["Quot"]))
        );
    }

    #[test]
    fn standalone_olean_check_preserves_decode_and_planning_resource_refusals() {
        let constants = standalone_declarations();
        let bytes = standalone_olean(&constants);
        let engine = Engine::from_environment(Environment::new());
        let too_small = engine.check_olean_artifact(
            &bytes,
            &KVMap::new(),
            OleanCheckLimits::new(bytes.len() - 1, test_budget()),
        );
        assert!(matches!(
            too_small,
            Err(OleanCheckError::Decode(
                OleanDecodeError::ArtifactTooLarge { .. }
            ))
        ));

        let mut planning = OleanCheckLimits::new(bytes.len(), test_budget());
        planning.max_dependency_presentations = 0;
        assert!(matches!(
            engine.check_olean_artifact(&bytes, &KVMap::new(), planning),
            Err(OleanCheckError::DependencyPresentationLimit {
                observed: 1,
                limit: 0
            })
        ));
    }

    #[test]
    fn module_system_public_part_is_refused_before_stripped_bodies_reach_admission() {
        let bytes = olean_fixture("Init.BinderNameHint.olean");
        let decoded = decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len()))
            .expect("the exported module part remains inspectable on its own");
        assert!(decoded.module.is_module, "fixture must require companions");
        assert!(!decoded.companion_parts_loaded);

        let engine = Engine::from_environment(Environment::new());
        assert!(matches!(
            engine.check_olean_artifact(
                &bytes,
                &KVMap::new(),
                OleanCheckLimits::new(bytes.len(), test_budget()),
            ),
            Err(OleanCheckError::MissingCompanionParts {
                module: None,
                missing_server: true,
                missing_private: true,
            })
        ));
    }

    #[test]
    fn closed_olean_module_set_resolves_imports_in_deterministic_order() {
        let constants = standalone_declarations();
        let base_name = Name::from_components(["Fixture", "Base"]);
        let child_name = Name::from_components(["Fixture", "Child"]);
        let import = OleanModuleImport {
            module: base_name.clone(),
            import_all: false,
            is_exported: false,
            is_meta: false,
        };
        let base = standalone_olean(&constants[2..]);
        let child = olean_with_imports(&constants[..2], &[import]);
        let inputs = [
            OleanModuleInput {
                name: &child_name,
                artifact: &child,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &base_name,
                artifact: &base,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let engine = Engine::from_environment(Environment::new());
        let checked = engine
            .check_olean_modules(
                &inputs,
                &KVMap::new(),
                OleanCheckLimits::new(base.len() + child.len(), test_budget()),
            )
            .expect("the closed import graph reaches admission");
        let Outcome::Complete(checked) = checked else {
            panic!("the closed import graph must complete: {checked:?}")
        };

        assert_eq!(checked.modules.len(), 2);
        assert_eq!(checked.modules[0].name, base_name);
        assert_eq!(checked.modules[1].name, child_name);
        assert_eq!(checked.modules[0].declarations.len(), 1);
        assert_eq!(checked.modules[1].declarations.len(), 2);
        assert_eq!(checked.engine.environment().len(), 3);
        assert_eq!(
            checked.modules[0].result_logical_root,
            checked.modules[1].base_logical_root
        );
        assert_ne!(checked.base_logical_root, checked.result_logical_root);
    }

    #[test]
    fn closed_olean_module_set_refuses_missing_imports_cycles_and_aggregate_exhaustion() {
        let base_name = Name::from_components(["Fixture", "Base"]);
        let child_name = Name::from_components(["Fixture", "Child"]);
        let import_base = OleanModuleImport {
            module: base_name.clone(),
            import_all: false,
            is_exported: false,
            is_meta: false,
        };
        let child = olean_with_imports(&[], &[import_base]);
        let engine = Engine::from_environment(Environment::new());
        let child_only = [OleanModuleInput {
            name: &child_name,
            artifact: &child,
            server_artifact: None,
            private_artifact: None,
        }];
        assert!(matches!(
            engine.check_olean_modules(
                &child_only,
                &KVMap::new(),
                OleanCheckLimits::new(child.len(), test_budget()),
            ),
            Err(OleanCheckError::MissingModuleImports { module, imports })
                if module == child_name && imports == vec![base_name.clone()]
        ));

        let import_child = OleanModuleImport {
            module: child_name.clone(),
            import_all: false,
            is_exported: false,
            is_meta: false,
        };
        let base = olean_with_imports(&[], &[import_child]);
        let cycle = [
            OleanModuleInput {
                name: &base_name,
                artifact: &base,
                server_artifact: None,
                private_artifact: None,
            },
            OleanModuleInput {
                name: &child_name,
                artifact: &child,
                server_artifact: None,
                private_artifact: None,
            },
        ];
        assert!(matches!(
            engine.check_olean_modules(
                &cycle,
                &KVMap::new(),
                OleanCheckLimits::new(base.len() + child.len(), test_budget()),
            ),
            Err(OleanCheckError::ModuleImportCycle { modules }) if modules.len() == 2
        ));

        let mut exhausted = OleanCheckLimits::new(base.len() + child.len(), test_budget());
        exhausted.max_total_bytes = base.len() + child.len() - 1;
        assert!(matches!(
            engine.check_olean_modules(&cycle, &KVMap::new(), exhausted),
            Err(OleanCheckError::TotalBytesLimit { .. })
        ));
    }

    fn fixture_name(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn fixture_constant(text: &str) -> Expr {
        Expr::const_(fixture_name(text), Vec::new())
    }

    fn fixture_imports(names: &[&str]) -> Vec<OleanModuleImport> {
        names
            .iter()
            .map(|text| OleanModuleImport {
                module: fixture_name(text),
                import_all: false,
                is_exported: false,
                is_meta: false,
            })
            .collect()
    }

    fn fixture_axiom(text: &str, type_: Expr) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: fixture_name(text),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        })
    }

    /// A theorem of `Fixture.P`.
    fn fixture_theorem(text: &str, value: Expr) -> ConstantInfo {
        ConstantInfo::Thm(TheoremVal {
            base: ConstantVal {
                name: fixture_name(text),
                level_params: Vec::new(),
                type_: fixture_constant("Fixture.P"),
            },
            value,
            all: Vec::new(),
        })
    }

    /// A closed set shaped so the scheduled door must reassemble serial rows:
    /// siblings `B`, `C` and `E` import only `A`, so each checks its own copy of a
    /// name the serial door meets after an earlier sibling's (`t` identical, `s` the
    /// same statement with another proof, the axiom `q` identical), and `D` imports
    /// `B` and `C` and repeats `t` inside its own closure.
    fn sibling_repeat_module_set() -> Vec<(Name, Vec<u8>)> {
        let witness = || fixture_constant("Fixture.p");
        let detour = Expr::app(
            Expr::lam(
                fixture_name("h"),
                fixture_constant("Fixture.P"),
                Expr::bvar(0).expect("test bound variable is in range"),
                BinderInfo::Default,
            ),
            witness(),
        );
        let module = |name: &str, constants: &[ConstantInfo], imports: &[&str]| {
            (
                fixture_name(name),
                olean_with_imports(constants, &fixture_imports(imports)),
            )
        };
        vec![
            module(
                "Fixture.A",
                &[
                    fixture_axiom("Fixture.P", Expr::sort(Level::zero())),
                    fixture_axiom("Fixture.p", fixture_constant("Fixture.P")),
                ],
                &[],
            ),
            module(
                "Fixture.B",
                &[
                    fixture_theorem("Fixture.t", witness()),
                    fixture_theorem("Fixture.s", witness()),
                ],
                &["Fixture.A"],
            ),
            module(
                "Fixture.C",
                &[
                    fixture_theorem("Fixture.t", witness()),
                    fixture_theorem("Fixture.s", detour),
                    fixture_axiom("Fixture.q", fixture_constant("Fixture.P")),
                ],
                &["Fixture.A"],
            ),
            module(
                "Fixture.D",
                &[
                    fixture_theorem("Fixture.t", witness()),
                    fixture_theorem("Fixture.u", fixture_constant("Fixture.s")),
                ],
                &["Fixture.B", "Fixture.C"],
            ),
            module(
                "Fixture.E",
                &[fixture_axiom("Fixture.q", fixture_constant("Fixture.P"))],
                &["Fixture.A"],
            ),
        ]
    }

    fn fixture_inputs(set: &[(Name, Vec<u8>)]) -> Vec<OleanModuleInput<'_>> {
        // Reversed, so input order and the serial order disagree.
        set.iter()
            .rev()
            .map(|(name, artifact)| OleanModuleInput {
                name,
                artifact,
                server_artifact: None,
                private_artifact: None,
            })
            .collect()
    }

    fn fixture_jobs(threads: usize) -> super::OleanFrontierJobs {
        super::OleanFrontierJobs {
            threads: std::num::NonZeroUsize::new(threads).expect("a positive thread count"),
            worker_stack_bytes: 2 * 1024 * 1024,
        }
    }

    #[derive(Clone, Copy)]
    enum MemoryRetryControl {
        Accept,
        ReadingIndexRefusal,
        RefuseAgain,
        InvalidProof,
    }

    /// The real frontier scheduler, decoder, K1 and independent checker over a
    /// diamond import graph. Only the first worker-boundary memory refusals are
    /// planted. B and C overlap; E is ready behind them, and D needs both.
    fn run_frontier_memory_retry(control: MemoryRetryControl, threads: usize) {
        use super::{OleanFrontierEvent, OleanModuleVerdict};
        use std::collections::{BTreeMap, BTreeSet};
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Barrier, Mutex};

        let module = |name: &str, constants: &[ConstantInfo], imports: &[&str]| {
            (
                fixture_name(name),
                olean_with_imports(constants, &fixture_imports(imports)),
            )
        };
        let set = vec![
            module(
                "Fixture.A",
                &[
                    fixture_axiom("Fixture.P", Expr::sort(Level::zero())),
                    fixture_axiom("Fixture.p", fixture_constant("Fixture.P")),
                ],
                &[],
            ),
            module(
                "Fixture.B",
                &[fixture_theorem(
                    "Fixture.h",
                    if matches!(control, MemoryRetryControl::InvalidProof) {
                        Expr::sort(Level::zero())
                    } else {
                        fixture_constant("Fixture.p")
                    },
                )],
                &["Fixture.A"],
            ),
            module(
                "Fixture.C",
                &[fixture_theorem("Fixture.q", fixture_constant("Fixture.p"))],
                &["Fixture.A"],
            ),
            module(
                "Fixture.D",
                &[fixture_theorem(
                    "Fixture.child",
                    fixture_constant("Fixture.h"),
                )],
                &["Fixture.B", "Fixture.C"],
            ),
            module(
                "Fixture.E",
                &[fixture_axiom(
                    "Fixture.other",
                    fixture_constant("Fixture.P"),
                )],
                &["Fixture.A"],
            ),
        ];
        let inputs = fixture_inputs(&set);
        let limits = OleanCheckLimits::new(set.iter().map(|(_, b)| b.len()).sum(), test_budget());
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let active = AtomicUsize::new(0);
        let rendezvous = Barrier::new(2);
        let attempts = Mutex::new(BTreeMap::<Name, usize>::new());
        let artifacts = Mutex::new(BTreeMap::<Name, super::DecodedOlean>::new());
        let mut retrying = None;
        let mut retries = Vec::new();
        let mut settled = BTreeSet::new();
        let mut decided = Vec::new();

        struct Active<'a>(&'a AtomicUsize);
        impl Drop for Active<'_> {
            fn drop(&mut self) {
                self.0.fetch_sub(1, Ordering::SeqCst);
            }
        }
        let frontier = engine
            .check_olean_frontier_using(
                &inputs,
                limits,
                fixture_jobs(threads),
                &mut |event| match event {
                    OleanFrontierEvent::Started { .. } => {
                        assert!(
                            retrying.is_none(),
                            "a fresh job overlapped an isolated retry"
                        );
                    }
                    OleanFrontierEvent::Retrying {
                        module, previous, ..
                    } => {
                        assert_eq!(active.load(Ordering::SeqCst), 0, "workers must drain first");
                        assert!(retrying.replace(module.clone()).is_none());
                        assert!(matches!(
                            previous.first_refusal.cause,
                            fln_core::outcome::InconclusiveCause::DependencyUnavailable { .. }
                        ));
                        retries.push(module.clone());
                    }
                    OleanFrontierEvent::Settled { row, .. } => {
                        assert!(
                            settled.insert(row.name.clone()),
                            "one settled row per module"
                        );
                        if retrying.as_ref() == Some(&row.name) {
                            retrying = None;
                        }
                    }
                    OleanFrontierEvent::Decided { row, .. } => decided.push(row.name.clone()),
                },
                &|job| {
                    active.fetch_add(1, Ordering::SeqCst);
                    let _active = Active(&active);
                    let attempt = {
                        let mut attempts = attempts.lock().expect("attempt log lock");
                        let at = attempts.entry(job.name.clone()).or_default();
                        *at += 1;
                        *at
                    };
                    {
                        let mut artifacts = artifacts.lock().expect("artifact log lock");
                        if let Some(first) = artifacts.get(&job.name) {
                            assert_eq!(
                                first, &job.artifact,
                                "retry decodes the same full artifact"
                            );
                        } else {
                            artifacts.insert(job.name.clone(), job.artifact.clone());
                        }
                    }
                    let memory_root = matches!(
                        job.name.to_display_string().as_str(),
                        "Fixture.B" | "Fixture.C"
                    );
                    if memory_root && attempt == 1 && threads > 1 {
                        rendezvous.wait();
                    }
                    if memory_root && attempt == 1
                        || (job.name == fixture_name("Fixture.B")
                            && matches!(control, MemoryRetryControl::RefuseAgain))
                    {
                        let index = job.index;
                        if matches!(control, MemoryRetryControl::ReadingIndexRefusal) {
                            let started = std::time::Instant::now();
                            let error = super::ArtifactReadings::new_with_reserve(
                                &job.artifact.independent,
                                // Produce a real TryReserveError without asking
                                // the host to consume an enormous allocation.
                                |readings, _| readings.try_reserve(usize::MAX),
                            )
                            .err()
                            .expect("the reading index reservation is refused");
                            let error = error
                                .into_nonanswer::<()>()
                                .expect_err("a reading-index allocation stays a typed check error");
                            assert!(matches!(&error, OleanCheckError::AllocationFailure {
                                resource: ".olean independent checker readings",
                                requested,
                            } if *requested == job.artifact.constants.len()));
                            let host_memory_refusal = super::olean_host_memory_refusal(&error);
                            assert!(host_memory_refusal);
                            drop(job);
                            return super::FrontierDone {
                                index,
                                host_memory_refusal,
                                verdict: super::frontier_error_verdict(error),
                                accepted: None,
                                engine: None,
                                elapsed: started.elapsed(),
                                retained: None,
                                memory: super::OleanFrontierMemoryAttribution::default(),
                                policy_summary: super::CheckerPolicySummary::empty(
                                    super::VerificationPolicy::Release,
                                ),
                            };
                        }
                        drop(job);
                        return super::frontier_guarded(
                            index,
                            false,
                            std::time::Instant::now(),
                            || {
                                std::panic::panic_any(super::HostAllocationFailure {
                                    requested: 4096,
                                })
                            },
                        );
                    }
                    if attempt == 2 {
                        assert_eq!(active.load(Ordering::SeqCst), 1, "retry must run alone");
                    }
                    engine.frontier_check_module(job, &options, limits)
                },
                &|index| {
                    super::decode_olean_module_input_with(
                        &inputs[index],
                        limits,
                        super::CheckerReading::Read,
                    )
                },
            )
            .expect("a memory refusal is a module result, not a scheduler failure");
        assert_eq!(
            frontier.rows.len(),
            set.len(),
            "retries are not extra modules"
        );
        assert_eq!(settled.len(), set.len());
        assert_eq!(
            decided,
            set.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>()
        );
        assert!(retrying.is_none());
        assert_eq!(active.load(Ordering::SeqCst), 0);
        let row = |name: &str| {
            frontier
                .rows
                .iter()
                .find(|row| row.name == fixture_name(name))
                .expect("fixture row")
        };
        let attempts = attempts.into_inner().expect("attempt counts");
        for name in ["Fixture.B", "Fixture.C"] {
            assert_eq!(
                attempts[&fixture_name(name)],
                if threads == 1 { 1 } else { 2 }
            );
            assert_eq!(row(name).memory_retry.is_some(), threads > 1);
            if let Some(retry) = &row(name).memory_retry {
                assert!(row(name).elapsed >= retry.first_elapsed);
            }
        }
        if threads == 1 {
            assert!(retries.is_empty(), "a refusal while alone is final");
            assert!(matches!(
                row("Fixture.B").verdict,
                OleanModuleVerdict::Inconclusive(_)
            ));
            assert!(matches!(
                row("Fixture.D").verdict,
                OleanModuleVerdict::Blocked { .. }
            ));
            return;
        }
        assert_eq!(
            retries,
            [fixture_name("Fixture.B"), fixture_name("Fixture.C")]
        );
        assert!(matches!(
            row("Fixture.C").verdict,
            OleanModuleVerdict::Accepted { .. }
        ));
        assert!(row("Fixture.E").memory_retry.is_none());
        match control {
            MemoryRetryControl::Accept | MemoryRetryControl::ReadingIndexRefusal => {
                assert!(
                    frontier
                        .rows
                        .iter()
                        .all(|row| matches!(row.verdict, OleanModuleVerdict::Accepted { .. }))
                );
                let baseline = engine
                    .check_olean_frontier(&inputs, &options, limits)
                    .expect("unplanted control");
                assert_eq!(
                    frontier
                        .engine
                        .as_ref()
                        .expect("accepted closure")
                        .logical_root(&options),
                    baseline
                        .engine
                        .as_ref()
                        .expect("control closure")
                        .logical_root(&options),
                    "retry publishes exactly the fully checked control environment",
                );
                assert!(baseline.rows.iter().all(|row| row.memory_retry.is_none()));
            }
            MemoryRetryControl::RefuseAgain => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Inconclusive(_)
                ));
                assert!(matches!(
                    row("Fixture.D").verdict,
                    OleanModuleVerdict::Blocked { .. }
                ));
            }
            MemoryRetryControl::InvalidProof => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Failed(_)
                ));
                assert!(matches!(
                    row("Fixture.D").verdict,
                    OleanModuleVerdict::Blocked { .. }
                ));
            }
        }
        let accepted = frontier
            .engine
            .as_ref()
            .expect("accepted modules still merge");
        assert_eq!(
            accepted.environment().contains(&fixture_name("Fixture.h")),
            matches!(
                control,
                MemoryRetryControl::Accept | MemoryRetryControl::ReadingIndexRefusal
            )
        );
        assert_eq!(
            accepted
                .environment()
                .contains(&fixture_name("Fixture.child")),
            matches!(
                control,
                MemoryRetryControl::Accept | MemoryRetryControl::ReadingIndexRefusal
            )
        );
    }

    #[test]
    fn frontier_memory_retry_drains_workers_rechecks_and_unblocks_importers() {
        run_frontier_memory_retry(MemoryRetryControl::Accept, 2);
    }

    #[test]
    fn frontier_memory_retry_recovers_a_checker_reading_index_allocation() {
        run_frontier_memory_retry(MemoryRetryControl::ReadingIndexRefusal, 2);
    }

    #[test]
    fn frontier_memory_retry_stops_after_one_isolated_refusal() {
        run_frontier_memory_retry(MemoryRetryControl::RefuseAgain, 2);
    }

    #[test]
    fn frontier_memory_retry_cannot_admit_a_refused_proof_or_its_importers() {
        run_frontier_memory_retry(MemoryRetryControl::InvalidProof, 2);
    }

    #[test]
    fn frontier_memory_retry_does_not_repeat_a_refusal_that_was_already_alone() {
        run_frontier_memory_retry(MemoryRetryControl::Accept, 1);
    }

    #[test]
    fn frontier_admission_control_never_exceeds_synthetic_estimate_limit_and_populates_component_peaks()
     {
        use super::{
            FrontierEstimateDirection, FrontierMemorySample, FrontierMemorySource,
            OleanModuleVerdict,
        };
        use std::sync::Mutex;

        struct SyntheticTable {
            rss_bytes: u64,
            limit_bytes: u64,
            estimates: [u64; 5],
        }

        impl FrontierMemorySource for SyntheticTable {
            fn sample(&self) -> FrontierMemorySample {
                FrontierMemorySample {
                    rss_bytes: self.rss_bytes,
                    limit_bytes: Some(self.limit_bytes),
                }
            }

            fn estimate_bytes(&self, index: usize, closure_decoded_bytes: u64) -> u64 {
                assert!(
                    closure_decoded_bytes > 0,
                    "closure decoded estimate must be positive for valid module {index}"
                );
                self.estimates[index]
            }
        }

        let module = |name: &str, constants: &[ConstantInfo], imports: &[&str]| {
            (
                fixture_name(name),
                olean_with_imports(constants, &fixture_imports(imports)),
            )
        };
        // A -> {B (60), C (60), E (25), Huge (150)} under rss=10, limit=100.
        // B and C (10 + 60 + 60 = 130 > 100) must never run concurrently;
        // B and E (10 + 60 + 25 = 95 <= 100) may overlap; Huge (150 > 100)
        // waits until in_flight == 0 and then runs alone without deadlocking.
        let set = [
            module(
                "Fixture.A",
                &[
                    fixture_axiom("Fixture.P", Expr::sort(Level::zero())),
                    fixture_axiom("Fixture.p", fixture_constant("Fixture.P")),
                ],
                &[],
            ),
            module(
                "Fixture.B",
                &[fixture_theorem("Fixture.b", fixture_constant("Fixture.p"))],
                &["Fixture.A"],
            ),
            module(
                "Fixture.C",
                &[fixture_theorem("Fixture.c", fixture_constant("Fixture.p"))],
                &["Fixture.A"],
            ),
            module(
                "Fixture.E",
                &[fixture_theorem("Fixture.e", fixture_constant("Fixture.p"))],
                &["Fixture.A"],
            ),
            module(
                "Fixture.Huge",
                &[fixture_theorem(
                    "Fixture.huge",
                    fixture_constant("Fixture.p"),
                )],
                &["Fixture.A"],
            ),
        ];
        let table = SyntheticTable {
            rss_bytes: 10,
            limit_bytes: 100,
            estimates: [20, 60, 60, 25, 150],
        };
        let inputs: Vec<OleanModuleInput<'_>> = set
            .iter()
            .map(|(name, artifact)| OleanModuleInput {
                name,
                artifact,
                server_artifact: None,
                private_artifact: None,
            })
            .collect();
        let limits = OleanCheckLimits::new(set.iter().map(|(_, b)| b.len()).sum(), test_budget());
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let in_flight = Mutex::new(Vec::<usize>::new());
        let max_concurrency = std::sync::atomic::AtomicUsize::new(0);

        let frontier = engine
            .check_olean_frontier_using_with_memory(
                &inputs,
                limits,
                fixture_jobs(4),
                &mut |_| {},
                super::FrontierRunHooks {
                    check: &|job| {
                        {
                            let mut active = in_flight.lock().expect("active lock");
                            active.push(job.index);
                            let count = active.len();
                            max_concurrency.fetch_max(count, std::sync::atomic::Ordering::SeqCst);
                            if count > 1 {
                                let committed: u64 = active
                                    .iter()
                                    .map(|idx| table.estimates[*idx])
                                    .fold(table.rss_bytes, u64::saturating_add);
                                assert!(
                                    committed <= table.limit_bytes,
                                    "concurrent jobs {active:?} exceeded synthetic limit: {committed} > {}",
                                    table.limit_bytes
                                );
                            }
                        }
                        std::thread::sleep(std::time::Duration::from_millis(20));
                        let done = engine.frontier_check_module(job, &options, limits);
                        in_flight
                            .lock()
                            .expect("active lock")
                            .retain(|idx| *idx != done.index);
                        done
                    },
                    decode: &|index| {
                        super::decode_olean_module_input_with(
                            &inputs[index],
                            limits,
                            super::CheckerReading::Read,
                        )
                    },
                    memory: &table,
                },
            )
            .expect("frontier completes without stalling");

        assert_eq!(frontier.rows.len(), 5);
        assert!(
            max_concurrency.load(std::sync::atomic::Ordering::SeqCst) >= 2,
            "B (60) and E (25) fit together under rss=10, limit=100"
        );
        for row in &frontier.rows {
            assert!(
                matches!(row.verdict, OleanModuleVerdict::Accepted { .. }),
                "{row:?}"
            );
            let m = row.memory;
            assert!(m.decoded_olean_bytes > 0, "{row:?}");
            assert!(m.k1_environment_delta_bytes > 0, "{row:?}");
            assert!(m.checker_bytes > 0, "{row:?}");
            assert!(m.admitted_entries_bytes > 0, "{row:?}");
            assert_eq!(
                m.peak_bytes,
                m.k1_environment_delta_bytes
                    + m.checker_bytes
                    + m.decoded_olean_bytes
                    + m.admitted_entries_bytes
            );
            assert_eq!(
                m.estimate_error_bytes,
                m.peak_bytes.abs_diff(m.estimated_bytes)
            );
            assert_eq!(
                m.estimate_direction,
                if m.estimated_bytes > m.peak_bytes {
                    FrontierEstimateDirection::Over
                } else if m.estimated_bytes < m.peak_bytes {
                    FrontierEstimateDirection::Under
                } else {
                    FrontierEstimateDirection::Exact
                }
            );
        }
        let by_name = |target: &str| {
            frontier
                .rows
                .iter()
                .find(|row| row.name == fixture_name(target))
                .expect("row present")
        };
        assert!(
            by_name("Fixture.C").memory.admission_deferrals >= 1,
            "C (60) must wait while B (60) is running"
        );
        assert!(
            by_name("Fixture.Huge").memory.admission_deferrals >= 1,
            "Huge (150) must wait until in_flight == 0"
        );
    }

    #[test]
    fn frontier_memory_retry_uses_typed_refusals_not_diagnostic_text() {
        let memory_errors = [
            OleanCheckError::HostMemory { requested: 4096 },
            OleanCheckError::AllocationFailure {
                resource: "test",
                requested: 3,
            },
            OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                index: 1,
                error: Box::new(EngineAdmissionError::AllocationFailure {
                    resource: "test declaration",
                    requested: 4,
                }),
            }),
            OleanCheckError::Decode(OleanDecodeError::Declaration(
                OleanDeclarationError::AllocationRefused { requested: 7 },
            )),
            OleanCheckError::ModuleDecode {
                module: fixture_name("Fixture.Decode"),
                error: OleanDecodeError::Declaration(OleanDeclarationError::AllocationRefused {
                    requested: 7,
                }),
            },
        ];
        for error in memory_errors {
            assert!(super::olean_host_memory_refusal(&error), "{error:?}");
        }
        let other_errors = [
            OleanCheckError::DeclarationLimit {
                observed: 2,
                limit: 1,
            },
            OleanCheckError::Admission(EngineAdmissionError::CouncilNoAnswer {
                summary: "host memory: this text is not an allocation error".to_owned(),
            }),
            OleanCheckError::Admission(EngineAdmissionError::KernelRejected {
                class: RejectClass::LooseBVar,
                message: "host memory".to_owned(),
            }),
            OleanCheckError::InternalInvariant {
                detail: "host memory",
            },
            OleanCheckError::Decode(OleanDecodeError::Declaration(
                OleanDeclarationError::Budget {
                    visited: 6,
                    budget: 5,
                },
            )),
        ];
        for error in other_errors {
            assert!(!super::olean_host_memory_refusal(&error), "{error:?}");
        }
    }

    #[test]
    fn checker_reading_index_unavailability_does_not_become_a_memory_refusal() {
        use super::{ArtifactReadings, ArtifactReadingsError, Inconclusive, IndependentReading};

        for description in [
            "host memory: diagnostic text only",
            "object budget exhausted after 5",
        ] {
            let reading = IndependentReading::Unread(description.to_owned());
            let error = ArtifactReadings::new_with_reserve(&reading, |_, _| {
                panic!("an unread artifact must not reserve a reading index")
            })
            .err()
            .expect("the checker has no reading");
            assert!(matches!(error, ArtifactReadingsError::Unavailable(_)));
            assert_eq!(
                error.to_string(),
                format!("fln-checker could not read the .olean itself: {description}")
            );
            assert_eq!(
                error
                    .into_nonanswer::<()>()
                    .expect("unread input is not an allocation error"),
                Outcome::Inconclusive(Inconclusive::dependency_unavailable(format!(
                    "fln-checker could not read the .olean itself: {description}"
                ))),
            );
        }

        let bytes = standalone_olean(&binder_declarations(BinderInfo::Default));
        let decoded = decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len()))
            .expect("real artifact decodes");
        let IndependentReading::Read(mut entries) = decoded.independent else {
            panic!("the independent reader also reads the fixture");
        };
        let first = entries.first().expect("a nonempty reading").clone();
        let expected = format!(
            "fln-checker read `{}` twice in one .olean",
            super::checker_name_text(&first.0)
        );
        let control = ArtifactReadings::new(&IndependentReading::Read(entries.clone()))
            .unwrap_or_else(|error| panic!("a valid reading is indexed: {error}"));
        assert_eq!(control.0.len(), entries.len());
        entries.push(first);
        let error = ArtifactReadings::new(&IndependentReading::Read(entries))
            .err()
            .expect("a repeated reader name is unavailable");
        assert!(matches!(error, ArtifactReadingsError::Unavailable(_)));
        assert_eq!(error.to_string(), expected);
        assert_eq!(
            error
                .into_nonanswer::<()>()
                .expect("a duplicate reading is not an allocation error"),
            Outcome::Inconclusive(Inconclusive::dependency_unavailable(expected)),
        );
    }

    #[derive(Clone, Copy)]
    enum DecodeRetryControl {
        Accept,
        RefuseAgain,
        InvalidProof,
        MalformedArtifact,
        FirstBudget,
        FirstPanic,
        RetryPanic,
    }

    /// Real bytes, both readers, import planning and the full council. Only
    /// worker-boundary failures are planted; no decoded value is substituted.
    fn run_initial_decode_memory_retry(control: DecodeRetryControl) {
        use super::{OleanFrontierEvent, OleanModuleVerdict};
        use std::collections::BTreeSet;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, Barrier, Mutex};

        let module = |name: &str, constants: &[ConstantInfo], imports: &[&str]| {
            (
                fixture_name(name),
                olean_with_imports(constants, &fixture_imports(imports)),
            )
        };
        let mut set = [
            module(
                "Fixture.A",
                &[
                    fixture_axiom("Fixture.P", Expr::sort(Level::zero())),
                    fixture_axiom("Fixture.p", fixture_constant("Fixture.P")),
                ],
                &[],
            ),
            module(
                "Fixture.B",
                &[fixture_theorem(
                    "Fixture.h",
                    if matches!(control, DecodeRetryControl::InvalidProof) {
                        Expr::sort(Level::zero())
                    } else {
                        fixture_constant("Fixture.p")
                    },
                )],
                &["Fixture.A"],
            ),
            module(
                "Fixture.C",
                &[fixture_theorem("Fixture.q", fixture_constant("Fixture.p"))],
                &["Fixture.A"],
            ),
            module(
                "Fixture.D",
                &[fixture_theorem(
                    "Fixture.child",
                    fixture_constant("Fixture.h"),
                )],
                &["Fixture.B", "Fixture.C"],
            ),
        ];
        if matches!(control, DecodeRetryControl::MalformedArtifact) {
            set[1].1[0] ^= u8::MAX;
        }
        // Input order disagrees with import order; B and A are the two initial
        // workers, and D/C have not started when both refuse memory.
        let inputs: Vec<_> = [1, 0, 3, 2]
            .into_iter()
            .map(|index| OleanModuleInput {
                name: &set[index].0,
                artifact: &set[index].1,
                server_artifact: None,
                private_artifact: None,
            })
            .collect();
        let limits = OleanCheckLimits::new(
            set.iter().map(|(_, bytes)| bytes.len()).sum(),
            test_budget(),
        );
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let active = AtomicUsize::new(0);
        let rendezvous = Barrier::new(2);
        let attempts = Mutex::new(vec![0_usize; inputs.len()]);
        let calls = Mutex::new(Vec::new());
        let transient = Mutex::new(Vec::new());
        let mut settled = BTreeSet::new();
        let mut checked = BTreeSet::new();
        let mut decided = Vec::new();
        struct Active<'a>(&'a AtomicUsize);
        impl Drop for Active<'_> {
            fn drop(&mut self) {
                self.0.fetch_sub(1, Ordering::SeqCst);
            }
        }
        let frontier = engine
            .check_olean_frontier_using(
                &inputs,
                limits,
                fixture_jobs(2),
                &mut |event| match event {
                    OleanFrontierEvent::Started { module, .. } => {
                        checked.insert(module.clone());
                    }
                    OleanFrontierEvent::Settled { row, .. } => {
                        assert!(settled.insert(row.name.clone()));
                    }
                    OleanFrontierEvent::Decided { row, .. } => decided.push(row.name.clone()),
                    OleanFrontierEvent::Retrying { .. } => {
                        panic!("these council checks do not refuse memory")
                    }
                },
                &|job| engine.frontier_check_module(job, &options, limits),
                &|index| {
                    active.fetch_add(1, Ordering::SeqCst);
                    let _active = Active(&active);
                    let attempt = {
                        let mut attempts = attempts.lock().expect("attempt counts");
                        attempts[index] += 1;
                        attempts[index]
                    };
                    calls.lock().expect("decode calls").push((index, attempt));
                    if index < 2 && attempt == 1 {
                        let allocation = Arc::new(());
                        transient
                            .lock()
                            .expect("transient decode state")
                            .push(Arc::downgrade(&allocation));
                        // Allocate a real decoded artifact before the planted
                        // failure. Its owned terms must be dropped before retry.
                        let _decoded = super::decode_olean_module_input_with(
                            &inputs[index],
                            limits,
                            super::CheckerReading::Read,
                        );
                        rendezvous.wait();
                        if index == 0 {
                            match control {
                                DecodeRetryControl::FirstBudget => {
                                    return Err(OleanCheckError::ModuleDecode {
                                        module: inputs[index].name.clone(),
                                        error: OleanDecodeError::Declaration(
                                            OleanDeclarationError::Budget {
                                                visited: 6,
                                                budget: 5,
                                            },
                                        ),
                                    });
                                }
                                DecodeRetryControl::FirstPanic => {
                                    panic!("decoder invariant fixture")
                                }
                                _ => std::panic::panic_any(super::HostAllocationFailure {
                                    requested: 4096,
                                }),
                            }
                        }
                        return Err(OleanCheckError::ModuleDecode {
                            module: inputs[index].name.clone(),
                            error: OleanDecodeError::Declaration(
                                OleanDeclarationError::AllocationRefused { requested: 8192 },
                            ),
                        });
                    }
                    let isolated = std::thread::current()
                        .name()
                        .is_some_and(|name| name == "fln-olean-decode-isolated");
                    if attempt > 1 || isolated {
                        assert!(isolated, "a retry runs on the isolated decoder");
                        assert_eq!(
                            active.load(Ordering::SeqCst),
                            1,
                            "retries and unstarted decodes run alone"
                        );
                        assert!(
                            transient
                                .lock()
                                .expect("transient decode state")
                                .iter()
                                .all(|allocation| allocation.upgrade().is_none()),
                            "first-attempt state must be released before retry"
                        );
                    } else {
                        // A non-memory first error does not close dispatch. A fresh
                        // job may be claimed before the sibling reports its OOM.
                        assert!(matches!(
                            control,
                            DecodeRetryControl::FirstBudget | DecodeRetryControl::FirstPanic
                        ));
                    }
                    if index == 0 {
                        match control {
                            DecodeRetryControl::RefuseAgain => {
                                return Err(OleanCheckError::HostMemory { requested: 4096 });
                            }
                            DecodeRetryControl::RetryPanic => {
                                panic!("isolated decoder invariant fixture")
                            }
                            _ => {}
                        }
                    }
                    super::decode_olean_module_input_with(
                        &inputs[index],
                        limits,
                        super::CheckerReading::Read,
                    )
                },
            )
            .expect("decode refusal is a module result, not a dispatcher failure");
        assert_eq!(active.load(Ordering::SeqCst), 0);
        assert_eq!(frontier.rows.len(), set.len());
        assert_eq!(settled.len(), set.len());
        let mut unique = decided.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), set.len());
        let row = |name: &str| {
            frontier
                .rows
                .iter()
                .find(|row| row.name == fixture_name(name))
                .expect("fixture row")
        };
        let repeated_b = !matches!(
            control,
            DecodeRetryControl::FirstBudget | DecodeRetryControl::FirstPanic
        );
        assert_eq!(
            *attempts.lock().expect("attempt counts"),
            [if repeated_b { 2 } else { 1 }, 2, 1, 1]
        );
        let calls = calls.into_inner().expect("decode calls");
        if repeated_b {
            assert_eq!(
                &calls[2..],
                [(0, 2), (1, 2), (2, 1), (3, 1)],
                "drain, retry in input order, then finish unstarted modules serially"
            );
        } else {
            assert_eq!(
                calls
                    .iter()
                    .filter(|(_, attempt)| *attempt == 2)
                    .copied()
                    .collect::<Vec<_>>(),
                [(1, 2)]
            );
        }
        assert!(frontier.rows.iter().all(|row| row.memory_retry.is_none()));
        assert!(
            row("Fixture.A")
                .decode_memory_retry
                .as_ref()
                .is_some_and(|retry| retry.retry_result.is_ok())
        );
        assert_eq!(row("Fixture.B").decode_memory_retry.is_some(), repeated_b);
        for name in ["Fixture.C", "Fixture.D"] {
            assert!(row(name).decode_memory_retry.is_none());
        }
        let result = frontier
            .engine
            .as_ref()
            .expect("accepted fixture declarations merge");
        if matches!(control, DecodeRetryControl::Accept) {
            assert!(
                frontier
                    .rows
                    .iter()
                    .all(|row| matches!(row.verdict, OleanModuleVerdict::Accepted { .. }))
            );
            assert_eq!(
                decided,
                set.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>()
            );
            assert!(
                row("Fixture.B")
                    .decode_memory_retry
                    .as_ref()
                    .expect("B decode retry")
                    .retry_result
                    .is_ok()
            );
            let baseline = engine
                .check_olean_frontier(&inputs, &options, limits)
                .expect("serial fixture frontier");
            assert_eq!(
                result.logical_root(&options),
                baseline
                    .engine
                    .expect("baseline merge")
                    .logical_root(&options)
            );
            assert_eq!(checked.len(), inputs.len());
            return;
        }
        assert!(
            result
                .environment()
                .find(&fixture_name("Fixture.h"))
                .is_none()
        );
        assert!(
            result
                .environment()
                .find(&fixture_name("Fixture.child"))
                .is_none()
        );
        assert!(
            matches!(&row("Fixture.D").verdict, OleanModuleVerdict::Blocked { by } if *by == fixture_name("Fixture.B"))
        );
        assert!(!checked.contains(&fixture_name("Fixture.D")));
        match control {
            DecodeRetryControl::RefuseAgain => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Inconclusive(_)
                ));
                assert!(matches!(
                    row("Fixture.B")
                        .decode_memory_retry
                        .as_ref()
                        .expect("B retry")
                        .retry_result,
                    Err(OleanCheckError::HostMemory { .. })
                ));
                assert!(!checked.contains(&fixture_name("Fixture.B")));
            }
            DecodeRetryControl::InvalidProof => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Failed(OleanCheckError::Admission(_))
                ));
                assert!(
                    row("Fixture.B")
                        .decode_memory_retry
                        .as_ref()
                        .expect("B retry")
                        .retry_result
                        .is_ok()
                );
                assert!(
                    checked.contains(&fixture_name("Fixture.B")),
                    "successful decode must still reach the council"
                );
            }
            DecodeRetryControl::MalformedArtifact => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Failed(OleanCheckError::ModuleDecode { .. })
                ));
                assert!(!checked.contains(&fixture_name("Fixture.B")));
            }
            DecodeRetryControl::FirstBudget => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::Inconclusive(_)
                ));
                assert!(!checked.contains(&fixture_name("Fixture.B")));
            }
            DecodeRetryControl::FirstPanic | DecodeRetryControl::RetryPanic => {
                assert!(matches!(
                    row("Fixture.B").verdict,
                    OleanModuleVerdict::InternalFault(_)
                ));
                assert!(!checked.contains(&fixture_name("Fixture.B")));
            }
            DecodeRetryControl::Accept => unreachable!(),
        }
    }

    #[test]
    fn initial_decode_memory_retry_restores_the_import_graph_and_rechecks_every_declaration() {
        run_initial_decode_memory_retry(DecodeRetryControl::Accept);
    }

    #[test]
    fn initial_decode_memory_retry_stops_after_one_refusal_and_blocks_importers() {
        run_initial_decode_memory_retry(DecodeRetryControl::RefuseAgain);
    }

    #[test]
    fn initial_decode_memory_retry_cannot_admit_an_invalid_proof() {
        run_initial_decode_memory_retry(DecodeRetryControl::InvalidProof);
    }

    #[test]
    fn initial_decode_memory_retry_redecodes_and_refuses_malformed_bytes() {
        run_initial_decode_memory_retry(DecodeRetryControl::MalformedArtifact);
    }

    #[test]
    fn initial_decode_memory_retry_does_not_retry_explicit_budgets_or_panics() {
        run_initial_decode_memory_retry(DecodeRetryControl::FirstBudget);
        run_initial_decode_memory_retry(DecodeRetryControl::FirstPanic);
        run_initial_decode_memory_retry(DecodeRetryControl::RetryPanic);
    }

    #[test]
    fn initial_decode_memory_retry_does_not_repeat_an_already_isolated_refusal() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let attempts = AtomicUsize::new(0);
        let results = super::decode_olean_module_inputs_using(1, fixture_jobs(4), &|_| {
            attempts.fetch_add(1, Ordering::SeqCst);
            std::panic::panic_any(super::HostAllocationFailure { requested: 4096 })
        })
        .expect("an isolated allocation refusal is a module result");
        assert_eq!(attempts.load(Ordering::SeqCst), 1);
        assert!(matches!(
            results[0].result,
            Err(OleanCheckError::HostMemory { requested: 4096 })
        ));
        assert!(results[0].memory_retry.is_none());
    }

    /// The scheduled door's answer is the serial door's, value for value.
    fn assert_same_set_answer(
        serial: &Result<Outcome<super::CheckedOleanSet>, OleanCheckError>,
        scheduled: &Result<Outcome<super::CheckedOleanSet>, OleanCheckError>,
        what: &str,
    ) {
        match (serial, scheduled) {
            (Ok(Outcome::Complete(serial)), Ok(Outcome::Complete(scheduled))) => {
                super::assert_checked_sets_identical(serial, scheduled, what);
            }
            (Ok(Outcome::Inconclusive(serial)), Ok(Outcome::Inconclusive(scheduled))) => {
                assert_eq!(serial, scheduled, "{what}");
            }
            (Ok(Outcome::InternalFault(serial)), Ok(Outcome::InternalFault(scheduled))) => {
                assert_eq!(serial, scheduled, "{what}");
            }
            (Err(serial), Err(scheduled)) => assert_eq!(serial, scheduled, "{what}"),
            (serial, scheduled) => {
                let kind = |answer: &Result<Outcome<super::CheckedOleanSet>, OleanCheckError>| {
                    match answer {
                        Ok(Outcome::Complete(_)) => "complete".to_owned(),
                        Ok(Outcome::Inconclusive(reason)) => format!("inconclusive {reason:?}"),
                        Ok(Outcome::InternalFault(fault)) => format!("internal fault {fault:?}"),
                        Err(error) => format!("error {error:?}"),
                    }
                };
                panic!(
                    "{what}: serial and scheduled answers differ in kind: {} vs {}",
                    kind(serial),
                    kind(scheduled)
                );
            }
        }
    }

    #[test]
    fn scheduled_module_set_reassembles_the_serial_result_across_sibling_repeats() {
        let set = sibling_repeat_module_set();
        let inputs = fixture_inputs(&set);
        let limits = OleanCheckLimits::new(
            set.iter().map(|(_, artifact)| artifact.len()).sum(),
            test_budget(),
        );
        let engine = Engine::from_environment(Environment::new());
        let serial = engine.check_olean_modules(&inputs, &KVMap::new(), limits);
        let Ok(Outcome::Complete(checked)) = &serial else {
            panic!("the fixture set must complete serially: {serial:?}");
        };
        // The serial planner must meet `C`'s and `E`'s copies after earlier ones,
        // or this fixture exercises nothing a closure-only check would miss.
        let rows = |module: &str| -> Vec<String> {
            checked
                .modules
                .iter()
                .find(|checked| checked.name == fixture_name(module))
                .expect("fixture module")
                .declarations
                .iter()
                .map(|row| row.name.to_display_string())
                .collect()
        };
        assert_eq!(rows("Fixture.C"), ["Fixture.q", "Fixture.t", "Fixture.s"]);
        assert_eq!(rows("Fixture.E"), ["Fixture.q"]);
        let last = checked.modules.last().expect("five modules");
        assert_eq!(last.name, fixture_name("Fixture.E"));
        assert_eq!(last.base_logical_root, last.result_logical_root);
        for threads in [1, 2, 3, 5] {
            let scheduled = engine.check_olean_modules_scheduled(
                &inputs,
                &KVMap::new(),
                limits,
                fixture_jobs(threads),
                None,
            );
            assert_same_set_answer(&serial, &scheduled, &format!("{threads} threads"));
        }
    }

    /// Cancelled once some modules are decided, the scheduled door dispatches no
    /// more, lets the running councils finish, and answers inconclusive; never
    /// cancelled, it completes.
    #[test]
    fn scheduled_module_set_stops_dispatching_once_cancelled() {
        /// Cancelled from the `after`-th sample on.
        struct CancelAfter {
            samples: std::sync::atomic::AtomicUsize,
            after: usize,
        }
        impl super::CancellationProbe for CancelAfter {
            fn is_cancelled(&self) -> bool {
                self.samples
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                    >= self.after
            }
        }
        let set = sibling_repeat_module_set();
        let inputs = fixture_inputs(&set);
        let limits = OleanCheckLimits::new(
            set.iter().map(|(_, artifact)| artifact.len()).sum(),
            test_budget(),
        );
        let engine = Engine::from_environment(Environment::new());
        let run = |after: usize| {
            let probe = CancelAfter {
                samples: std::sync::atomic::AtomicUsize::new(0),
                after,
            };
            let answer = engine.check_olean_modules_scheduled(
                &inputs,
                &KVMap::new(),
                limits,
                fixture_jobs(2),
                Some(&probe),
            );
            (answer, probe.samples.into_inner())
        };
        for after in [0, 1] {
            let (answer, _) = run(after);
            assert!(
                matches!(
                    &answer,
                    Ok(Outcome::Inconclusive(reason))
                        if *reason == super::Inconclusive::cancelled("olean-modules/scheduled")
                ),
                "cancelled after {after} samples: {answer:?}"
            );
        }
        let (answer, samples) = run(usize::MAX);
        assert!(matches!(answer, Ok(Outcome::Complete(_))), "{answer:?}");
        // One sample before the first dispatch and one per decided module.
        assert_eq!(samples, set.len() + 1);
    }

    /// Whatever stops the serial door (a rejection, a council with no answer, an
    /// exhausted kernel, a missing or malformed member) stops the scheduled door
    /// with the same value, decided by the first module of the serial order, not by
    /// whichever finished first.
    #[test]
    fn scheduled_module_set_stops_where_the_serial_door_stops() {
        let mut set = sibling_repeat_module_set();
        // `F` first admits 400 axioms and then offers `Fixture.P` itself as a proof
        // of `Fixture.P`, which the kernel rejects; `G` cites a constant nobody
        // declares, which planning refuses before any kernel work. The serial order
        // reaches `F` first, while `G`, just as ready, stops long before `F` does.
        let mut slow: Vec<ConstantInfo> = (0..400)
            .map(|index| fixture_axiom(&format!("Fixture.a{index}"), fixture_constant("Fixture.P")))
            .collect();
        slow.push(fixture_theorem(
            "Fixture.bad1",
            fixture_constant("Fixture.P"),
        ));
        let refused = [fixture_theorem(
            "Fixture.bad2",
            fixture_constant("Fixture.nowhere"),
        )];
        for (module, constants) in [("Fixture.F", slow.as_slice()), ("Fixture.G", &refused)] {
            set.push((
                fixture_name(module),
                olean_with_imports(constants, &fixture_imports(&["Fixture.A"])),
            ));
        }
        let engine = Engine::from_environment(Environment::new());
        let limits = OleanCheckLimits::new(
            set.iter().map(|(_, artifact)| artifact.len()).sum(),
            test_budget(),
        );
        let same = |inputs: &[OleanModuleInput<'_>], limits: OleanCheckLimits, what: &str| {
            let serial = engine.check_olean_modules(inputs, &KVMap::new(), limits);
            for threads in [2, 3, 7] {
                let scheduled = engine.check_olean_modules_scheduled(
                    inputs,
                    &KVMap::new(),
                    limits,
                    fixture_jobs(threads),
                    None,
                );
                assert_same_set_answer(&serial, &scheduled, &format!("{what}, {threads} threads"));
            }
            serial
        };

        let inputs = fixture_inputs(&set);
        match same(&inputs, limits, "rejection") {
            Err(OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                error,
                ..
            })) => assert!(
                matches!(*error, EngineAdmissionError::KernelRejected { .. }),
                "the serial door stops at the kernel's rejection of `F`: {error:?}"
            ),
            other => panic!("the rejecting set must be refused at `F`: {other:?}"),
        }
        // On its own, `G` is refused differently, so the value above names `F`.
        let only_g: Vec<_> = inputs
            .iter()
            .copied()
            .filter(|input| *input.name != fixture_name("Fixture.F"))
            .collect();
        assert!(matches!(
            same(&only_g, limits, "planning refusal"),
            Err(OleanCheckError::MissingConstants { .. })
        ));

        // A council whose checker cannot retain anything has no answer. The serial
        // door returns that error; the frontier would call it inconclusive.
        let mut silent = limits;
        silent.admission.checker.environment.max_steps = 0;
        match same(&inputs, silent, "silent checker") {
            Err(OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                error,
                ..
            })) => assert!(
                matches!(*error, EngineAdmissionError::CouncilNoAnswer { .. }),
                "{error:?}"
            ),
            other => panic!("a silent checker must leave the council without an answer: {other:?}"),
        }

        let mut starved = limits;
        starved.admission.kernel.steps = 0;
        assert!(matches!(
            same(&inputs, starved, "starved kernel"),
            Ok(Outcome::Inconclusive(_))
        ));

        let without_a: Vec<_> = inputs
            .iter()
            .copied()
            .filter(|input| *input.name != fixture_name("Fixture.A"))
            .collect();
        assert!(matches!(
            same(&without_a, limits, "missing member"),
            Err(OleanCheckError::MissingModuleImports { .. })
        ));

        let mut malformed = set.clone();
        malformed[2].1[0] ^= u8::MAX;
        assert!(matches!(
            same(&fixture_inputs(&malformed), limits, "malformed member"),
            Err(OleanCheckError::ModuleDecode { .. })
        ));
    }

    #[test]
    fn public_olean_artifact_door_preserves_malformed_input_as_a_typed_refusal() {
        let mut bytes = olean_fixture("Init.BinderNameHint.olean");
        bytes[0] ^= u8::MAX;

        assert!(matches!(
            decode_olean_artifact(&bytes, OleanDecodeLimits::new(bytes.len())),
            Err(OleanDecodeError::Region(OleanRegionError::BadMagic))
        ));
    }

    #[test]
    fn public_olean_artifact_door_enforces_byte_and_declaration_budgets() {
        let bytes = olean_fixture("Init.SizeOfLemmas.olean");
        let too_small = bytes.len() - 1;
        assert!(matches!(
            decode_olean_artifact(&bytes, OleanDecodeLimits::new(too_small)),
            Err(OleanDecodeError::ArtifactTooLarge {
                bytes: observed,
                limit,
            }) if observed == bytes.len() && limit == too_small
        ));

        let mut limits = OleanDecodeLimits::new(bytes.len());
        limits.declarations = OleanWalkBudget { max_objects: 5 };
        let stop =
            decode_olean_artifact(&bytes, limits).expect_err("five objects cannot decode it");
        assert_eq!(
            stop,
            OleanDecodeError::Declaration(OleanDeclarationError::Budget {
                visited: 6,
                budget: 5
            }),
            "the stop reports the allowance it exceeded (fln-s97y)"
        );
        let usage = stop
            .resource_usage()
            .expect("an explicit budget stop has a usage");
        assert_eq!((usage.allowed, usage.observed), (5, 6));
        assert!(usage.is_genuine_exhaustion());
    }

    /// The real frontier over a real pinned module (the checked-in C3 fixture), with a
    /// planted decode budget: the row is a typed resource exhaustion carrying the
    /// allowance, never `failed` (fln-s97y). With the decode budget restored, the same
    /// module is `failed` for a genuine reason (the fixture is a module-system part whose
    /// `.olean.server` and `.olean.private` are not supplied), so the planted row's verdict
    /// comes from the budget and nothing else.
    #[test]
    fn a_planted_decode_budget_stop_is_an_inconclusive_frontier_row_with_its_allowance() {
        use fln_core::diag::{ResourceReason, StructuralUnit};
        use fln_core::outcome::{Inconclusive, InconclusiveCause};

        let bytes = olean_fixture("Init.SizeOfLemmas.olean");
        let name = Name::from_components(["Init", "SizeOfLemmas"]);
        let inputs = [OleanModuleInput {
            name: &name,
            artifact: &bytes,
            server_artifact: None,
            private_artifact: None,
        }];
        let engine = Engine::from_environment(Environment::new());
        let run = |limits: OleanCheckLimits| {
            let frontier = engine
                .check_olean_frontier(&inputs, &KVMap::new(), limits)
                .expect("a one-module set is a frontier, not a whole-set refusal");
            assert_eq!(frontier.rows.len(), 1);
            frontier.rows.into_iter().next().expect("one row").verdict
        };

        let mut planted = OleanCheckLimits::new(bytes.len(), test_budget());
        planted.decode.declarations = OleanWalkBudget { max_objects: 5 };
        let verdict = run(planted);
        match &verdict {
            super::OleanModuleVerdict::Inconclusive(Inconclusive {
                cause: InconclusiveCause::ResourceExhausted { usage },
                ..
            }) => {
                assert_eq!(
                    usage.reason,
                    ResourceReason::StructuralBudget {
                        unit: StructuralUnit::ProducedNodes
                    }
                );
                assert_eq!((usage.allowed, usage.observed), (5, 6), "{usage:?}");
            }
            other => panic!("a decode budget stop must be inconclusive, got {other:?}"),
        }

        let control = run(OleanCheckLimits::new(bytes.len(), test_budget()));
        assert!(
            matches!(
                control,
                super::OleanModuleVerdict::Failed(OleanCheckError::MissingCompanionParts { .. })
            ),
            "with the budget restored the module fails for its missing companion parts, got {control:?}"
        );
    }

    #[test]
    fn public_olean_rebuild_door_rederives_real_reference_bytes_with_a_bound() {
        let bytes = olean_fixture("Init.BinderNameHint.olean");
        let (rebuilt, report) = rebuild_olean_artifact(&bytes, bytes.len())
            .expect("the real pinned artifact rebuilds from parsed semantics");

        assert_eq!(rebuilt, bytes);
        assert!(report.objects > 0);
        assert!(report.rederived_bytes > 0);
        assert_eq!(report.nonzero_padding_bytes, 0);
        assert!(report.findings.is_empty());

        assert!(matches!(
            rebuild_olean_artifact(&bytes, bytes.len() - 1),
            Err(OleanRebuildError::ArtifactTooLarge {
                bytes: observed,
                limit,
            }) if observed == bytes.len() && limit == bytes.len() - 1
        ));

        let mut malformed = bytes;
        malformed[0] ^= u8::MAX;
        assert!(matches!(
            rebuild_olean_artifact(&malformed, malformed.len()),
            Err(OleanRebuildError::Region(OleanRegionError::BadMagic))
        ));
    }

    /// The committed `prelude.olean` chain, byte-identical to the pinned
    /// v4.36.0 stdlib's `Init/Prelude` exported, server and private parts
    /// (fln-cli's `olean_verify_rebuild_chain_fixture_is_the_pinned_init_prelude`
    /// holds that against the installed pin), read from the invoking tree.
    pub(crate) fn pinned_prelude_chain() -> [Vec<u8>; 3] {
        let manifest_dir = std::env::var_os("CARGO_MANIFEST_DIR")
            .map(std::path::PathBuf::from)
            .expect("cargo identifies the invoking crate directory");
        let dir = manifest_dir.join("../fln-conformance/fixtures/tag_attributes");
        ["", ".server", ".private"].map(|suffix| {
            let path = dir.join(format!("prelude.olean{suffix}"));
            std::fs::read(&path)
                .unwrap_or_else(|error| panic!("cannot read fixture {}: {error}", path.display()))
        })
    }

    #[test]
    fn public_olean_decoder_reuses_the_pinned_server_declaration_arrays() {
        let [exported, server, private] = pinned_prelude_chain();
        let public_view = super::OleanView::parse(&exported).expect("exported view");
        let server_view =
            super::OleanView::parse_with_dependencies(&server, &[&exported]).expect("server view");
        assert!(
            server_view
                .reuses_module_constant_arrays(&public_view)
                .unwrap(),
            "the real pinned Prelude must take the guarded reuse path"
        );
        let limits = OleanDecodeLimits::new(exported.len() + server.len() + private.len());
        let exported_constants = super::DeclDecoder::new(&public_view, limits.declarations)
            .decode_module_constants()
            .expect("exported declarations");
        let server_constants = super::DeclDecoder::new(&server_view, limits.declarations)
            .decode_module_constants()
            .expect("the omitted server pass");
        assert_eq!(exported_constants, server_constants);
        let decoded = super::decode_olean_module_artifacts(&exported, &server, &private, limits)
            .expect("the pinned chain still decodes");
        assert!(decoded.companion_parts_loaded);
        // Require matching membership before checking the pin's population.
        // Equal lengths alone cannot detect swapping one name for another.
        let budget = super::CheckerExecutionLimits::default().decode;
        let readings = super::ArtifactReadings::for_module(&decoded, budget).unwrap();
        for info in &decoded.constants {
            assert!(
                readings.objection(info, budget).is_none(),
                "{:?}",
                info.name()
            );
        }
        assert_eq!(super::OLEAN_PIN_TAG, "v4.36.0");
        assert_eq!(decoded.constants.len(), 2352);
    }

    #[test]
    fn public_olean_decoder_checks_unshared_server_arrays_and_their_budget() {
        let base = super::OLEAN_REGION_ALIGN as u64;
        let axiom = |name: &str, type_| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: Name::from_components([name]),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        let encode = |constants: &[ConstantInfo], part| {
            super::encode_olean_module(
                super::OleanModuleWriteInput {
                    is_module: true,
                    imports: &[],
                    constants,
                    extra_const_names: &[],
                },
                super::OleanWriteHeader {
                    version: 2,
                    flags: 1,
                    lean_version: super::OLEAN_PIN_TAG.strip_prefix('v').unwrap(),
                    githash: super::OLEAN_PIN_COMMIT,
                    base_addr: part * base,
                },
                super::OleanWriteBudget::default(),
            )
            .expect("module fixture encodes")
            .bytes
        };
        let public_constants = [axiom("Public", Expr::sort(Level::zero()))];
        let exported = encode(&public_constants, 1);
        let server_constant = axiom("Server", Expr::sort(Level::zero()));
        let server = encode(std::slice::from_ref(&server_constant), 2);
        // The private part must cover both public and server declarations,
        // even when each earlier part has just one constant.
        let incomplete = encode(&public_constants, 3);
        let limits = OleanDecodeLimits::new(exported.len() + server.len() + incomplete.len());
        assert!(matches!(
            super::decode_olean_module_artifacts(&exported, &server, &incomplete, limits),
            Err(OleanDecodeError::CompanionDeclaration {
                part: super::OleanCompanionPart::Server,
                error: OleanDeclarationError::PrivatePartIncomplete { missing },
            }) if missing == Name::from_components(["Server"])
        ));
        let complete = [public_constants[0].clone(), server_constant];
        let private = encode(&complete, 3);
        let limits = OleanDecodeLimits::new(exported.len() + server.len() + private.len());
        let decode = |server: &[u8], limits| {
            super::decode_olean_module_artifacts(&exported, server, &private, limits)
        };
        assert_eq!(
            decode(&server, limits)
                .expect("valid unshared server")
                .constants,
            complete
        );

        // Bind either one of the server's arrays to the exported array. Both
        // arrays still have one member, but their names disagree. A names-only
        // or constants-only shortcut would silently accept one of these cells.
        let root = |bytes: &[u8], part| {
            let start = fln_olean::format::OLEAN_HEADER_SIZE;
            (u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap()) - part * base) as usize
        };
        let slot = |field| {
            let index = fln_olean::format::MODULE_DATA_FIELDS
                .iter()
                .filter(|field| field.lean_type != "Bool")
                .position(|candidate| candidate.name == field)
                .expect("generated field");
            8 * (index + 1)
        };
        for field in ["constNames", "constants"] {
            let source = root(&exported, 1) + slot(field);
            let target = root(&server, 2) + slot(field);
            let mut altered = server.clone();
            altered[target..target + 8].copy_from_slice(&exported[source..source + 8]);
            assert!(matches!(
                decode(&altered, limits),
                Err(OleanDecodeError::CompanionDeclaration {
                    part: super::OleanCompanionPart::Server,
                    error: OleanDeclarationError::Shape {
                        what: "constNames[i] != constants[i].name",
                        ..
                    },
                })
            ));
        }

        let mut type_ = Expr::sort(Level::zero());
        for index in 0..32 {
            type_ = Expr::forall_e(
                Name::num(Name::anonymous(), index),
                Expr::sort(Level::zero()),
                type_,
                BinderInfo::Default,
            );
        }
        let larger = axiom("Server", type_);
        let larger_server = encode(std::slice::from_ref(&larger), 2);
        let larger_private = encode(&[public_constants[0].clone(), larger], 3);
        let mut limits =
            OleanDecodeLimits::new(exported.len() + larger_server.len() + larger_private.len());
        let decode_larger = |limits| {
            super::decode_olean_module_artifacts(&exported, &larger_server, &larger_private, limits)
        };
        assert!(decode_larger(limits).is_ok());
        // The private superset is decoded before checking an unshared
        // server. Pair the large server with the small private part too,
        // so a private budget stop cannot mask a skipped server decode.
        assert!(matches!(
            decode(&larger_server, limits),
            Err(OleanDecodeError::CompanionDeclaration {
                part: super::OleanCompanionPart::Server,
                error: OleanDeclarationError::CompanionDeclarationMismatch { name },
            }) if name == Name::from_components(["Server"])
        ));
        limits.declarations.max_objects = 16;
        let private_error = decode_larger(limits).expect_err("large private exceeds its budget");
        assert!(
            matches!(
                private_error,
                OleanDecodeError::CompanionDeclaration {
                    part: super::OleanCompanionPart::Private,
                    error: OleanDeclarationError::Budget { .. },
                }
            ),
            "{private_error:?}"
        );
        assert!(private_error.is_resource_exhaustion());
        let error = decode(&larger_server, limits).expect_err("unshared server exceeds its budget");
        assert!(
            matches!(
                error,
                OleanDecodeError::CompanionDeclaration {
                    part: super::OleanCompanionPart::Server,
                    error: OleanDeclarationError::Budget { .. },
                }
            ),
            "{error:?}"
        );
        assert!(error.is_resource_exhaustion());
        limits.declarations.max_objects = 0;
        assert!(matches!(
            decode(&server, limits),
            Err(OleanDecodeError::Declaration(
                OleanDeclarationError::Budget { .. }
            ))
        ));
    }

    #[test]
    fn public_olean_module_rebuild_door_rederives_a_real_chain_per_part() {
        use super::{
            OleanModulePart, OleanModuleParts, OleanPartRebuild, rebuild_olean_module_artifacts,
        };
        let [exported, server, private] = pinned_prelude_chain();
        let total = exported.len() + server.len() + private.len();

        // The standalone door cannot rebuild a companion: its pointers into
        // the earlier parts resolve nowhere in its own region.
        for companion in [&server, &private] {
            assert!(matches!(
                rebuild_olean_artifact(companion, companion.len()),
                Err(OleanRebuildError::Region(
                    OleanRegionError::PtrOutOfBounds { .. }
                ))
            ));
        }

        let chain = OleanModuleParts {
            exported: &exported,
            server: Some(&server),
            private: Some(&private),
        };
        let rebuilt = rebuild_olean_module_artifacts(chain, total)
            .expect("the real pinned chain rebuilds at exactly its own size");
        assert_eq!(
            rebuilt.iter().map(|part| part.part).collect::<Vec<_>>(),
            OleanModulePart::LOAD_ORDER,
            "one answer per part, in load order"
        );
        for (
            OleanPartRebuild {
                part,
                bytes,
                report,
            },
            original,
        ) in rebuilt.iter().zip([&exported, &server, &private])
        {
            assert!(bytes == original, "{part} rebuilds byte-identically");
            assert!(report.findings.is_empty(), "{part}: {:?}", report.findings);
            assert_eq!(report.nonzero_padding_bytes, 0, "{part}");
            if *part == OleanModulePart::Exported {
                assert_eq!(
                    report.dependency_pointers, 0,
                    "the exported part is standalone"
                );
            } else {
                assert!(
                    report.dependency_pointers > 0,
                    "{part} never crossed into a predecessor"
                );
            }
        }

        // A load-order prefix is what the Reference's reader accepts too.
        let prefix = OleanModuleParts {
            private: None,
            ..chain
        };
        let rebuilt = rebuild_olean_module_artifacts(prefix, total).expect("a prefix rebuilds");
        assert_eq!(rebuilt.len(), 2);
        assert!(rebuilt[1].part == OleanModulePart::Server && rebuilt[1].bytes == server);

        // Typed refusals: a gap in load order, the byte bound over the parts
        // together, and a corrupted companion named as itself.
        let gap = OleanModuleParts {
            server: None,
            ..chain
        };
        let refusal = rebuild_olean_module_artifacts(gap, total)
            .expect_err("a private part without its server part is refused");
        assert_eq!(
            refusal,
            OleanRebuildError::MissingPredecessor {
                part: OleanModulePart::Private,
                missing: OleanModulePart::Server,
            }
        );
        assert!(!refusal.is_resource_exhaustion());

        let refusal = rebuild_olean_module_artifacts(chain, total - 1)
            .expect_err("one byte under the chain's size is refused");
        assert_eq!(
            refusal,
            OleanRebuildError::ArtifactTooLarge {
                bytes: total,
                limit: total - 1,
            }
        );
        assert!(refusal.is_resource_exhaustion());

        let mut corrupted = private.clone();
        corrupted[0] ^= u8::MAX;
        let refusal = rebuild_olean_module_artifacts(
            OleanModuleParts {
                private: Some(&corrupted),
                ..chain
            },
            total,
        )
        .expect_err("a corrupted private part is refused");
        assert_eq!(
            refusal,
            OleanRebuildError::PartRegion {
                part: OleanModulePart::Private,
                error: OleanRegionError::BadMagic,
            }
        );
        assert!(!refusal.is_resource_exhaustion());
    }

    /// Both rebuild doors hold every part's header to the pin (bead
    /// `fln-fur.1`). The rebuild re-derives the header from its parsed fields,
    /// so the codec alone reproduces a forged one byte for byte: the door's
    /// check is the only thing standing between the forgery and a verified
    /// rebuild, and each cell shows that first.
    #[test]
    fn public_olean_rebuild_doors_refuse_a_header_the_pin_did_not_write() {
        use super::{OleanModulePart, OleanModuleParts, rebuild_olean_module_artifacts};
        let offset = |name: &str| {
            fln_olean::format::OLEAN_HEADER_FIELDS
                .iter()
                .find(|field| field.name == name)
                .map(|field| field.offset)
                .expect("a generated header field")
        };
        // `(field, offset, byte)`: flags cleared, Lean `5.32.0`, another commit.
        let forgeries = [
            ("flags", offset("flags"), 0x00),
            ("lean_version", offset("lean_version"), b'5'),
            ("githash", offset("githash"), b'9'),
        ];
        let forge = |bytes: &[u8], at: usize, byte: u8| {
            let mut forged = bytes.to_vec();
            assert_ne!(forged[at], byte, "the edit must change a byte");
            forged[at] = byte;
            forged
        };
        let refused_as = |refusal: &OleanRebuildError, part: OleanModulePart, field: &str| {
            matches!(
                refusal,
                OleanRebuildError::HeaderNotPinned { part: refused, mismatch }
                    if *refused == part && mismatch.field == field
            ) && refusal.to_string().starts_with(&format!(
                "incompatible {part} header: header field `{field}`"
            )) && !refusal.is_resource_exhaustion()
        };

        let standalone = olean_fixture("Init.BinderNameHint.olean");
        for (field, at, byte) in forgeries {
            let forged = forge(&standalone, at, byte);
            let (codec, _) = fln_olean::rebuild::rebuild(&forged).expect("the codec rebuilds it");
            assert!(codec == forged, "{field}: the codec reproduces the forgery");
            let refusal = rebuild_olean_artifact(&forged, forged.len()).expect_err(field);
            assert!(
                refused_as(&refusal, OleanModulePart::Exported, field),
                "{field}: {refusal:?}"
            );
        }
        // The envelope still answers first: a forged header behind a bad magic
        // is refused as the bad magic.
        let mut both = forge(&standalone, offset("githash"), b'9');
        both[0] ^= u8::MAX;
        assert!(matches!(
            rebuild_olean_artifact(&both, both.len()),
            Err(OleanRebuildError::Region(OleanRegionError::BadMagic))
        ));

        let chain = pinned_prelude_chain();
        let total = chain.iter().map(Vec::len).sum();
        let rebuild = |parts: &[Vec<u8>; 3]| {
            rebuild_olean_module_artifacts(
                OleanModuleParts {
                    exported: &parts[0],
                    server: Some(&parts[1]),
                    private: Some(&parts[2]),
                },
                total,
            )
        };
        assert!(
            rebuild(&chain).is_ok(),
            "the unforged pinned chain rebuilds"
        );
        for (index, part) in OleanModulePart::LOAD_ORDER.into_iter().enumerate() {
            for (field, at, byte) in forgeries {
                let mut parts = chain.clone();
                parts[index] = forge(&chain[index], at, byte);
                let loaded: Vec<&[u8]> = parts[..index].iter().map(Vec::as_slice).collect();
                let (codec, _) =
                    fln_olean::rebuild::rebuild_with_dependencies(&parts[index], &loaded)
                        .expect("the codec rebuilds the forged part");
                assert!(
                    codec == parts[index],
                    "{part} {field}: the codec reproduces it"
                );
                let refusal = rebuild(&parts).expect_err("a forged part is refused");
                assert!(
                    refused_as(&refusal, part, field),
                    "{part} {field}: {refusal:?}"
                );
            }
        }
        // Load order decides: an earlier part's forgery is the one reported.
        let mut parts = chain;
        parts[2] = forge(&parts[2], offset("flags"), 0x00);
        parts[1] = forge(&parts[1], offset("githash"), b'9');
        let refusal = rebuild(&parts).expect_err("two forged parts");
        assert!(
            refused_as(&refusal, OleanModulePart::Server, "githash"),
            "{refusal:?}"
        );
    }

    fn nat_type() -> Expr {
        Expr::const_(Name::str(Name::anonymous(), "Nat"), Vec::new())
    }

    fn string_type() -> Expr {
        Expr::const_(Name::str(Name::anonymous(), "String"), Vec::new())
    }

    fn definition(name: &str, value: Expr) -> Declaration {
        typed_definition(name, nat_type(), value)
    }

    fn typed_definition(name: &str, type_: Expr, value: Expr) -> Declaration {
        let name = Name::from_components([name]);
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_,
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name],
        })
    }

    fn axiom(name: &str) -> Declaration {
        Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_: nat_type(),
            },
            is_unsafe: false,
        })
    }

    fn typed_axiom(name: &str, type_: Expr) -> Declaration {
        Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        })
    }

    fn theorem(name: &str, type_: Expr, value: Expr) -> Declaration {
        let name = Name::from_components([name]);
        Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_,
            },
            value,
            all: vec![name],
        })
    }

    fn opaque(name: &str, value: Expr) -> Declaration {
        let name = Name::from_components([name]);
        Declaration::Opaque(OpaqueVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: nat_type(),
            },
            value,
            is_unsafe: false,
            all: vec![name],
        })
    }

    fn partial_sort_definition(name: &str, value: Expr, all: Vec<Name>) -> DefinitionVal {
        DefinitionVal {
            base: ConstantVal {
                name: Name::from_components([name]),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Partial,
            all,
        }
    }

    fn nested_let_definition() -> Declaration {
        definition(
            "chosen",
            Expr::let_e(
                Name::from_components(["x"]),
                nat_type(),
                Expr::lit(Literal::Nat(NatLit::from_u64(41))),
                Expr::bvar(0).expect("one local binder fits the term covenant"),
                false,
            ),
        )
    }

    fn nat_identity_definition(name: &str) -> Declaration {
        identity_definition(name, nat_type())
    }

    fn string_identity_definition(name: &str) -> Declaration {
        identity_definition(name, string_type())
    }

    fn identity_definition(name: &str, parameter_type: Expr) -> Declaration {
        let name = Name::from_components([name]);
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::forall_e(
                    Name::from_components(["value"]),
                    parameter_type.clone(),
                    parameter_type.clone(),
                    BinderInfo::Default,
                ),
            },
            value: Expr::lam(
                Name::from_components(["value"]),
                parameter_type,
                Expr::bvar(0).expect("one first-order parameter fits the term covenant"),
                BinderInfo::Default,
            ),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name],
        })
    }

    fn first_nat_definition(name: &str) -> Declaration {
        let name = Name::from_components([name]);
        let second_type = Expr::forall_e(
            Name::from_components(["second"]),
            nat_type(),
            nat_type(),
            BinderInfo::Default,
        );
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::forall_e(
                    Name::from_components(["first"]),
                    nat_type(),
                    second_type,
                    BinderInfo::Default,
                ),
            },
            value: Expr::lam(
                Name::from_components(["first"]),
                nat_type(),
                Expr::lam(
                    Name::from_components(["second"]),
                    nat_type(),
                    Expr::bvar(1).expect("two Nat parameters fit the term covenant"),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name],
        })
    }

    #[test]
    fn bounded_engine_executes_checked_source_and_returns_the_published_snapshot() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let completed = engine
            .execute_nat_definition(b"def answer := 42", &options, test_limits())
            .expect("the supported source reaches Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the small bounded run must answer completely");
        };

        assert_eq!(
            engine.environment().len(),
            1,
            "the receiver stays immutable"
        );
        assert_eq!(completed.engine.environment().len(), 2);
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
        assert_eq!(completed.base_logical_root, base_root);
        assert_eq!(
            completed.result_logical_root,
            completed.engine.logical_root(&options)
        );
        assert_ne!(completed.base_logical_root, completed.result_logical_root);
        assert!(!completed.flbc_artifact.is_empty());
        assert_eq!(
            completed.checker.schema,
            fln_checker::admit::ADMISSION_SCHEMA
        );
        assert_eq!(
            completed.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        let VmExit::Returned(returned) = completed.exit else {
            panic!("the literal definition must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::Scalar);
        assert_eq!(returned.value.unbox(), 42);
    }

    #[test]
    fn source_run_sidecar_binds_exact_product_toolchain_and_current_coordinates() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let sources: [&[u8]; 2] = [b"def first := 17", b"def answer := first"];
        let completed = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect("the supported batch reaches Golem")
            .into_complete()
            .expect("the bounded batch answers completely");
        let product = completed
            .executions
            .last()
            .expect("the completed batch is nonempty")
            .flbc_artifact
            .clone();
        let sidecar = super::build_source_run_flbc_sidecar(
            &sources,
            &options,
            b"exact toolchain image",
            &completed,
        )
        .expect("the current target has a standard closure");
        let bytes = super::encode_flbc_product_sidecar(&sidecar);
        let verified =
            super::verify_source_run_flbc_sidecar(&bytes, &product, b"exact toolchain image")
                .expect("the exact product closure verifies");
        assert_eq!(verified, sidecar);
        assert_eq!(verified.mode(), Mode::Sound);
        assert_eq!(verified.reproducibility(), ReproducibilityProfile::Standard);

        let mut substituted = product.clone();
        substituted[0] ^= 1;
        assert!(matches!(
            super::verify_source_run_flbc_sidecar(&bytes, &substituted, b"exact toolchain image"),
            Err(super::SourceRunSidecarVerificationError::Binding(
                super::ProductSidecarRefusal::ProductRootMismatch
            ))
        ));
        assert!(matches!(
            super::verify_source_run_flbc_sidecar(&bytes, &product, b"other toolchain image"),
            Err(super::SourceRunSidecarVerificationError::Binding(
                super::ProductSidecarRefusal::ClosureComponentMismatch {
                    component: super::ClosureComponent::Toolchain,
                }
            ))
        ));
        super::verify_source_run_flbc_sidecar(&bytes, &product, b"exact toolchain image")
            .expect("both negative controls recover on exact inputs");
    }

    #[test]
    fn source_program_sidecar_binds_siblings_order_and_each_imported_artifact_part() {
        use super::source_check::modules::execution::{
            SourceModuleExecution, SourceProgramExecution,
        };

        let engine = seeded_engine();
        let options = KVMap::new();
        let names = ["Left", "Right", "Main"].map(|name| Name::from_components([name]));
        let bytes: [&[u8]; 3] = [b"def left := 11", b"def right := 22", b"#eval (42 : Nat)"];
        let mut program = SourceProgramExecution {
            modules: names
                .iter()
                .zip(bytes)
                .map(|(name, source)| SourceModuleExecution {
                    module: name.clone(),
                    commands: engine
                        .execute_source_commands_with_checks(source, &options, test_limits())
                        .unwrap()
                        .into_complete()
                        .unwrap(),
                })
                .collect(),
        };
        let sources: Vec<_> = names
            .iter()
            .zip(bytes)
            .map(|(name, source)| super::SourceModuleInput { name, source })
            .collect();
        // The sidecar hashes artifact inputs; it does not admit them. These
        // distinct byte strings exercise that binding, while the installed
        // CLI tests below this API use genuinely admitted .olean imports.
        let external_names = ["External", "Other"].map(|name| Name::from_components([name]));
        let parts = [
            b"exported".to_vec(),
            b"server".to_vec(),
            b"private".to_vec(),
        ];
        let imports = [
            OleanModuleInput {
                name: &external_names[0],
                artifact: &parts[0],
                server_artifact: Some(&parts[1]),
                private_artifact: Some(&parts[2]),
            },
            OleanModuleInput {
                name: &external_names[1],
                artifact: b"other",
                server_artifact: None,
                private_artifact: None,
            },
        ];
        let build = |sources: &[super::SourceModuleInput<'_>],
                     imports: &[OleanModuleInput<'_>],
                     program: &SourceProgramExecution| {
            super::build_source_program_flbc_sidecar(
                sources,
                imports,
                &options,
                b"exact toolchain image",
                program,
            )
            .unwrap()
        };
        let original = build(&sources, &imports, &program);
        let product = &program
            .modules
            .last()
            .unwrap()
            .commands
            .batch
            .executions
            .last()
            .unwrap()
            .flbc_artifact;
        super::verify_source_run_flbc_sidecar(
            &super::encode_flbc_product_sidecar(&original),
            product,
            b"exact toolchain image",
        )
        .unwrap();

        let mut source_permutation = sources.clone();
        source_permutation.reverse();
        let mut import_permutation = imports;
        import_permutation.reverse();
        assert_eq!(
            build(&source_permutation, &import_permutation, &program),
            original,
            "caller discovery order is not source execution order"
        );

        for part in 0..3 {
            let mut changed = parts.clone();
            changed[part][0] ^= 1;
            let mut modified = imports;
            modified[0] = OleanModuleInput {
                name: &external_names[0],
                artifact: &changed[0],
                server_artifact: Some(&changed[1]),
                private_artifact: Some(&changed[2]),
            };
            let rebound = build(&sources, &modified, &program);
            assert_ne!(
                rebound.component_root(super::ClosureComponent::SemanticInputs),
                original.component_root(super::ClosureComponent::SemanticInputs),
                "artifact part {part} must be bound"
            );
            assert_eq!(
                rebound.product_root(),
                original.product_root(),
                "binding an input never recompiles or changes the product"
            );
        }
        let mut without_private = imports;
        without_private[0].private_artifact = None;
        assert_ne!(
            build(&sources, &without_private, &program).closure_root(),
            original.closure_root()
        );

        let mut changed_source = sources.clone();
        changed_source[0].source = b"def left := 11 -- retained sibling comment";
        let rebound = build(&changed_source, &imports, &program);
        assert_ne!(
            rebound.component_root(super::ClosureComponent::Sources),
            original.component_root(super::ClosureComponent::Sources)
        );
        assert_eq!(rebound.product_root(), original.product_root());

        program.modules.swap(0, 1);
        assert_ne!(
            build(&sources, &imports, &program).closure_root(),
            original.closure_root(),
            "completed sibling order is retained rather than flattened"
        );
        program.modules.swap(0, 1);
        assert_eq!(build(&sources, &imports, &program), original);
        assert!(matches!(
            super::build_source_program_flbc_sidecar(
                &sources[..2],
                &imports,
                &options,
                b"exact toolchain image",
                &program
            ),
            Err(super::SourceRunSidecarBuildError::SourceProgramInputs { .. })
        ));
    }

    #[test]
    fn bv_decide_publishes_only_the_exact_dually_checked_successor() {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let theorem = Name::from_components(["bv.facade.positive"]);
        let outcome = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.positive"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
            )
            .expect("Verdict and the facade council accept the identity theorem");
        let EngineBvDecideOutcome::Proved(publication) = outcome else {
            panic!("a true proposition must produce the only successor-carrying arm");
        };

        assert!(engine.environment().is_empty(), "the receiver is immutable");
        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(publication.base_logical_root, base_root);
        assert_eq!(
            publication.result_logical_root,
            publication.engine.logical_root(&options)
        );
        assert_ne!(publication.result_logical_root, base_root);
        assert!(publication.engine.environment().contains(&theorem));
        let candidate = publication.verdict.reflection().theorem();
        assert_eq!(&candidate.base.name, &theorem);
        assert!(matches!(
            publication.engine.environment().find(&theorem),
            Some(ConstantInfo::Thm(published)) if published == candidate
        ));
        assert_eq!(
            publication.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
    }

    #[test]
    fn bv_decide_counterexample_cancellation_and_exhaustion_have_no_successor() {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let before = engine.logical_root(&options);

        let counterexample = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(false), "bv.facade.counterexample"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
            )
            .expect("false has a completed SAT counterexample");
        assert!(matches!(
            counterexample,
            EngineBvDecideOutcome::Counterexample(_)
        ));
        assert!(counterexample.publication().is_none());

        let cancelled = std::sync::atomic::AtomicBool::new(true);
        let cancellation = engine
            .decide_bv_with_cancel(
                bv_request(BoolExpr::Constant(true), "bv.facade.cancelled"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
                Some(&cancelled),
            )
            .expect("cancellation is a typed non-answer");
        assert!(matches!(
            cancellation,
            EngineBvDecideOutcome::Inconclusive(EngineBvDecideInconclusive::Verdict(
                fln_verdict::BvDecideInconclusive::Pipeline(_)
            ))
        ));
        assert!(cancellation.publication().is_none());

        let mut exhausted_limits = EngineBvDecideLimits::new(test_budget());
        exhausted_limits.verdict.bitblast.max_ast_nodes = 0;
        let exhausted = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.exhausted"),
                &options,
                exhausted_limits,
            )
            .expect("resource exhaustion is a typed non-answer");
        assert!(matches!(
            exhausted,
            EngineBvDecideOutcome::Inconclusive(EngineBvDecideInconclusive::Verdict(
                fln_verdict::BvDecideInconclusive::Bitblast(_)
            ))
        ));
        assert!(exhausted.publication().is_none());
        assert_eq!(engine.logical_root(&options), before);
        assert!(engine.environment().is_empty());
    }

    #[test]
    fn bv_decide_facade_checker_veto_is_atomic_and_recoverable() {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let term = fln_checker::term::TermBudget::new(0, 0).with_max_arena_nodes(0);
        let whnf = fln_checker::whnf::WhnfBudget::new(0, 0, term);
        let inference = fln_checker::infer::InferenceBudget::new(0, 0, term, term).with_whnf(whnf);
        let mut constrained = EngineBvDecideLimits::new(test_budget());
        constrained.admission.checker.admission =
            CheckerAdmissionBudget::new(inference, whnf, inference.defeq);

        let raw = fln_verdict::bv_decide(
            engine.environment(),
            bv_request(BoolExpr::Constant(true), "bv.facade.raw-candidate"),
            constrained.verdict,
        );
        assert!(matches!(raw, fln_verdict::BvDecideOutcome::Candidate(_)));
        assert!(
            engine.environment().is_empty(),
            "a raw Verdict candidate must carry no environment successor"
        );

        let error = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.vetoed"),
                &options,
                constrained,
            )
            .expect_err("the facade checker non-answer must veto the Verdict successor");
        assert!(matches!(
            error,
            EngineBvDecideError::Admission(EngineAdmissionError::CouncilNoAnswer {
                ref summary
            }) if summary.contains("fln-checker") && summary.contains("no answer")
        ));
        assert_eq!(engine.logical_root(&options), before);
        assert!(engine.environment().is_empty());

        let recovered = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.recovered"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
            )
            .expect("a veto does not poison the immutable receiver");
        assert!(matches!(recovered, EngineBvDecideOutcome::Proved(_)));
    }

    #[test]
    fn bv_decide_duplicate_is_a_refusal_without_a_second_successor() {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let first = engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.duplicate"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
            )
            .expect("the first theorem publishes");
        let EngineBvDecideOutcome::Proved(first) = first else {
            panic!("the first theorem must publish");
        };
        let successor_root = first.engine.logical_root(&options);
        let duplicate = first
            .engine
            .decide_bv(
                bv_request(BoolExpr::Constant(true), "bv.facade.duplicate"),
                &options,
                EngineBvDecideLimits::new(test_budget()),
            )
            .expect("a duplicate is a completed Verdict refusal");
        assert!(
            matches!(
                &duplicate,
                EngineBvDecideOutcome::Refused(fln_verdict::BvDecideRefusal::Reflection(
                    fln_verdict::ReflectedTheoremRefusal::Kernel {
                        class: RejectClass::AlreadyDeclared,
                        ..
                    }
                ))
            ),
            "unexpected duplicate outcome: {duplicate:?}"
        );
        assert!(duplicate.publication().is_none());
        assert_eq!(first.engine.logical_root(&options), successor_root);
        assert_eq!(first.engine.environment().len(), 1);
    }

    #[test]
    fn independent_checker_non_answer_vetoes_publication() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let term = fln_checker::term::TermBudget::new(0, 0).with_max_arena_nodes(0);
        let whnf = fln_checker::whnf::WhnfBudget::new(0, 0, term);
        let inference = fln_checker::infer::InferenceBudget::new(0, 0, term, term).with_whnf(whnf);
        let mut constrained = test_limits();
        constrained.checker.admission =
            CheckerAdmissionBudget::new(inference, whnf, inference.defeq);

        let error = engine
            .execute_nat_definition(b"def answer := 42", &options, constrained)
            .expect_err("a checker non-answer must consume the publication capability");
        assert!(matches!(
            error,
            EngineExecutionError::CouncilNoAnswer { ref summary }
                if summary.contains("fln-checker") && summary.contains("no answer")
        ));
        assert_eq!(engine.logical_root(&options), before);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let control = engine
            .execute_nat_definition(b"def answer := 42", &options, test_limits())
            .expect("the same declaration completes when the checker can answer");
        assert!(
            matches!(&control, Outcome::Complete(_)),
            "the checker control must answer completely"
        );
        let Outcome::Complete(control) = control else {
            return;
        };
        assert_eq!(
            control.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(
            control
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
    }

    #[test]
    fn retained_checker_projection_advances_under_a_single_candidate_budget() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let answer = engine
            .execute_nat_definition(b"def answer := 41", &options, test_limits())
            .expect("the first definition establishes the retained checker projection");
        assert!(
            matches!(&answer, Outcome::Complete(_)),
            "the small bounded run must answer completely"
        );
        let Outcome::Complete(answer) = answer else {
            return;
        };

        let mut candidate_only = test_limits();
        candidate_only.checker.environment = fln_checker::environment::EnvironmentBudget::new(
            u64::MAX,
            1,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        );
        let answer_name = Name::from_components(["answer"]);
        let copy_name = Name::from_components(["copy"]);
        let copied = answer
            .engine
            .execute_definition(
                definition("copy", Expr::const_(answer_name.clone(), Vec::new())),
                &options,
                candidate_only,
            )
            .expect("a retained base leaves the one-constant budget for the candidate");
        assert!(
            matches!(&copied, Outcome::Complete(_)),
            "the retained checker projection must answer completely"
        );
        let Outcome::Complete(copied) = copied else {
            return;
        };
        assert!(copied.engine.environment().contains(&copy_name));
        assert!(
            matches!(&copied.exit, VmExit::Returned(_)),
            "the checked dependency must execute after retained admission"
        );
        let VmExit::Returned(returned) = copied.exit else {
            return;
        };
        assert_eq!(returned.value.unbox(), 41);

        let uncached = Engine::from_environment(answer.engine.environment().clone());
        let before = uncached.logical_root(&options);
        let error = uncached
            .execute_definition(
                definition("uncached", Expr::const_(answer_name, Vec::new())),
                &options,
                candidate_only,
            )
            .expect_err("the same budget cannot reconstruct a two-constant base");
        assert!(matches!(
            error,
            EngineExecutionError::CouncilNoAnswer { ref summary }
                if summary.contains("fln-checker") && summary.contains("no answer")
        ));
        assert_eq!(uncached.logical_root(&options), before);
        assert!(
            !uncached
                .environment()
                .contains(&Name::from_components(["uncached"]))
        );
    }

    #[test]
    fn nat_seed_requires_the_independent_checker_and_recovers_atomically() {
        let term = fln_checker::term::TermBudget::new(0, 0).with_max_arena_nodes(0);
        let whnf = fln_checker::whnf::WhnfBudget::new(0, 0, term);
        let inference = fln_checker::infer::InferenceBudget::new(0, 0, term, term).with_whnf(whnf);
        let mut constrained = EngineAdmissionLimits::new(test_budget());
        constrained.checker.admission =
            CheckerAdmissionBudget::new(inference, whnf, inference.defeq);

        let error = Engine::with_nat_seed(constrained)
            .expect_err("a checker non-answer must veto even the Nat seed successor");
        assert!(matches!(
            error,
            EngineAdmissionError::CouncilNoAnswer { ref summary }
                if summary.contains("fln-checker") && summary.contains("no answer")
        ));

        let recovered = Engine::with_nat_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the unchanged seed recovers when the checker can answer")
            .into_complete()
            .expect("the bounded seed admission answers completely");
        assert_eq!(recovered.environment().len(), 1);
        assert!(
            recovered
                .environment()
                .contains(&Name::from_components(["Nat"]))
        );

        let mut candidate_only = EngineAdmissionLimits::new(test_budget());
        candidate_only.checker.environment = fln_checker::environment::EnvironmentBudget::new(
            u64::MAX,
            1,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        );
        let successor = recovered
            .admit_declaration(axiom("after_seed"), &KVMap::new(), candidate_only)
            .expect("the retained seed projection leaves one row for the candidate")
            .into_complete()
            .expect("the candidate admission answers completely");
        assert!(
            successor
                .engine
                .environment()
                .contains(&Name::from_components(["after_seed"]))
        );
    }

    #[test]
    fn admission_only_axioms_publish_and_retain_the_checker_projection() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let first = engine
            .admit_declaration(
                axiom("first_postulate"),
                &options,
                EngineAdmissionLimits::new(test_budget()),
            )
            .expect("K1 and the independent checker both admit the axiom");
        assert!(
            matches!(&first, Outcome::Complete(_)),
            "the bounded axiom admission must answer completely"
        );
        let Outcome::Complete(first) = first else {
            return;
        };

        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(engine.environment().len(), 1, "the receiver is immutable");
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["first_postulate"]))
        );
        assert!(
            first
                .engine
                .environment()
                .contains(&Name::from_components(["first_postulate"]))
        );
        assert_eq!(first.base_logical_root, base_root);
        assert_eq!(
            first.result_logical_root,
            first.engine.logical_root(&options)
        );
        assert_eq!(first.checker.ground, CheckerAdmissionGround::AxiomPreamble);

        let mut candidate_only = EngineAdmissionLimits::new(test_budget());
        candidate_only.checker.environment = fln_checker::environment::EnvironmentBudget::new(
            u64::MAX,
            1,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        );
        // The candidate cites `first_postulate`, whose own type cites `Nat`: a
        // two-row base that only a retained projection can supply under a
        // one-row budget.
        let cites_first = || {
            definition(
                "second_postulate",
                Expr::const_(Name::from_components(["first_postulate"]), Vec::new()),
            )
        };
        let second = first
            .engine
            .admit_declaration(cites_first(), &options, candidate_only)
            .expect("the retained projection leaves the one-row budget for the candidate");
        assert!(
            matches!(&second, Outcome::Complete(_)),
            "the retained checker projection must answer completely"
        );
        let Outcome::Complete(second) = second else {
            return;
        };
        assert!(
            second
                .engine
                .environment()
                .contains(&Name::from_components(["second_postulate"]))
        );

        let uncached = Engine::from_environment(first.engine.environment().clone());
        let uncached_root = uncached.logical_root(&options);
        let error = uncached
            .admit_declaration(cites_first(), &options, candidate_only)
            .expect_err("the same budget cannot reconstruct the multi-row base");
        assert!(matches!(
            error,
            EngineAdmissionError::CouncilNoAnswer { ref summary }
                if summary.contains("fln-checker") && summary.contains("no answer")
        ));
        assert_eq!(uncached.logical_root(&options), uncached_root);
        assert!(
            !uncached
                .environment()
                .contains(&Name::from_components(["second_postulate"]))
        );
    }

    #[test]
    fn a_subsuming_olean_repeat_is_planned_then_its_own_body_is_rechecked() {
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(test_budget());
        let admit = |engine: &Engine, declaration: Declaration| -> Engine {
            match engine.admit_declaration(declaration, &options, limits) {
                Ok(Outcome::Complete(admitted)) => Some(admitted.engine),
                _ => None,
            }
            .expect("setup admission must complete")
        };
        let nat = nat_type();
        let proposition = Expr::const_(Name::from_components(["P"]), Vec::new());
        let proof = Expr::const_(Name::from_components(["h"]), Vec::new());
        let statement = |binder: &str, info: BinderInfo| {
            Expr::forall_e(
                Name::from_components([binder]),
                nat.clone(),
                proposition.clone(),
                info,
            )
        };
        let engine = admit(
            &seeded_engine(),
            typed_axiom("P", Expr::sort(Level::zero())),
        );
        let engine = admit(&engine, typed_axiom("h", proposition.clone()));
        let first_body = Expr::lam(
            Name::from_components(["x"]),
            nat.clone(),
            proof.clone(),
            BinderInfo::Default,
        );
        let engine = admit(
            &engine,
            theorem("t", statement("x", BinderInfo::Default), first_body),
        );
        let root = engine.logical_root(&options);

        // A repeat the Reference's rule admits: renamed binders and a different
        // binder style in the statement, and its own proof term.
        let repeat = |value: Expr| match theorem("t", statement("y", BinderInfo::Implicit), value) {
            Declaration::Thm(theorem) => ConstantInfo::Thm(theorem),
            _ => unreachable!("theorem() builds a theorem"),
        };
        let own_body = Expr::lam(
            Name::from_components(["y"]),
            nat.clone(),
            proof.clone(),
            BinderInfo::Implicit,
        );
        let olean_limits = OleanCheckLimits::new(1 << 20, test_budget());
        let plan =
            super::plan_olean_declarations(engine.environment(), &[repeat(own_body)], olean_limits)
                .expect("the Reference's import accepts a subsuming repeat");
        assert!(plan.order.is_empty() && plan.already_present.is_empty());
        assert_eq!(plan.subsumed.len(), 1);

        let rechecked = match engine
            .recheck_subsumed_repeats(plan.subsumed, &options, limits, ReadingCheck::Unread)
            .expect("a well-typed repeat body rechecks")
        {
            Outcome::Complete(rechecked) => Some(rechecked),
            _ => None,
        }
        .expect("the recheck answers completely");
        assert_eq!(rechecked.len(), 1);
        assert_eq!(rechecked[0].name, Name::from_components(["t"]));
        assert_eq!(
            rechecked[0].checker.expect("release agreement").ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert_eq!(
            engine.logical_root(&options),
            root,
            "the recheck publishes nothing"
        );

        // The repeat's own body is what gets checked: a proof of `P` where a
        // proof of `∀ y, P` is due is refused.
        let bad =
            super::plan_olean_declarations(engine.environment(), &[repeat(proof)], olean_limits)
                .expect("the statement still subsumes");
        assert!(
            engine
                .recheck_subsumed_repeats(bad.subsumed, &options, limits, ReadingCheck::Unread)
                .is_err(),
            "an ill-typed repeat body must not be counted as checked"
        );

        // A repeat whose statement differs is not subsumed.
        let other = match theorem(
            "t",
            proposition.clone(),
            Expr::const_(Name::from_components(["h"]), Vec::new()),
        ) {
            Declaration::Thm(theorem) => ConstantInfo::Thm(theorem),
            _ => unreachable!("theorem() builds a theorem"),
        };
        assert!(matches!(
            super::plan_olean_declarations(engine.environment(), &[other], olean_limits),
            Err(OleanCheckError::DuplicateDeclaration { .. })
        ));
    }

    #[test]
    fn frontier_engines_keep_a_base_only_while_a_later_module_starts_from_it() {
        use super::{FrontierEngines, frontier_base_of};
        use std::collections::BTreeSet;
        use std::sync::Arc;
        // 1 and 2 import 0; 3 imports 1 and 2, whose closures tie in size, so 3
        // starts from the earlier, 1. Neither 2 nor 3 is anyone's base.
        let dependencies: Vec<BTreeSet<usize>> = vec![
            BTreeSet::new(),
            BTreeSet::from([0]),
            BTreeSet::from([0]),
            BTreeSet::from([1, 2]),
        ];
        let closures: Vec<Arc<BTreeSet<usize>>> = vec![
            Arc::new(BTreeSet::from([0])),
            Arc::new(BTreeSet::from([0, 1])),
            Arc::new(BTreeSet::from([0, 2])),
            Arc::new(BTreeSet::from([0, 1, 2, 3])),
        ];
        let base_of: Vec<_> = (0..4)
            .map(|index| frontier_base_of(&dependencies, &closures, |p| p, index))
            .collect();
        assert_eq!(base_of, vec![None, Some(0), Some(0), Some(1)]);
        let mut engines = FrontierEngines::new(base_of);
        for index in 0..4 {
            engines.keep(index, Some(Engine::builder().build_empty().admitted()));
        }
        let kept = |engines: &FrontierEngines| -> Vec<bool> {
            engines.engines.iter().map(Option::is_some).collect()
        };
        assert_eq!(kept(&engines), [true, true, false, false]);
        // 1 is dispatched from 0, which 2 still needs.
        assert!(engines.release(1, &closures, true).unwrap().is_some());
        assert_eq!(kept(&engines), [true, true, false, false]);
        // 2 is decided without a check (blocked): 0 has no user left.
        assert!(engines.release(2, &closures, false).unwrap().is_none());
        assert_eq!(kept(&engines), [false, true, false, false]);
        let base = engines
            .release(3, &closures, true)
            .unwrap()
            .expect("3 starts from 1");
        assert_eq!(*base.closure, BTreeSet::from([0, 1]));
        assert_eq!(kept(&engines), [false, false, false, false]);
        // A module released twice is an invariant failure, never a silent reuse.
        assert!(engines.release(3, &closures, true).is_err());
    }

    #[test]
    fn frontier_closures_merge_a_repeated_name_by_the_import_rule() {
        use super::{ConstantInfo, merge_frontier_entry};
        let name = || Name::from_components(["t"]);
        let constant = |label: &str| Expr::const_(Name::from_components([label]), Vec::new());
        let theorem = |type_: Expr, value: Expr| {
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: name(),
                    level_params: Vec::new(),
                    type_,
                },
                value,
                all: vec![name()],
            })
        };
        let axiom = |label: &str, type_: Expr| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: Name::from_components([label]),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        let mut base = Environment::new();
        for (label, type_) in [
            ("P", Expr::sort(Level::zero())),
            ("Q", Expr::sort(Level::zero())),
            ("h1", constant("P")),
            ("h2", constant("P")),
        ] {
            base = base.add_decl(axiom(label, type_)).expect("unique");
        }
        let entry = |info: ConstantInfo| {
            base.add_decl(info)
                .expect("unique")
                .entry(&name())
                .expect("present")
        };
        let first = base
            .add_decl(theorem(constant("P"), constant("h1")))
            .expect("unique");

        // An absent name is added, digest and all.
        let added =
            merge_frontier_entry(base.clone(), &entry(theorem(constant("P"), constant("h1"))))
                .expect("absent");
        assert_eq!(added, first);
        // An identical copy is already there.
        let identical = merge_frontier_entry(
            first.clone(),
            &entry(theorem(constant("P"), constant("h1"))),
        )
        .expect("identical");
        assert_eq!(identical, first);
        // The same statement with another proof subsumes: the present copy stays.
        let subsumed = merge_frontier_entry(
            first.clone(),
            &entry(theorem(constant("P"), constant("h2"))),
        )
        .expect("subsumed");
        assert_eq!(subsumed, first);
        // Another statement cannot be imported beside it.
        assert!(matches!(
            merge_frontier_entry(first, &entry(theorem(constant("Q"), constant("h1")))),
            Err(OleanCheckError::DuplicateDeclaration { name: refused }) if refused == name()
        ));
    }

    /// The frontier's union engine exists only when the accepted modules merge:
    /// two modules that never import each other may each declare a different
    /// `main`, and then the union is that duplicate, never a lost run.
    #[test]
    fn the_union_of_accepted_modules_is_refused_only_for_a_real_duplicate() {
        use super::{ConstantInfo, FrontierAccepted};
        let main = || Name::from_components(["main"]);
        let axiom = |name: Name, type_: Expr| {
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name,
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        let module = |index: usize, label: &str, type_: Expr| FrontierAccepted {
            index,
            position: index,
            name: Name::from_components([label]),
            admitted: vec![
                Environment::new()
                    .add_decl(axiom(main(), type_))
                    .expect("unique")
                    .entry(&main())
                    .expect("present"),
            ],
        };
        let engine = Engine::from_environment(Environment::new());
        let prop = Expr::sort(Level::zero());
        let ty = Expr::sort(Level::one());

        let same = engine
            .frontier_union_engine([&module(0, "A", prop.clone()), &module(1, "B", prop.clone())])
            .expect("an identical declaration merges");
        assert!(same.environment.entry(&main()).is_some());
        assert_eq!(
            same.imported_modules().iter().cloned().collect::<Vec<_>>(),
            [Name::from_components(["A"]), Name::from_components(["B"])]
        );
        assert!(matches!(
            engine.frontier_union_engine([&module(0, "A", prop), &module(1, "B", ty)]),
            Err(OleanCheckError::DuplicateDeclaration { name }) if name == main()
        ));
    }

    #[test]
    fn checker_projection_covers_reachable_constants_and_drops_base_proofs() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(test_budget());
        let admit = |engine: &Engine, declaration: Declaration| -> Engine {
            match engine.admit_declaration(declaration, &options, limits) {
                Ok(Outcome::Complete(admitted)) => Some(admitted.engine),
                _ => None,
            }
            .expect("setup admission must complete")
        };
        let proposition = Name::from_components(["P"]);
        let engine = admit(&engine, typed_axiom("P", Expr::sort(Level::zero())));
        let engine = admit(
            &engine,
            typed_axiom("h", Expr::const_(proposition.clone(), Vec::new())),
        );
        let engine = admit(
            &engine,
            theorem(
                "proved",
                Expr::const_(proposition.clone(), Vec::new()),
                Expr::const_(Name::from_components(["h"]), Vec::new()),
            ),
        );

        let uncached = Engine::from_environment(engine.environment().clone());
        let statement = Expr::const_(proposition, Vec::new());
        let proof = Expr::const_(Name::from_components(["proved"]), Vec::new());
        let again = Name::from_components(["again"]);
        let before = uncached.logical_root(&options);
        let wrong = uncached
            .admit_declaration(
                theorem("again", statement.clone(), statement.clone()),
                &options,
                limits,
            )
            .expect_err("the proposition itself cannot serve as its proof");
        assert!(matches!(
            wrong,
            EngineAdmissionError::KernelRejected {
                class: RejectClass::DefinitionTypeMismatch,
                ..
            }
        ));
        assert_eq!(uncached.logical_root(&options), before);
        assert!(!uncached.environment().contains(&again));

        let admission = uncached
            .admit_declaration(
                theorem("again", statement.clone(), proof.clone()),
                &options,
                limits,
            )
            .expect("the cited theorem proves the statement")
            .into_complete()
            .expect("the council must answer");
        assert_eq!(
            admission.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        let cited = admission.engine;
        let Some(ConstantInfo::Thm(published)) = cited.environment().find(&again) else {
            panic!("the admitted candidate must be published as a theorem");
        };
        assert_eq!(published.base.type_, statement);
        assert_eq!(published.value, proof);
        let projection = cited
            .checker_environment
            .as_ref()
            .expect("admission retains the projection it checked against");
        let wire = |name: &str| {
            super::decode_checker_name(
                &Name::from_components([name]),
                super::CheckerExecutionLimits::default().decode,
            )
            .expect("test names project")
        };
        let proved = projection
            .find(&wire("proved"))
            .expect("the cited theorem is projected");
        assert_eq!(proved.kind(), super::CheckerConstantKind::Theorem);
        assert!(proved.has_elided_theorem_body());
        assert!(
            proved.body_value().is_none(),
            "a base theorem is projected without its proof"
        );
        assert!(
            projection.find(&wire("h")).is_none(),
            "a constant reached only through a base proof is not projected"
        );
        assert!(projection.find(&wire("P")).is_some());
        // A checked candidate becomes a base entry for the next admission.
        // Its retained projection must identify a hydratable theorem, while
        // the authoritative environment above keeps the exact checked proof.
        let retained = projection.find(&wire("again")).expect("retained candidate");
        assert_eq!(retained.kind(), super::CheckerConstantKind::Theorem);
        assert_eq!(retained.type_(), proved.type_());
        assert!(retained.has_elided_theorem_body());
        assert!(retained.body_value().is_none());
    }

    #[test]
    fn admission_only_theorems_and_opaques_are_checked_and_published() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(test_budget());
        let base_root = engine.logical_root(&options);

        let proposition_name = Name::from_components(["P"]);
        let proposition = engine
            .admit_declaration(
                typed_axiom("P", Expr::sort(Level::zero())),
                &options,
                limits,
            )
            .expect("the proposition constant is admitted");
        let Outcome::Complete(proposition) = proposition else {
            panic!("the proposition admission must answer completely");
        };
        let proof_name = Name::from_components(["h"]);
        let proof = proposition
            .engine
            .admit_declaration(
                typed_axiom("h", Expr::const_(proposition_name.clone(), Vec::new())),
                &options,
                limits,
            )
            .expect("the proof axiom is admitted");
        let Outcome::Complete(proof) = proof else {
            panic!("the proof admission must answer completely");
        };

        let theorem_name = Name::from_components(["proved"]);
        let theorem_admission = proof
            .engine
            .admit_declaration(
                theorem(
                    "proved",
                    Expr::const_(proposition_name, Vec::new()),
                    Expr::const_(proof_name.clone(), Vec::new()),
                ),
                &options,
                limits,
            )
            .expect("K1 and the independent checker admit the theorem");
        let Outcome::Complete(theorem_admission) = theorem_admission else {
            panic!("the theorem admission must answer completely");
        };
        assert_eq!(
            theorem_admission.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(
            theorem_admission
                .engine
                .environment()
                .contains(&theorem_name)
        );
        match theorem_admission.engine.environment().find(&theorem_name) {
            Some(ConstantInfo::Thm(value)) => {
                assert_eq!(value.value, Expr::const_(proof_name, Vec::new()));
            }
            other => panic!("published theorem was not queryable as a theorem: {other:?}"),
        }

        let opaque_name = Name::from_components(["sealedNat"]);
        let opaque_admission = theorem_admission
            .engine
            .admit_declaration(
                opaque("sealedNat", Expr::lit(Literal::Nat(NatLit::from_u64(7)))),
                &options,
                limits,
            )
            .expect("K1 and the independent checker admit the opaque");
        let Outcome::Complete(opaque_admission) = opaque_admission else {
            panic!("the opaque admission must answer completely");
        };
        assert_eq!(
            opaque_admission.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(opaque_admission.engine.environment().contains(&opaque_name));
        assert!(matches!(
            opaque_admission.engine.environment().find(&opaque_name),
            Some(ConstantInfo::Opaque(value))
                if value.value == Expr::lit(Literal::Nat(NatLit::from_u64(7)))
        ));
        assert_eq!(
            opaque_admission.result_logical_root,
            opaque_admission.engine.logical_root(&options)
        );

        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&theorem_name));
        assert!(!engine.environment().contains(&opaque_name));

        let rejected_name = Name::from_components(["notATheorem"]);
        let before_rejection = opaque_admission.engine.logical_root(&options);
        let rejection = opaque_admission
            .engine
            .admit_declaration(
                theorem(
                    "notATheorem",
                    nat_type(),
                    Expr::lit(Literal::Nat(NatLit::from_u64(9))),
                ),
                &options,
                limits,
            )
            .expect_err("a theorem whose statement is Nat is rejected");
        assert!(matches!(
            rejection,
            EngineAdmissionError::KernelRejected {
                class: RejectClass::TheoremNotProp,
                ..
            }
        ));
        assert_eq!(
            opaque_admission.engine.logical_root(&options),
            before_rejection
        );
        assert!(
            !opaque_admission
                .engine
                .environment()
                .contains(&rejected_name)
        );
    }

    #[test]
    fn admission_only_mutual_definitions_are_checked_published_and_failure_atomic() {
        let engine = Engine::from_environment(Environment::new());
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(test_budget());
        let base_root = engine.logical_root(&options);

        let left_name = Name::from_components(["mutualLeft"]);
        let right_name = Name::from_components(["mutualRight"]);
        let members = vec![left_name.clone(), right_name.clone()];
        let left = partial_sort_definition(
            "mutualLeft",
            Expr::const_(right_name.clone(), Vec::new()),
            members.clone(),
        );
        let right = partial_sort_definition(
            "mutualRight",
            Expr::const_(left_name.clone(), Vec::new()),
            members,
        );
        let admitted = engine
            .admit_declaration(
                Declaration::Mutual(vec![left.clone(), right.clone()]),
                &options,
                limits,
            )
            .expect("K1 and the independent checker admit genuine mutual recursion");
        let Outcome::Complete(admitted) = admitted else {
            panic!("the mutual admission must answer completely");
        };

        assert_eq!(
            admitted.checker.ground,
            CheckerAdmissionGround::PartialQuarantine
        );
        assert_eq!(admitted.base_logical_root, base_root);
        assert_eq!(
            admitted.result_logical_root,
            admitted.engine.logical_root(&options)
        );
        assert_eq!(
            admitted.engine.environment().find(&left_name),
            Some(&ConstantInfo::Defn(left))
        );
        assert_eq!(
            admitted.engine.environment().find(&right_name),
            Some(&ConstantInfo::Defn(right))
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(engine.environment().is_empty());

        let mut candidate_only = limits;
        candidate_only.checker.environment = fln_checker::environment::EnvironmentBudget::new(
            u64::MAX,
            1,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
        );
        let follower_name = Name::from_components(["mutualFollower"]);
        let retained = admitted
            .engine
            .admit_declaration(
                typed_axiom("mutualFollower", Expr::sort(Level::zero())),
                &options,
                candidate_only,
            )
            .expect("the retained checker block leaves one-row budget for its consumer");
        let Outcome::Complete(retained) = retained else {
            panic!("the retained checker projection must answer completely");
        };
        assert!(retained.engine.environment().contains(&follower_name));

        // The follower cites nothing, so an uncached engine projects none of
        // the block: the checker base covers what a candidate reaches, not the
        // whole environment. (The checker quarantines partial definitions, so
        // no admissible candidate can cite this block to force it back in.)
        let uncached = Engine::from_environment(admitted.engine.environment().clone());
        let uncached_name = Name::from_components(["uncachedMutualFollower"]);
        let unrelated = uncached
            .admit_declaration(
                typed_axiom("uncachedMutualFollower", Expr::sort(Level::zero())),
                &options,
                candidate_only,
            )
            .expect("an unrelated candidate does not pay to project the block");
        let unrelated = match unrelated {
            Outcome::Complete(unrelated) => Some(unrelated),
            _ => None,
        }
        .expect("the uncached admission must answer completely");
        assert!(unrelated.engine.environment().contains(&uncached_name));
        let projection = unrelated
            .engine
            .checker_environment
            .as_ref()
            .expect("admission retains the projection it checked against");
        assert_eq!(
            projection.len(),
            1,
            "only the candidate itself is projected"
        );

        let bad_left_name = Name::from_components(["badMutualLeft"]);
        let bad_right_name = Name::from_components(["badMutualRight"]);
        let bad_members = vec![bad_left_name.clone(), bad_right_name.clone()];
        let good_first = partial_sort_definition(
            "badMutualLeft",
            Expr::const_(bad_right_name.clone(), Vec::new()),
            bad_members.clone(),
        );
        let bad_second =
            partial_sort_definition("badMutualRight", Expr::sort(Level::zero()), bad_members);
        let rejection = engine
            .admit_declaration(
                Declaration::Mutual(vec![good_first, bad_second]),
                &options,
                limits,
            )
            .expect_err("a late mutual-member body mismatch rejects the whole block");
        assert!(matches!(
            rejection,
            EngineAdmissionError::KernelRejected {
                class: RejectClass::DefinitionTypeMismatch,
                ..
            }
        ));
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&bad_left_name));
        assert!(!engine.environment().contains(&bad_right_name));
    }

    #[test]
    fn admission_batch_hides_a_valid_prefix_and_recovers_after_rejection() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let limits = EngineAdmissionLimits::new(test_budget());
        let declarations = [axiom("postulate"), axiom("postulate")];
        let error = engine
            .admit_declarations(&declarations, &options, limits)
            .expect_err("the duplicate second declaration aborts the whole batch");
        assert!(matches!(
            error,
            EngineAdmissionError::BatchDeclaration {
                index: 1,
                error,
            } if matches!(
                error.as_ref(),
                EngineAdmissionError::KernelRejected {
                    class: RejectClass::AlreadyDeclared,
                    ..
                }
            )
        ));
        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(engine.environment().len(), 1);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["postulate"]))
        );

        let corrected = [axiom("first_postulate"), axiom("second_postulate")];
        let completed = engine
            .admit_declarations(&corrected, &options, limits)
            .expect("the original snapshot accepts a corrected batch");
        assert!(
            matches!(&completed, Outcome::Complete(_)),
            "the corrected batch must answer completely"
        );
        let Outcome::Complete(completed) = completed else {
            return;
        };
        assert_eq!(completed.admissions.len(), 2);
        assert_eq!(completed.engine.environment().len(), 3);
        assert_eq!(completed.base_logical_root, base_root);
        assert_eq!(
            completed.admissions[0].result_logical_root,
            completed.admissions[1].base_logical_root
        );
        assert_eq!(
            completed.result_logical_root,
            completed.engine.logical_root(&options)
        );
    }

    #[test]
    fn bounded_engine_refuses_unsupported_source_without_mutating_its_snapshot() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let before = engine.environment().clone();
        let error = engine
            .execute_nat_definition(b"theorem answer : True := trivial", &options, test_limits())
            .expect_err("unsupported syntax is an explicit frontend refusal");

        assert!(matches!(error, EngineExecutionError::Frontend(_)));
        assert_eq!(engine.environment(), &before);
        assert_eq!(engine.environment().len(), 1);
    }

    #[test]
    fn bounded_engine_reports_duplicate_kernel_refusal_without_running_golem() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let first = engine
            .execute_nat_definition(b"def answer := 42", &options, test_limits())
            .expect("first definition is accepted");
        let Outcome::Complete(first) = first else {
            panic!("the small bounded run must answer completely");
        };
        let error = first
            .engine
            .execute_nat_definition(b"def answer := 7", &options, test_limits())
            .expect_err("duplicate name must not publish or execute");

        assert!(matches!(
            error,
            EngineExecutionError::KernelRejected {
                class: RejectClass::AlreadyDeclared,
                ref message,
            } if message.contains("answer")
        ));
        assert_eq!(first.engine.environment().len(), 2);
    }

    #[test]
    fn bounded_engine_preserves_vm_resource_exhaustion_as_a_non_answer() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let mut limits = test_limits();
        limits.vm.max_steps = 0;
        let outcome = engine
            .execute_nat_definition(b"def answer := 42", &options, limits)
            .expect("resource exhaustion is not a pipeline refusal");

        assert!(matches!(outcome, Outcome::Inconclusive(_)));
        assert_eq!(
            engine.environment().len(),
            1,
            "an inconclusive run cannot expose a published successor"
        );
    }

    #[test]
    fn engine_execution_binds_max_heartbeats_from_the_same_command_options() {
        reset_runtime_heartbeats();
        let program = heartbeat_program(1_001, true);
        let mut options = KVMap::new();
        options.insert(
            Name::from_components(["maxHeartbeats"]),
            DataValue::OfNat(1),
        );
        let outcome = execute_golem_with_options(&program, &options, VmExecutionLimits::default());
        let Outcome::Inconclusive(inconclusive) = outcome else {
            panic!("one command option unit must stop at 1,001 allocation heartbeats");
        };
        assert!(matches!(
            inconclusive.cause,
            InconclusiveCause::ResourceExhausted { usage }
                if usage.allowed == 1_000
                    && usage.observed == 1_001
                    && usage.reason
                        == ResourceReason::Heartbeats {
                            consumed: 1_001,
                            limit: 1_000,
                        }
        ));
        assert!(
            inconclusive
                .progress
                .as_deref()
                .is_some_and(|progress| progress.text().contains("Facade.Options"))
        );

        options.insert(
            Name::from_components(["maxHeartbeats"]),
            DataValue::OfNat(0),
        );
        let Outcome::Complete(VmExit::Returned(returned)) =
            execute_golem_with_options(&program, &options, VmExecutionLimits::default())
        else {
            panic!("zero maxHeartbeats must leave the same command unlimited");
        };
        assert_eq!(returned.value.unbox(), 7);
        drop(returned);
        reset_runtime_heartbeats();
    }

    #[test]
    fn checked_definition_ingress_executes_the_compilers_richer_closed_subset() {
        let seeded = seeded_engine();
        let engine = Engine::from_environment(seeded.environment().clone());
        let options = KVMap::new();
        assert_eq!(engine.logical_root(&options), seeded.logical_root(&options));
        let completed = engine
            .execute_definition(nested_let_definition(), &options, test_limits())
            .expect("a checked nested let reaches the reusable engine seam");
        let Outcome::Complete(completed) = completed else {
            panic!("the small checked definition must answer completely");
        };

        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["chosen"]))
        );
        assert_eq!(
            completed.result_logical_root,
            completed.engine.logical_root(&options)
        );
        let VmExit::Returned(returned) = completed.exit else {
            panic!("the checked nested let must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::Scalar);
        assert_eq!(returned.value.unbox(), 41);
    }

    #[test]
    fn checked_nat_dependencies_compile_from_the_published_environment_and_recover_after_refusal() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let answer = engine
            .execute_nat_definition(b"def answer := 41", &options, test_limits())
            .expect("the dependency is checked and published first");
        let Outcome::Complete(answer) = answer else {
            panic!("the small bounded run must answer completely");
        };

        let answer_name = Name::from_components(["answer"]);
        let copy_name = Name::from_components(["copy"]);
        let copy = definition("copy", Expr::const_(answer_name, Vec::new()));
        let before_refusal = answer.engine.logical_root(&options);
        let mut constrained = test_limits();
        constrained.ingress.fir.max_functions = 1;
        let error = answer
            .engine
            .execute_definition(copy.clone(), &options, constrained)
            .expect_err("the entry-only FIR bound cannot admit one dependency");
        assert_eq!(
            error,
            EngineExecutionError::Ingress(IngressError::ResourceLimit {
                resource: IngressResource::ProgramTables,
                limit: 0,
                observed: 1,
            })
        );
        assert_eq!(answer.engine.logical_root(&options), before_refusal);
        assert!(!answer.engine.environment().contains(&copy_name));

        let copied = answer
            .engine
            .execute_definition(copy, &options, test_limits())
            .expect("retrying with a sufficient bound compiles the checked dependency");
        let Outcome::Complete(copied) = copied else {
            panic!("the checked dependency run must answer completely");
        };
        let VmExit::Returned(returned) = &copied.exit else {
            panic!("the checked dependency must return normally");
        };
        assert_eq!(returned.value.unbox(), 41);

        let chained = copied
            .engine
            .execute_definition(
                definition("again", Expr::const_(copy_name, Vec::new())),
                &options,
                test_limits(),
            )
            .expect("transitive checked dependencies form a complete compiler catalog");
        let Outcome::Complete(chained) = chained else {
            panic!("the transitive dependency run must answer completely");
        };
        let VmExit::Returned(returned) = chained.exit else {
            panic!("the transitive checked dependency must return normally");
        };
        assert_eq!(returned.value.unbox(), 41);
        assert_eq!(chained.engine.environment().len(), 4);
    }

    #[test]
    fn checked_nat_functions_publish_execute_and_recover_after_a_bounded_refusal() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let identity = nat_identity_definition("identity");
        let identity_name = Name::from_components(["identity"]);
        let base_root = engine.logical_root(&options);

        let mut constrained = test_limits();
        constrained.ingress.max_context_depth = 0;
        let error = engine
            .execute_definition(identity.clone(), &options, constrained)
            .expect_err("the explicit zero-depth bound refuses one Nat parameter");
        assert_eq!(
            error,
            EngineExecutionError::Ingress(IngressError::ResourceLimit {
                resource: IngressResource::ContextDepth,
                limit: 0,
                observed: 1,
            })
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&identity_name));

        let published = engine
            .execute_definition(identity, &options, test_limits())
            .expect("the checked Nat function is compiled as a local closure");
        let Outcome::Complete(published) = published else {
            panic!("the small checked function must answer completely");
        };
        assert!(published.engine.environment().contains(&identity_name));

        let applied = published
            .engine
            .execute_definition(
                definition(
                    "answer",
                    Expr::app(
                        Expr::const_(identity_name, Vec::new()),
                        Expr::lit(Literal::Nat(NatLit::from_u64(42))),
                    ),
                ),
                &options,
                test_limits(),
            )
            .expect("the compiler derives the function ABI from the checked environment");
        let Outcome::Complete(applied) = applied else {
            panic!("the checked function application must answer completely");
        };
        let VmExit::Returned(returned) = applied.exit else {
            panic!("the checked function application must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::Scalar);
        assert_eq!(returned.value.unbox(), 42);
        assert_eq!(applied.engine.environment().len(), 3);
    }

    #[test]
    fn checked_string_functions_publish_execute_and_recover_after_a_bounded_refusal() {
        let engine = engine_with_string_type();
        let options = KVMap::new();
        let identity = string_identity_definition("stringIdentity");
        let identity_name = Name::from_components(["stringIdentity"]);
        let base_root = engine.logical_root(&options);

        let mut constrained = test_limits();
        constrained.ingress.max_context_depth = 0;
        let error = engine
            .execute_definition(identity.clone(), &options, constrained)
            .expect_err("the explicit zero-depth bound refuses one String parameter");
        assert_eq!(
            error,
            EngineExecutionError::Ingress(IngressError::ResourceLimit {
                resource: IngressResource::ContextDepth,
                limit: 0,
                observed: 1,
            })
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&identity_name));

        let published = engine
            .execute_definition(identity, &options, test_limits())
            .expect("the checked String function is compiled as a local closure");
        let Outcome::Complete(published) = published else {
            panic!("the small checked String function must answer completely");
        };
        assert!(published.engine.environment().contains(&identity_name));
        assert_eq!(closed_vm_value(&published.exit), Ok(None));

        let applied = published
            .engine
            .execute_definition(
                typed_definition(
                    "message",
                    string_type(),
                    Expr::app(
                        Expr::const_(identity_name, Vec::new()),
                        Expr::lit(Literal::Str("facade-catalog".to_owned())),
                    ),
                ),
                &options,
                test_limits(),
            )
            .expect("the compiler derives the owned String ABI from the checked environment");
        let Outcome::Complete(applied) = applied else {
            panic!("the checked String function application must answer completely");
        };
        assert_eq!(
            closed_vm_value(&applied.exit),
            Ok(Some(ClosedVmValue::String("facade-catalog".to_owned())))
        );
        let VmExit::Returned(returned) = applied.exit else {
            panic!("the checked String function application must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::String);
        let (size, _, _, bytes) = returned.value.string_view();
        assert!(size > 0);
        assert_eq!(bytes.get(size - 1), Some(&0));
        assert_eq!(
            std::str::from_utf8(&bytes[..size - 1]).expect("Marrow String output is UTF-8"),
            "facade-catalog"
        );
        assert_eq!(applied.engine.environment().len(), 4);

        let panicked = VmExit::Panicked {
            message: "expected example panic".to_owned(),
            usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
        };
        assert_eq!(
            closed_vm_value(&panicked),
            Err(ClosedVmValueError::NonReturningExit)
        );
    }

    #[test]
    fn checked_string_source_batch_reaches_the_existing_runtime_catalog() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        // The pin can auto-bind the annotation but a literal still requires
        // the global String declaration. Strict mode stops at the annotation.
        let source = b"def message : String := \"not seeded\"";
        let missing_type = nat_only
            .execute_source_definition(source, &options, test_limits())
            .expect_err("the Nat-only constructor must not silently invent String authority");
        assert_eq!(
            unknown_name_message(&missing_type).as_deref(),
            Some("Unknown constant `String`"),
            "{missing_type:?}"
        );
        let missing_annotation = nat_only
            .execute_source_definition(source, &strict_header_options(), test_limits())
            .expect_err("the strict header requires an existing type");
        assert_eq!(
            unknown_name_message(&missing_annotation).as_deref(),
            Some("Unknown identifier `String`"),
            "{missing_annotation:?}"
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let expected_constants: usize = fln_elab::seed::source_seed_declarations()
            .into_iter()
            .chain(
                fln_elab::seed::float_numeric_seed()
                    .expect("the numeric candidate inventory is valid")
                    .declarations,
            )
            .map(|declaration| match declaration {
                Declaration::Inductive(block) => {
                    block.types.len() + block.ctors.len() + block.recursors.len()
                }
                Declaration::Mutual(definitions) => definitions.len(),
                Declaration::Quotient(rows) => rows.len(),
                Declaration::Axiom(_)
                | Declaration::Defn(_)
                | Declaration::Thm(_)
                | Declaration::Opaque(_) => 1,
            })
            .sum();
        assert_eq!(engine.environment().len(), expected_constants);
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["Nat"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["String"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["Bool"]))
        );
        for name in [
            Name::from_components(["Bool", "false"]),
            Name::from_components(["Bool", "true"]),
            Name::from_components(["Bool", "rec"]),
        ] {
            assert!(engine.environment().contains(&name));
        }
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["Nat", "add"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["Nat", "sub"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["Nat", "mul"]))
        );
        for operation in [
            "div",
            "gcd",
            "land",
            "log2",
            "lor",
            "mod",
            "pow",
            "pred",
            "shiftLeft",
            "shiftRight",
            "xor",
        ] {
            assert!(
                engine
                    .environment()
                    .contains(&Name::from_components(["Nat", operation])),
                "source seed must contain Nat.{operation}"
            );
        }
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["String", "append"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["String", "length"]))
        );
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["String", "utf8ByteSize"]))
        );
        for operation in ["beq", "ble"] {
            assert!(
                engine
                    .environment()
                    .contains(&Name::from_components(["Nat", operation])),
                "source seed must contain Nat.{operation}"
            );
        }
        assert!(
            engine
                .environment()
                .contains(&Name::from_components(["String", "decEq"]))
        );

        let completed = engine
            .execute_source_definitions(
                &[
                    b"def copy (value : String) := value",
                    b"def message : String := copy \"source\\nconnected\"",
                ],
                &options,
                test_limits(),
            )
            .expect("the real source path reaches the checked String compiler catalog");
        let Outcome::Complete(completed) = completed else {
            panic!("the small String source batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 2);
        let VmExit::Returned(returned) = &completed.executions[1].exit else {
            panic!("the checked String source application must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::String);
        let (size, _, _, bytes) = returned.value.string_view();
        assert_eq!(bytes.get(size - 1), Some(&0));
        assert_eq!(
            std::str::from_utf8(&bytes[..size - 1]).expect("Marrow String output is UTF-8"),
            "source\nconnected"
        );
        assert_eq!(
            completed.engine.environment().len(),
            engine.environment().len() + 2
        );
    }

    #[test]
    fn terminal_source_evaluation_reuses_the_checked_definition_pipeline() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let completed = engine
            .execute_source_definitions(
                &[b"def first (x y : Nat) : Nat := x\n#eval let chosen : Nat := first 42 9; Nat.add chosen 0"],
                &options,
                test_limits(),
            )
            .expect("a terminal bounded evaluation reaches the native pipeline");
        let Outcome::Complete(completed) = completed else {
            panic!("evaluation batch was not complete"); // ubs:ignore — test-only diagnostic.
        };

        assert_eq!(completed.executions.len(), 2);
        assert_eq!(completed.source_evaluation_indices, vec![1]);
        let Declaration::Defn(evaluation) = &completed.executions[1].declaration else {
            panic!("evaluation was not a definition"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(evaluation.base.name, Name::num(Name::anonymous(), 1));
        assert_eq!(
            evaluation.all.as_slice(),
            std::slice::from_ref(&evaluation.base.name)
        );
        let VmExit::Returned(returned) = &completed.executions[1].exit else {
            panic!("evaluation did not return"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(returned.value.unbox(), 42);
    }

    #[test]
    fn interleaved_evaluations_are_ordered_and_later_failure_remains_atomic() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let refusal = engine
            .execute_source_definitions(
                &[b"#eval Nat.add 40 2\ndef answer := missing"],
                &options,
                test_limits(),
            )
            .expect_err("a later definition refusal exposes no partial evaluation batch");
        // The pin on this file: `2:14: error(lean.unknownIdentifier): Unknown identifier
        // `missing`` (v4.32.0, 2026-10-05), an elaboration error.
        assert!(
            matches!(
                &refusal,
                EngineExecutionError::BatchCommand {
                    index: 1,
                    error,
                    ..
                } if unknown_name_message(error).as_deref()
                    == Some("Unknown identifier `missing`")
            ),
            "{refusal:?}"
        );
        assert_eq!(engine.logical_root(&options), base_root);

        let recovered = engine
            .execute_source_definitions(
                &[b"#eval Nat.add 40 2\ndef answer := 7\n#eval Nat.add answer 1\ndef final := answer"],
                &options,
                test_limits(),
            )
            .expect("evaluations and definitions execute in one checked source order");
        let Outcome::Complete(recovered) = recovered else {
            panic!("interleaved recovery was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(recovered.executions.len(), 4);
        assert_eq!(recovered.source_evaluation_indices, vec![0, 2]);
        for pair in recovered.executions.windows(2) {
            assert_eq!(pair[0].result_logical_root, pair[1].base_logical_root);
        }
        let Declaration::Defn(first_evaluation) = &recovered.executions[0].declaration else {
            panic!("first evaluation was not a definition candidate"); // ubs:ignore — test-only diagnostic.
        };
        let Declaration::Defn(second_evaluation) = &recovered.executions[2].declaration else {
            panic!("second evaluation was not a definition candidate"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(first_evaluation.base.name, Name::num(Name::anonymous(), 0));
        assert_eq!(second_evaluation.base.name, Name::num(Name::anonymous(), 2));
        let VmExit::Returned(first_returned) = &recovered.executions[0].exit else {
            panic!("first recovered evaluation did not return"); // ubs:ignore — test-only diagnostic.
        };
        let VmExit::Returned(second_returned) = &recovered.executions[2].exit else {
            panic!("second recovered evaluation did not return"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(first_returned.value.unbox(), 42);
        assert_eq!(second_returned.value.unbox(), 8);
    }

    #[test]
    fn generated_evaluation_names_skip_existing_unspellable_constants() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let occupied = Name::num(Name::anonymous(), 0);
        let declaration = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: occupied.clone(),
                level_params: Vec::new(),
                type_: nat_type(),
            },
            value: Expr::lit(Literal::Nat(NatLit::from_u64(7))),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![occupied],
        });
        let Outcome::Complete(seed) = engine
            .execute_definition(declaration, &options, test_limits())
            .expect("the planted numeric-name definition is checked and executable")
        else {
            panic!("planted definition was not complete"); // ubs:ignore — test-only diagnostic.
        };

        let Outcome::Complete(completed) = seed
            .engine
            .execute_source_definitions(&[b"#eval Nat.add 40 2"], &options, test_limits())
            .expect("evaluation deterministically skips the occupied generated name")
        else {
            panic!("collision recovery was not complete"); // ubs:ignore — test-only diagnostic.
        };
        let Declaration::Defn(evaluation) = &completed.executions[0].declaration else {
            panic!("evaluation was not a definition"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(evaluation.base.name, Name::num(Name::anonymous(), 1));

        #[cfg(target_pointer_width = "64")]
        {
            let last = Name::num(Name::anonymous(), u64::MAX);
            let declaration = Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: last.clone(),
                    level_params: Vec::new(),
                    type_: nat_type(),
                },
                value: Expr::lit(Literal::Nat(NatLit::from_u64(9))),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![last],
            });
            let Outcome::Complete(last_seed) = seed
                .engine
                .execute_definition(declaration, &options, test_limits())
                .expect("the numeric name boundary is a checked environment row")
            else {
                panic!("numeric name boundary admission was not complete"); // ubs:ignore — test-only diagnostic.
            };
            assert!(matches!(
                fresh_generated_command_name(last_seed.engine.environment(), usize::MAX),
                Err(EngineExecutionError::UnexpectedPublication {
                    detail: "bounded source command could not derive a fresh generated name"
                })
            ));
        }
    }

    #[test]
    fn standalone_source_check_is_dual_checked_without_execution_or_publication() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);

        let Outcome::Complete(checked_type) = engine
            .check_source_command(b"#check Nat", &options, test_limits().admission())
            .expect("a bounded type query reaches both checker seats")
        else {
            panic!("the bounded type query was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(checked_type.environment_root, before);
        assert_eq!(
            checked_type.checker.ground,
            CheckerAdmissionGround::BodyCheckedAgainstDeclaredType
        );
        assert!(matches!(
            checked_type.checked_type.node(),
            ExprNode::Sort { level } if level.to_nat() == Some(1)
        ));
        let Declaration::Defn(candidate) = &checked_type.declaration else {
            panic!("the checked query candidate must be a definition"); // ubs:ignore — test-only diagnostic.
        };
        assert!(
            matches!(candidate.value.node(), ExprNode::Const { name, .. } if name == &Name::from_components(["Nat"]))
        );
        assert_eq!(engine.logical_root(&options), before);
        assert!(
            !engine
                .environment()
                .contains(&Name::num(Name::anonymous(), 0)),
            "the scratch generated declaration must not escape the query"
        );

        let Outcome::Complete(function) = engine
            .check_source_command(b"#check Nat.add", &options, test_limits().admission())
            .expect("the seeded Nat.add signature is queryable")
        else {
            panic!("the bounded function query was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert!(matches!(
            function.checked_type.node(),
            ExprNode::ForallE { .. }
        ));

        let unknown = engine
            .check_source_command(b"#check Missing", &options, test_limits().admission())
            .expect_err("an unknown check term has no guessed type");
        assert!(matches!(unknown, EngineExecutionError::Frontend(_)));
        // The pin: `error(lean.unknownIdentifier): Unknown identifier `Missing`` (v4.32.0).
        assert!(unknown.to_string().contains("Unknown identifier `Missing`"));
        assert_eq!(engine.logical_root(&options), before);

        let interleaved = engine
            .execute_source_definitions(
                &[b"def answer := 42\n#check answer"],
                &options,
                test_limits(),
            )
            .expect_err("checks cannot be smuggled into executable batches");
        assert!(matches!(
            interleaved,
            EngineExecutionError::BatchCommand {
                index: 1,
                error,
                ..
            } if matches!(*error, EngineExecutionError::StandaloneCheckRequired)
        ));
        assert_eq!(engine.logical_root(&options), before);

        let term = fln_checker::term::TermBudget::new(0, 0).with_max_arena_nodes(0);
        let whnf = fln_checker::whnf::WhnfBudget::new(0, 0, term);
        let inference = fln_checker::infer::InferenceBudget::new(0, 0, term, term).with_whnf(whnf);
        let mut constrained = test_limits().admission();
        constrained.checker.admission =
            CheckerAdmissionBudget::new(inference, whnf, inference.defeq);
        let stopped = engine
            .check_source_command(b"#check Nat", &options, constrained)
            .expect_err("an independent-checker non-answer vetoes a source check");
        assert!(matches!(
            stopped,
            EngineExecutionError::CouncilNoAnswer { ref summary }
                if summary.contains("fln-checker") && summary.contains("no answer")
        ));
        assert_eq!(engine.logical_root(&options), before);

        assert!(matches!(
            engine
                .check_source_command(b"#check 40 + 2", &options, test_limits().admission(),)
                .expect("the unchanged engine recovers after both refusals"),
            Outcome::Complete(_)
        ));
    }

    #[test]
    fn terminal_source_check_observes_only_a_completed_definition_prefix() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);

        let Outcome::Complete(terminal) = engine
            .check_terminal_source_command(
                b"def first (x : Nat) : Nat := x + 2\ndef answer : Nat := first 40\n#check answer",
                &options,
                test_limits(),
            )
            .expect("a terminal query observes its completed definition prefix")
        else {
            panic!("the terminal source check was not complete"); // ubs:ignore — test-only diagnostic.
        };
        let prefix = terminal
            .definition_prefix
            .as_ref()
            .expect("the completed definition prefix is retained");
        assert_eq!(prefix.executions.len(), 2);
        assert!(
            prefix
                .engine
                .environment()
                .contains(&Name::from_components(["first"]))
        );
        assert!(
            prefix
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
        assert_eq!(terminal.check.environment_root, prefix.result_logical_root);
        assert_eq!(terminal.check.checked_type, nat_type());
        let Declaration::Defn(query) = &terminal.check.declaration else {
            panic!("the terminal query candidate must be a definition"); // ubs:ignore — test-only diagnostic.
        };
        assert!(
            matches!(query.value.node(), ExprNode::Const { name, .. } if name == &Name::from_components(["answer"]))
        );
        assert!(
            !prefix.engine.environment().contains(&query.base.name),
            "the checked query row must not escape into the retained prefix successor"
        );
        assert_eq!(engine.logical_root(&options), before);

        let Outcome::Complete(function) = engine
            .check_terminal_source_command(
                b"def add (x : Nat) : Nat := x + 1\n#check add",
                &options,
                test_limits(),
            )
            .expect("a terminal query can inspect a checked source function")
        else {
            panic!("the terminal function check was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert!(matches!(
            function.check.checked_type.node(),
            ExprNode::ForallE { .. }
        ));

        let unknown = engine
            .check_terminal_source_command(
                b"def retained : Nat := 7\n#check Missing",
                &options,
                test_limits(),
            )
            .expect_err("a failed terminal query exposes no prefix successor");
        assert!(matches!(
            unknown,
            EngineExecutionError::BatchCommand {
                index: 1,
                error,
                ..
            } if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);

        assert!(matches!(
            engine
                .check_terminal_source_command(b"#eval 1\n#check Nat", &options, test_limits(),)
                .expect_err("evaluation output is not admitted before a terminal check"),
            EngineExecutionError::TerminalCheckDefinitionPrefix { index: 0 }
        ));
        assert!(matches!(
            engine
                .check_terminal_source_command(
                    b"#check Nat\ndef later : Nat := 1",
                    &options,
                    test_limits(),
                )
                .expect_err("a nonterminal query stays outside this bounded command shape"),
            EngineExecutionError::TerminalCheckRequired
        ));
        assert_eq!(engine.logical_root(&options), before);
    }

    #[test]
    fn mixed_source_commands_preserve_output_order_and_never_publish_check_rows() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);

        let Outcome::Complete(empty) = engine
            .execute_source_commands_with_checks(b"\n-- no commands\n", &options, test_limits())
            .expect("a parsed empty mixed stream is an identity transition")
        else {
            panic!("the empty mixed stream must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(empty.command_count, 0);
        assert!(empty.batch.executions.is_empty());
        assert!(empty.execution_command_indices.is_empty());
        assert!(empty.outputs.is_empty());
        assert!(empty.checks.is_empty());
        assert_eq!(empty.batch.base_logical_root, before);
        assert_eq!(empty.batch.result_logical_root, before);
        assert_eq!(
            empty.batch.engine.environment().len(),
            engine.environment().len()
        );

        let Outcome::Complete(completed) = engine
            .execute_source_commands_with_checks(
                b"#check Nat\n#eval 40 + 2\ndef answer : Nat := 42\n#check answer\n#eval answer + 1\n#check Nat.add",
                &options,
                test_limits(),
            )
            .expect("definitions, evaluations, and checks share one ordered source stream")
        else {
            panic!("the mixed source command stream must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(completed.command_count, 6);
        assert_eq!(completed.execution_command_indices, [1, 2, 4]);
        assert_eq!(completed.batch.executions.len(), 3);
        assert_eq!(completed.batch.source_evaluation_indices, [0, 2]);
        assert_eq!(completed.outputs.len(), 5);
        assert_eq!(completed.checks.len(), 3);
        assert_eq!(completed.batch.base_logical_root, before);
        assert_eq!(
            completed.batch.result_logical_root,
            completed.batch.executions[2].result_logical_root
        );
        assert!(
            completed
                .batch
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
        assert_eq!(
            closed_vm_value(&completed.batch.executions[0].exit),
            Ok(Some(ClosedVmValue::Scalar(42)))
        );
        assert_eq!(
            closed_vm_value(&completed.batch.executions[2].exit),
            Ok(Some(ClosedVmValue::Scalar(43)))
        );

        let expected_commands = [0, 1, 3, 4, 5];
        for (output, expected) in completed.outputs.iter().zip(expected_commands) {
            let actual = match output {
                SourceCommandOutput::Evaluation { command_index, .. }
                | SourceCommandOutput::Check { command_index, .. }
                | SourceCommandOutput::Example { command_index, .. } => *command_index,
            };
            assert_eq!(actual, expected);
        }
        let SourceCommandOutput::Check {
            check_index: first_check_index,
            ..
        } = &completed.outputs[0]
        else {
            panic!("command zero must retain its checked query"); // ubs:ignore — test-only diagnostic.
        };
        let first_check = &completed.checks[*first_check_index];
        assert_eq!(first_check.environment_root, before);
        let SourceCommandOutput::Check {
            check_index: answer_check_index,
            ..
        } = &completed.outputs[2]
        else {
            panic!("command three must retain its checked query"); // ubs:ignore — test-only diagnostic.
        };
        let answer_check = &completed.checks[*answer_check_index];
        assert_eq!(
            answer_check.environment_root,
            completed.batch.executions[1].result_logical_root
        );
        for output in &completed.outputs {
            let SourceCommandOutput::Check { check_index, .. } = output else {
                continue;
            };
            let check = &completed.checks[*check_index];
            let Declaration::Defn(query) = &check.declaration else {
                panic!("every source check candidate must be a definition"); // ubs:ignore — test-only diagnostic.
            };
            assert!(
                !completed
                    .batch
                    .engine
                    .environment()
                    .contains(&query.base.name),
                "scratch query rows must not escape into the final engine"
            );
        }
        assert_eq!(engine.logical_root(&options), before);

        let future = engine
            .execute_source_commands_with_checks(
                b"#check later\ndef later : Nat := 1",
                &options,
                test_limits(),
            )
            .expect_err("a query cannot observe a definition from a later command");
        assert!(matches!(
            future,
            EngineExecutionError::BatchCommand {
                index: 0,
                error,
                ..
            } if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);

        let failed = engine
            .execute_source_commands_with_checks(
                b"#check Nat\n#eval 42\ndef retained : Nat := 7\n#check Missing",
                &options,
                test_limits(),
            )
            .expect_err("a late failed check exposes neither earlier output nor a successor");
        assert!(matches!(
            failed,
            EngineExecutionError::BatchCommand {
                index: 3,
                error,
                ..
            } if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["retained"]))
        );

        assert!(matches!(
            engine
                .execute_source_commands_with_checks(
                    b"#check Nat\ndef recovered : Nat := 9\n#eval recovered",
                    &options,
                    test_limits(),
                )
                .expect("the unchanged engine recovers after the late query refusal"),
            Outcome::Complete(_)
        ));
    }

    #[test]
    fn terminal_source_check_observes_a_closed_definition_only_import_graph() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let base = Name::from_components(["Base"]);
        let middle = Name::from_components(["Middle"]);
        let main = Name::from_components(["Main"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Middle\n#check middle",
            },
            SourceModuleInput {
                name: &base,
                source: b"def base : Nat := 40",
            },
            SourceModuleInput {
                name: &middle,
                source: b"import Base\ndef middle : Nat := base + 2",
            },
        ];

        let Outcome::Complete(checked) = engine
            .check_terminal_source_modules(&modules, &main, &options, test_limits())
            .expect("a terminal query observes its transitive checked import closure")
        else {
            panic!("the imported terminal source check was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(
            checked.source_module_order,
            [base.clone(), middle, main.clone()]
        );
        let prefix = checked
            .definition_prefix
            .as_ref()
            .expect("the dependency definitions are retained as the query prefix");
        assert_eq!(prefix.executions.len(), 2);
        assert_eq!(checked.check.environment_root, prefix.result_logical_root);
        assert_eq!(checked.check.checked_type, nat_type());
        assert!(
            prefix
                .engine
                .environment()
                .contains(&Name::from_components(["base"]))
        );
        assert!(
            prefix
                .engine
                .environment()
                .contains(&Name::from_components(["middle"]))
        );
        let Declaration::Defn(query) = &checked.check.declaration else {
            panic!("the imported query candidate must be a definition"); // ubs:ignore — test-only diagnostic.
        };
        assert!(
            !prefix.engine.environment().contains(&query.base.name),
            "the imported query row must remain in its discarded successor"
        );
        assert_eq!(engine.logical_root(&options), before);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["base"]))
        );

        let empty = Name::from_components(["Empty"]);
        let empty_graph = [
            SourceModuleInput {
                name: &empty,
                source: b"",
            },
            SourceModuleInput {
                name: &main,
                source: b"import Empty\n#check Nat",
            },
        ];
        let Outcome::Complete(empty_check) = engine
            .check_terminal_source_modules(&empty_graph, &main, &options, test_limits())
            .expect("an import graph with no definitions can still query the checked seed")
        else {
            panic!("the definition-free imported query was not complete"); // ubs:ignore — test-only diagnostic.
        };
        assert!(empty_check.definition_prefix.is_none());
        assert_eq!(
            empty_check.source_module_order,
            [empty.clone(), main.clone()]
        );
        assert_eq!(empty_check.check.environment_root, before);

        let evaluation_dependency = [
            SourceModuleInput {
                name: &base,
                source: b"#eval 1",
            },
            SourceModuleInput {
                name: &main,
                source: b"import Base\n#check Nat",
            },
        ];
        assert!(matches!(
            engine
                .check_terminal_source_modules(
                    &evaluation_dependency,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("an imported query cannot execute dependency evaluations"),
            EngineExecutionError::TerminalCheckModuleDefinitionPrefix {
                module,
                index: 0,
            } if module == base
        ));

        let unknown_modules = [
            SourceModuleInput {
                name: &base,
                source: b"def base : Nat := 40",
            },
            SourceModuleInput {
                name: &main,
                source: b"import Base\n#check Missing",
            },
        ];
        assert!(matches!(
            engine
                .check_terminal_source_modules(
                    &unknown_modules,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("a refused query exposes no completed dependency engine"),
            EngineExecutionError::BatchCommand { index: 1, error, .. }
                if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);

        let term = fln_checker::term::TermBudget::new(0, 0).with_max_arena_nodes(0);
        let whnf = fln_checker::whnf::WhnfBudget::new(0, 0, term);
        let inference = fln_checker::infer::InferenceBudget::new(0, 0, term, term).with_whnf(whnf);
        let mut constrained = test_limits();
        constrained.checker.admission =
            CheckerAdmissionBudget::new(inference, whnf, inference.defeq);
        assert!(matches!(
            engine
                .check_terminal_source_modules(&empty_graph, &main, &options, constrained)
                .expect_err("an independent-checker non-answer vetoes an imported query"),
            EngineExecutionError::BatchCommand { index: 0, error, .. }
                if matches!(*error, EngineExecutionError::CouncilNoAnswer { .. })
        ));
        assert_eq!(engine.logical_root(&options), before);
        assert!(matches!(
            engine
                .check_terminal_source_modules(&empty_graph, &main, &options, test_limits())
                .expect("the unchanged engine recovers after imported-query refusals"),
            Outcome::Complete(_)
        ));
    }

    #[test]
    fn mixed_entry_commands_observe_silent_dependency_evaluations() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let base = Name::from_components(["Base"]);
        let middle = Name::from_components(["Middle"]);
        let main = Name::from_components(["Main"]);
        let provider = Name::from_components(["A"]);
        let consumer = Name::from_components(["B"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Middle\n#check middle\n#eval middle\ndef answer : Nat := middle + 1\n#check answer\n#eval answer",
            },
            SourceModuleInput {
                name: &base,
                source: b"#eval 99\ndef base : Nat := 40",
            },
            SourceModuleInput {
                name: &middle,
                source: b"import Base\ndef middle : Nat := base + 2",
            },
        ];

        let Outcome::Complete(completed) = engine
            .execute_source_modules_with_entry_checks(&modules, &main, &options, test_limits())
            .expect("the mixed entry observes its deterministic dependency environment")
        else {
            panic!("the mixed imported source stream must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(
            completed.source_module_order,
            [base.clone(), middle, main.clone()]
        );
        let dependency_prefix = completed
            .dependency_prefix
            .as_ref()
            .expect("the imported commands execute before the entry");
        assert_eq!(completed.dependency_command_count, 3);
        assert_eq!(completed.dependency_execution_command_indices, [0, 1, 2]);
        assert_eq!(dependency_prefix.executions.len(), 3);
        assert_eq!(dependency_prefix.source_evaluation_indices, [0]);
        assert_eq!(
            closed_vm_value(&dependency_prefix.executions[0].exit),
            Ok(Some(ClosedVmValue::Scalar(99)))
        );
        assert_eq!(completed.entry.command_count, 5);
        assert_eq!(completed.entry.execution_command_indices, [1, 2, 4]);
        assert_eq!(completed.entry.batch.source_evaluation_indices, [0, 2]);
        assert_eq!(completed.entry.outputs.len(), 4);
        assert_eq!(completed.entry.checks.len(), 2);
        assert_eq!(
            completed.entry.batch.base_logical_root,
            dependency_prefix.result_logical_root
        );
        assert_eq!(
            closed_vm_value(&completed.entry.batch.executions[0].exit),
            Ok(Some(ClosedVmValue::Scalar(42)))
        );
        assert_eq!(
            closed_vm_value(&completed.entry.batch.executions[2].exit),
            Ok(Some(ClosedVmValue::Scalar(43)))
        );
        assert_eq!(
            completed.entry.checks[0].environment_root,
            dependency_prefix.result_logical_root
        );
        assert_eq!(
            completed.entry.checks[1].environment_root,
            completed.entry.batch.executions[1].result_logical_root
        );
        assert_eq!(
            completed.entry.batch.engine.environment().len(),
            dependency_prefix.engine.environment().len() + completed.entry.batch.executions.len(),
            "scratch checks cannot add rows to the retained entry successor"
        );
        for check in &completed.entry.checks {
            let Declaration::Defn(_) = &check.declaration else {
                panic!("each imported-entry query candidate must be a definition"); // ubs:ignore — test-only diagnostic.
            };
        }
        assert_eq!(engine.logical_root(&options), before);

        let future_modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Base\n#check later\ndef later : Nat := base",
            },
            SourceModuleInput {
                name: &base,
                source: b"def base : Nat := 40",
            },
        ];
        assert!(matches!(
            engine
                .execute_source_modules_with_entry_checks(
                    &future_modules,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("an entry check cannot observe a later entry definition"),
            EngineExecutionError::BatchCommand {
                index: 0,
                error,
                ..
            } if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);

        let leaking_evaluation = [
            SourceModuleInput {
                name: &main,
                source: b"import A\nimport B\n#check visible",
            },
            SourceModuleInput {
                name: &provider,
                source: b"def leaked : Nat := 40",
            },
            SourceModuleInput {
                name: &consumer,
                source: b"#eval leaked\ndef visible : Nat := 42",
            },
        ];
        assert!(matches!(
            engine
                .execute_source_modules_with_entry_checks(
                    &leaking_evaluation,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("a dependency evaluation cannot borrow an unimported sibling"),
            EngineExecutionError::SourceModuleVisibility {
                ref module,
                ref referenced,
                ref owner,
                ..
            } if module == &consumer
                && referenced == &Name::from_components(["leaked"])
                && owner == &provider
        ));
        assert_eq!(engine.logical_root(&options), before);

        let checked_dependency = [
            SourceModuleInput {
                name: &main,
                source: b"import Base\n#check base",
            },
            SourceModuleInput {
                name: &base,
                source: b"#check Nat\ndef base : Nat := 40",
            },
        ];
        let Outcome::Complete(checked_dependency) = engine
            .execute_source_modules_with_entry_checks(
                &checked_dependency,
                &main,
                &options,
                test_limits(),
            )
            .expect("the imported scratch check uses the module visibility path")
        else {
            panic!("the imported scratch check must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        let checked_prefix = checked_dependency
            .dependency_prefix
            .as_ref()
            .expect("the definition after the dependency check is published");
        assert_eq!(checked_dependency.dependency_command_count, 2);
        assert_eq!(checked_dependency.dependency_execution_command_indices, [1]);
        assert_eq!(checked_prefix.executions.len(), 1);
        assert_eq!(
            checked_prefix.engine.environment().len(),
            engine.environment().len() + 1,
            "the imported scratch check cannot add a retained environment row"
        );
        assert_eq!(checked_dependency.entry.checks.len(), 1);
        assert_eq!(
            checked_dependency.entry.checks[0].environment_root,
            checked_prefix.result_logical_root
        );
        assert_eq!(engine.logical_root(&options), before);

        let future_dependency = [
            SourceModuleInput {
                name: &main,
                source: b"import Base\n#check later",
            },
            SourceModuleInput {
                name: &base,
                source: b"#check later\ndef later : Nat := 40",
            },
        ];
        assert!(matches!(
            engine
                .execute_source_modules_with_entry_checks(
                    &future_dependency,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("a dependency check cannot observe its later definition"),
            EngineExecutionError::BatchCommand { index: 0, error, .. }
                if matches!(*error, EngineExecutionError::Frontend(_))
        ));
        assert_eq!(engine.logical_root(&options), before);

        let leaking_check = [
            SourceModuleInput {
                name: &main,
                source: b"import A\nimport B\n#check leaked",
            },
            SourceModuleInput {
                name: &provider,
                source: b"def leaked : Nat := 40",
            },
            SourceModuleInput {
                name: &consumer,
                source: b"#check leaked\ndef visible : Nat := 42",
            },
        ];
        assert!(matches!(
            engine
                .execute_source_modules_with_entry_checks(
                    &leaking_check,
                    &main,
                    &options,
                    test_limits(),
                )
                .expect_err("a dependency check cannot borrow an unimported sibling"),
            EngineExecutionError::SourceModuleVisibility {
                ref module,
                ref referenced,
                ref owner,
                ..
            } if module == &consumer
                && referenced == &Name::from_components(["leaked"])
                && owner == &provider
        ));
        assert_eq!(engine.logical_root(&options), before);
    }

    #[test]
    fn mixed_source_modules_allow_a_silent_import_only_entry() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let base = Name::from_components(["Base"]);
        let main = Name::from_components(["Main"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Base\n",
            },
            SourceModuleInput {
                name: &base,
                source: b"#check Nat\n#eval 7\ndef imported : Nat := 7",
            },
        ];

        let Outcome::Complete(completed) = engine
            .execute_source_modules_with_entry_checks(&modules, &main, &options, test_limits())
            .expect("an import-only entry completes after its checked dependency closure")
        else {
            panic!("the import-only entry must answer completely"); // ubs:ignore — test-only diagnostic.
        };
        assert_eq!(completed.source_module_order, [base, main]);
        assert_eq!(completed.dependency_command_count, 3);
        assert_eq!(completed.dependency_execution_command_indices, [1, 2]);
        let prefix = completed
            .dependency_prefix
            .as_ref()
            .expect("the dependency executes without becoming entry output");
        assert_eq!(prefix.executions.len(), 2);
        assert_eq!(prefix.source_evaluation_indices, [0]);
        assert_eq!(completed.entry.command_count, 0);
        assert!(completed.entry.batch.executions.is_empty());
        assert!(completed.entry.execution_command_indices.is_empty());
        assert!(completed.entry.outputs.is_empty());
        assert!(completed.entry.checks.is_empty());
        assert_eq!(
            completed.entry.batch.base_logical_root,
            prefix.result_logical_root
        );
        assert_eq!(
            completed.entry.batch.result_logical_root,
            prefix.result_logical_root
        );
        assert_eq!(
            completed.entry.batch.engine.environment().len(),
            prefix.engine.environment().len()
        );
        assert_eq!(engine.logical_root(&options), before);
    }

    #[test]
    fn nat_add_logical_model_passes_both_checkers_for_symbolic_equations() {
        let limits = EngineAdmissionLimits::new(test_budget());
        let engine = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let options = KVMap::new();
        let before = engine.logical_root(&options);
        let n = Expr::bvar(0).unwrap();
        let literal = |value| Expr::lit(Literal::Nat(NatLit::from_u64(value)));
        let add = |left, right| {
            Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["Nat", "add"]), vec![]),
                    left,
                ),
                right,
            )
        };
        let proof = |label, left, right: Expr| {
            let equality = [nat_type(), left, right.clone()].into_iter().fold(
                Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]),
                Expr::app,
            );
            let reflexivity = [nat_type(), right].into_iter().fold(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
                Expr::app,
            );
            theorem(
                label,
                Expr::forall_e(
                    Name::from_components(["n"]),
                    nat_type(),
                    equality,
                    BinderInfo::Default,
                ),
                Expr::lam(
                    Name::from_components(["n"]),
                    nat_type(),
                    reflexivity,
                    BinderInfo::Default,
                ),
            )
        };
        // These proofs bypass elaboration entirely. The logical model must
        // reach K1 and the independent checker, not just a unifier shortcut.
        for (label, left, right) in [
            ("zeroRight", add(n.clone(), literal(0)), n.clone()),
            (
                "nestedOffsets",
                add(add(n.clone(), literal(2)), literal(3)),
                add(n.clone(), literal(5)),
            ),
            (
                "successorOffset",
                add(n.clone(), literal(1)),
                Expr::app(
                    Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
                    n.clone(),
                ),
            ),
        ] {
            engine
                .admit_declaration(proof(label, left, right), &options, limits)
                .unwrap_or_else(|error| panic!("{label}: {error:?}"))
                .into_complete()
                .expect("both checkers certify symbolic Nat.add computation");
        }
        engine
            .admit_declaration(
                proof("wrongOffset", add(n.clone(), literal(1)), n),
                &options,
                limits,
            )
            .expect_err("unequal symbolic offsets must remain rejected");
        assert_eq!(engine.logical_root(&options), before);
        assert!(matches!(
            engine
                .environment()
                .find(&Name::from_components(["Nat", "add"])),
            Some(ConstantInfo::Defn(_))
        ));
        assert_eq!(
            fln_elab::reducibility::table(engine.environment())
                .unwrap()
                .status(&Name::from_components(["Nat", "add"])),
            fln_elab::reducibility::Reducibility::InstanceReducible,
        );
    }

    #[test]
    fn checked_nat_add_source_reaches_the_existing_intrinsic_runtime() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        let base_root = nat_only.logical_root(&options);
        let missing = nat_only
            .execute_source_definition(b"def answer := Nat.add 40 2", &options, test_limits())
            .expect_err("the Nat-only seed must not invent the Nat.add constant");
        // An elaboration error, as at the pin: a `prelude` file declaring only `Nat` gets
        // `error(lean.unknownIdentifier): Unknown constant `Nat.add`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `Nat.add`"),
            "{missing:?}"
        );
        assert_eq!(nat_only.logical_root(&options), base_root);
        assert!(
            !nat_only
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(b"def answer := Nat.add 40 2", &options, test_limits())
            .expect("the checked Nat.add source reaches the compiler intrinsic catalog");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked Nat.add source must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::Scalar(42)))
        );

        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed FLBC artifact decodes canonically");
        let nat_add_row = fln_vm::extern_table_generated::EXTERN_ROWS
            .iter()
            .find(|row| row.name == "Nat.add")
            .expect("the generated pin census contains Nat.add")
            .id;
        assert!(executable.functions().iter().any(|function| {
            function.code.iter().any(|instruction| {
                matches!(
                    instruction,
                    Instruction::Intrinsic { row, .. } if row == nat_add_row
                )
            })
        }));
    }

    #[test]
    fn ordinary_infix_source_reaches_checked_flbc_and_golem_with_pin_grouping() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        let base_root = nat_only.logical_root(&options);
        let missing = nat_only
            .execute_source_definition(b"def answer := 40 + 2", &options, test_limits())
            .expect_err("notation must not invent Nat.add authority");
        // An elaboration error. The pin's `prelude` analog (only `Nat` declared) stops one step
        // earlier, at `Unknown constant `OfNat``, because its numerals elaborate through
        // `OfNat`; this seed's numerals are native, so the first missing constant is `Nat.add`.
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `Nat.add`"),
            "{missing:?}"
        );
        assert_eq!(nat_only.logical_root(&options), base_root);
        let equality = b"def equal : Bool := 40 == 42";
        let missing_equality = nat_only
            .execute_source_definition(equality, &options, test_limits())
            .expect_err("notation must not invent Nat.beq authority");
        // The Nat-only seed knows the token but lacks the operation. With
        // auto-binding off the absent annotation is the first missing name.
        assert_eq!(
            unknown_name_message(&missing_equality).as_deref(),
            Some("Unknown constant `Nat.beq`"),
            "{missing_equality:?}"
        );
        let missing_annotation = nat_only
            .execute_source_definition(equality, &strict_header_options(), test_limits())
            .expect_err("strict annotations must not invent Bool authority");
        assert_eq!(
            unknown_name_message(&missing_annotation).as_deref(),
            Some("Unknown identifier `Bool`"),
            "{missing_annotation:?}"
        );
        assert_eq!(nat_only.logical_root(&options), base_root);

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def precedence := 2 + 3 * 4",
                    b"def subtraction := 20 - 3 - 2",
                    b"def exponent := 2 ^ 3 ^ 2",
                    b"def grouped := (2 + 3) * 4",
                    b"def bits := 12 &&& 10 ||| 1",
                    b"def text := \"franken\" ++ \"lean\"",
                    b"def natEqual := 40 + 2 == 42",
                    b"def natUnequal := 40 + 1 == 42",
                    b"def stringEqual := text == \"frankenlean\"",
                    b"def stringUnequal := text == \"franken_lean\"",
                ],
                &options,
                test_limits(),
            )
            .expect("ordinary bounded infix source reaches checked execution");
        let Outcome::Complete(completed) = completed else {
            panic!("bounded infix execution must answer completely");
        };
        let expected = [
            ClosedVmValue::Scalar(14),
            ClosedVmValue::Scalar(15),
            ClosedVmValue::Scalar(512),
            ClosedVmValue::Scalar(20),
            ClosedVmValue::Scalar(9),
            ClosedVmValue::String("frankenlean".to_owned()),
            ClosedVmValue::Scalar(1),
            ClosedVmValue::Scalar(0),
            ClosedVmValue::Scalar(1),
            ClosedVmValue::Scalar(0),
        ];
        assert_eq!(completed.executions.len(), expected.len());
        for (execution, expected) in completed.executions.iter().zip(expected) {
            assert_eq!(closed_vm_value(&execution.exit), Ok(Some(expected)));
            assert!(!execution.flbc_artifact.is_empty());
            fln_comp::flbc::decode_canonical(&execution.flbc_artifact, CodecLimits::default())
                .expect("every exact executed infix artifact decodes canonically");
        }
    }

    #[test]
    fn checked_nat_mul_and_sub_source_reaches_golem() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def product := Nat.mul 9 5",
                    b"def answer := Nat.sub product 3",
                ],
                &options,
                test_limits(),
            )
            .expect("checked Nat.mul and Nat.sub reach Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked Nat arithmetic must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::Scalar(42)))
        );

        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[1].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed FLBC artifact decodes canonically");
        for expected in ["Nat.mul", "Nat.sub"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the arithmetic row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_bounded_nat_rows_reach_golem_with_reference_zero_semantics() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        let base_root = nat_only.logical_root(&options);
        let missing = nat_only
            .execute_source_definition(b"def answer := Nat.pred 9", &options, test_limits())
            .expect_err("the Nat type alone must not invent Nat.pred authority");
        // As at the pin: a `prelude` file declaring only `Nat` gets
        // `Unknown constant `Nat.pred`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `Nat.pred`"),
            "{missing:?}"
        );
        assert_eq!(nat_only.logical_root(&options), base_root);
        assert!(
            !nat_only
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(
                b"def answer := Nat.add (Nat.pred 9) (Nat.add (Nat.div 20 6) (Nat.add (Nat.mod 20 6) (Nat.add (Nat.gcd 48 18) (Nat.add (Nat.land 12 10) (Nat.add (Nat.lor 12 10) (Nat.xor 12 10))))))",
                &options,
                test_limits(),
            )
            .expect("checked bounded Nat rows reach Golem through nested applications");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked bounded Nat definition must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::Scalar(47)))
        );

        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed bounded Nat artifact decodes canonically");
        for expected in [
            "Nat.pred", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor",
        ] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the bounded Nat row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }

        for (source, expected) in [
            (b"def divZero := Nat.div 5 0".as_slice(), 0),
            (b"def modZero := Nat.mod 5 0".as_slice(), 5),
            (b"def gcdZero := Nat.gcd 0 5".as_slice(), 5),
        ] {
            let completed = engine
                .execute_source_definition(source, &options, test_limits())
                .expect("the checked zero case reaches Golem");
            let Outcome::Complete(completed) = completed else {
                panic!("the checked zero case must answer completely");
            };
            assert_eq!(
                closed_vm_value(&completed.exit),
                Ok(Some(ClosedVmValue::Scalar(expected)))
            );
        }
    }

    #[test]
    fn checked_nat_power_log_and_shift_rows_reach_golem() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        let base_root = nat_only.logical_root(&options);
        let missing = nat_only
            .execute_source_definition(b"def answer := Nat.log2 8", &options, test_limits())
            .expect_err("the Nat type alone must not invent Nat.log2 authority");
        // As at the pin: a `prelude` file declaring only `Nat` gets
        // `Unknown constant `Nat.log2`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `Nat.log2`"),
            "{missing:?}"
        );
        assert_eq!(nat_only.logical_root(&options), base_root);
        assert!(
            !nat_only
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(
                b"def answer := Nat.add (Nat.pow 3 4) (Nat.add (Nat.log2 8) (Nat.add (Nat.shiftLeft 7 3) (Nat.shiftRight 56 3)))",
                &options,
                test_limits(),
            )
            .expect("checked Nat power, log, and shift rows reach Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked Nat power/log/shift definition must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::Scalar(147)))
        );

        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed Nat power/log/shift artifact decodes canonically");
        for expected in ["Nat.pow", "Nat.log2", "Nat.shiftLeft", "Nat.shiftRight"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the Nat power/log/shift row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_nat_mpz_results_cross_source_dependencies_and_stay_resource_typed() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the source seed answers completely");

        let mut limited = test_limits();
        limited.vm.max_nat_magnitude_bytes = 8;
        let stopped = engine
            .execute_source_definition(b"def tooWide := 18446744073709551616", &options, limited)
            .expect("the checked source reaches Golem before its magnitude stop");
        assert_eq!(stopped.authority(), Authority::NonAuthoritative);
        assert!(matches!(
            stopped,
            Outcome::Inconclusive(ref inconclusive)
                if matches!(
                    inconclusive.cause,
                    InconclusiveCause::ResourceExhausted { ref usage }
                        if usage.allowed == 8
                            && usage.observed == 16
                            && usage.reason == ResourceReason::Memory { limit_bytes: 8 }
                )
        ));
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["tooWide"]))
        );

        let completed = engine
            .execute_source_definitions(
                &[
                    b"def huge := 1208925819614629174706176",
                    b"def answer := Nat.add huge 194",
                ],
                &options,
                test_limits(),
            )
            .expect("a checked mpz Nat crosses the dependent source call");
        let Outcome::Complete(completed) = completed else {
            panic!("the arbitrary-precision Nat source batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 2);
        assert_eq!(
            closed_vm_value(&completed.executions[0].exit),
            Ok(Some(ClosedVmValue::NonnegativeMpz(
                "1208925819614629174706176".to_owned()
            )))
        );
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::NonnegativeMpz(
                "1208925819614629174706370".to_owned()
            )))
        );

        let literal_executable = fln_comp::flbc::decode_canonical(
            &completed.executions[0].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the direct arbitrary-precision Nat literal artifact decodes canonically");
        assert!(literal_executable.functions().iter().any(|function| {
            function.code.iter().any(|instruction| {
                matches!(
                    instruction,
                    Instruction::NatBig { limbs_le, .. } if limbs_le == &[0, 65_536]
                )
            })
        }));

        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[1].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the dependent mpz artifact decodes canonically");
        assert!(executable.functions().iter().any(|function| {
            function.result_ownership == CallableResultOwnership::OwnedOrScalar
                && function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row, .. } if row == "extern:Nat.add")
                })
        }));
    }

    #[test]
    fn parenthesized_nested_application_reaches_checked_golem_intrinsics() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(
                b"def answer := Nat.sub (Nat.mul 9 5) 3",
                &options,
                test_limits(),
            )
            .expect("a parenthesized nested application reaches the checked source path");
        let Outcome::Complete(completed) = completed else {
            panic!("the nested arithmetic definition must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::Scalar(42)))
        );

        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed nested-application artifact decodes canonically");
        for expected in ["Nat.mul", "Nat.sub"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the nested arithmetic row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_string_append_source_reaches_golem() {
        let options = KVMap::new();
        let string_only = engine_with_string_type();
        let base_root = string_only.logical_root(&options);
        let missing = string_only
            .execute_source_definition(
                b"def message := String.append \"not-\" \"seeded\"",
                &options,
                test_limits(),
            )
            .expect_err("the String-only engine must not invent String.append authority");
        // As at the pin: a `prelude` file declaring `Nat` and `String` gets
        // `Unknown constant `String.append`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `String.append`"),
            "{missing:?}"
        );
        assert_eq!(string_only.logical_root(&options), base_root);
        assert!(
            !string_only
                .environment()
                .contains(&Name::from_components(["message"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(
                b"def message := String.append \"source-\" \"golem\"",
                &options,
                test_limits(),
            )
            .expect("checked String.append reaches Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked String.append must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::String("source-golem".to_owned())))
        );
        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed FLBC artifact decodes canonically");
        let append_row = fln_vm::extern_table_generated::EXTERN_ROWS
            .iter()
            .find(|row| row.name == "String.append")
            .expect("the generated pin census contains String.append")
            .id;
        assert!(executable.functions().iter().any(|function| {
            function.code.iter().any(|instruction| {
                matches!(instruction, Instruction::Intrinsic { row, .. } if row == append_row)
            })
        }));
    }

    #[test]
    fn source_execution_transfers_last_uses_and_preserves_shared_values() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let before = engine.logical_root(&options);
        for (source, expected, shared) in [
            (
                "def unique := let saved := String.append \"a\" \"b\"; String.append saved \"c\"",
                "abc",
                false,
            ),
            (
                "def shared := let saved := String.append \"a\" \"b\"; let longer := String.append saved \"c\"; String.append saved longer",
                "ababc",
                true,
            ),
        ] {
            let completed = engine
                .execute_source_definition(source.as_bytes(), &options, test_limits())
                .expect("consuming calls preserve source-local ownership")
                .into_complete()
                .expect("bounded source execution completes");
            let expected = Some(ClosedVmValue::String(expected.to_owned()));
            assert_eq!(closed_vm_value(&completed.exit), Ok(expected.clone()));
            let executable =
                fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                    .expect("the executed artifact independently validates");
            assert!(
                executable.functions().iter().any(|function| {
                    function
                        .code
                        .iter()
                        .any(|instruction| matches!(instruction, Instruction::Move { .. }))
                }),
                "a source local's final consuming use must transfer its existing reference"
            );
            if shared {
                assert!(
                    executable.functions().iter().any(|function| {
                        function
                            .code
                            .iter()
                            .any(|instruction| matches!(instruction, Instruction::Copy { .. }))
                    }),
                    "a live source alias must retain its own reference"
                );
            }
            let replay = execute_flbc_artifact(
                &completed.flbc_artifact,
                &options,
                FlbcExecutionLimits::default(),
            )
            .expect("the ownership-bearing artifact replays")
            .into_complete()
            .expect("bounded replay completes");
            assert_eq!(closed_vm_value(&replay), Ok(expected));
        }
        assert_eq!(engine.logical_root(&options), before);
    }

    #[test]
    fn source_ownership_limits_refuse_before_execution_and_preserve_the_engine() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let before = engine.logical_root(&options);
        let mut limits = test_limits();
        limits.ownership.max_source_instructions = 0;
        let source = b"def withheld := String.append \"a\" \"b\"";
        let error = engine
            .execute_source_definition(source, &options, limits)
            .expect_err("ownership work cannot escape its caller's allowance");
        assert!(matches!(
            &error,
            EngineExecutionError::Lowering(
                fln_comp::fir::LoweringError::OwnershipInsertion(
                    fln_comp::flbc::OwnershipError::ResourceLimit {
                        resource: fln_comp::flbc::OwnershipResource::SourceInstructions,
                        limit: 0,
                        observed,
                    }
                )
            ) if *observed > 0
        ));
        assert_eq!(
            super::source_check::classify(&error),
            ("resource", false, 3)
        );
        assert_eq!(engine.logical_root(&options), before);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["withheld"]))
        );
        let recovered = engine
            .execute_source_definition(source, &options, test_limits())
            .expect("the unchanged source succeeds with an adequate allowance")
            .into_complete()
            .expect("bounded recovery completes");
        assert_eq!(
            closed_vm_value(&recovered.exit),
            Ok(Some(ClosedVmValue::String("ab".to_owned())))
        );
        assert_eq!(engine.logical_root(&options), before);
    }

    #[test]
    fn checked_string_length_source_distinguishes_scalars_from_utf8_bytes() {
        let options = KVMap::new();
        let string_only = engine_with_string_type();
        let base_root = string_only.logical_root(&options);
        let missing = string_only
            .execute_source_definition(
                b"def answer := String.length \"not-seeded\"",
                &options,
                test_limits(),
            )
            .expect_err("the String type alone must not invent String.length authority");
        // As at the pin: a `prelude` file declaring `Nat` and `String` gets
        // `Unknown constant `String.length`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `String.length`"),
            "{missing:?}"
        );
        assert_eq!(string_only.logical_root(&options), base_root);
        assert!(
            !string_only
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definition(
                b"def answer := Nat.add (String.length \"\xce\xb2eta\") (String.utf8ByteSize \"\xce\xb2eta\")",
                &options,
                test_limits(),
            )
            .expect("checked String length metrics reach Golem through nested applications");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked String metric definition must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.exit),
            Ok(Some(ClosedVmValue::Scalar(9)))
        );
        let executable =
            fln_comp::flbc::decode_canonical(&completed.flbc_artifact, CodecLimits::default())
                .expect("the exact executed String metric artifact decodes canonically");
        for expected in ["String.length", "String.utf8ByteSize"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the String metric row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_bool_comparison_rows_reach_golem_as_scalars() {
        let options = KVMap::new();
        let unseeded = engine_with_string_type();
        let base_root = unseeded.logical_root(&options);
        let missing = unseeded
            .execute_source_definition(b"def answer := Nat.beq 42 42", &options, test_limits())
            .expect_err("the scalar types alone must not invent Nat.beq authority");
        // As at the pin: a `prelude` file declaring `Nat` and `String` gets
        // `Unknown constant `Nat.beq`` (v4.32.0, 2026-10-05).
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown constant `Nat.beq`"),
            "{missing:?}"
        );
        assert_eq!(unseeded.logical_root(&options), base_root);
        assert!(
            !unseeded
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the Bool source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded Bool source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def natEq : Bool := Nat.beq 42 42",
                    b"def natLe : Bool := Nat.ble 41 42",
                    "def answer : Bool := String.decEq \"βeta\" \"βeta\"".as_bytes(),
                ],
                &options,
                test_limits(),
            )
            .expect("checked Bool comparisons reach Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked Bool comparison batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 3);
        for execution in &completed.executions {
            assert_eq!(
                closed_vm_value(&execution.exit),
                Ok(Some(ClosedVmValue::Scalar(1)))
            );
        }

        for (execution, expected) in
            completed
                .executions
                .iter()
                .zip(["Nat.beq", "Nat.ble", "String.decEq"])
        {
            let executable =
                fln_comp::flbc::decode_canonical(&execution.flbc_artifact, CodecLimits::default())
                    .expect("the exact executed Bool comparison artifact decodes canonically");
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == expected)
                .expect("the generated pin census contains the comparison row")
                .id;
            assert!(executable.functions().iter().any(|function| {
                function.code.iter().any(|instruction| {
                    matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_bool_literals_reach_golem_through_exact_constructor_rows() {
        let options = KVMap::new();
        let nat_only = seeded_engine();
        let missing = nat_only
            .execute_source_definition(b"def answer := true", &options, test_limits())
            .expect_err("the Nat-only door must not invent Bool constructor authority");
        // An elaboration error. The pin's `prelude` analog (only `Nat` declared) says
        // `Unknown identifier `true``; this door names the constructor it resolved `true` to.
        assert_eq!(
            unknown_name_message(&missing).as_deref(),
            Some("Unknown identifier `Bool.true`"),
            "{missing:?}"
        );

        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the exact Bool block passes the dual-checker council")
            .into_complete()
            .expect("the bounded Bool source seed answers completely");
        assert!(matches!(
            engine
                .environment()
                .find(&Name::from_components(["Bool", "false"])),
            Some(ConstantInfo::Ctor(constructor)) if constructor.cidx == 0
        ));
        assert!(matches!(
            engine
                .environment()
                .find(&Name::from_components(["Bool", "true"])),
            Some(ConstantInfo::Ctor(constructor)) if constructor.cidx == 1
        ));

        let completed = engine
            .execute_source_definitions(
                &[
                    b"def yes := true",
                    b"def no := Bool.false",
                    b"def keep (flag : Bool) : Bool := flag",
                    b"def answer := keep yes",
                ],
                &options,
                test_limits(),
            )
            .expect("checked Bool constructors and a Bool parameter reach Golem");
        let Outcome::Complete(completed) = completed else {
            panic!("the checked Bool literal batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 4);
        assert_eq!(
            closed_vm_value(&completed.executions[0].exit),
            Ok(Some(ClosedVmValue::Scalar(1)))
        );
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::Scalar(0)))
        );
        assert_eq!(
            closed_vm_value(&completed.executions[3].exit),
            Ok(Some(ClosedVmValue::Scalar(1)))
        );

        for (execution, expected) in [
            (&completed.executions[0], 1_u64),
            (&completed.executions[1], 0_u64),
        ] {
            let executable =
                fln_comp::flbc::decode_canonical(&execution.flbc_artifact, CodecLimits::default())
                    .expect("the Bool constructor artifact decodes canonically");
            assert!(matches!(
                &executable.functions()[0].code[0],
                fln_comp::flbc::Instruction::Nat { value, .. } if *value == expected
            ));
        }
    }

    #[test]
    fn scalar_bool_compiler_binding_requires_the_exact_seed_constructor_row() {
        let Declaration::Inductive(block) = fln_elab::seed::bool_seed_declaration() else {
            panic!("the source seed must expose the exact Bool block");
        };
        let exact = block.ctors[1].clone();
        let name = exact.base.name.clone();
        let exact_environment = Environment::new()
            .add_decl(ConstantInfo::Ctor(exact.clone()))
            .expect("the exact constructor row enters the isolated fixture");
        assert_eq!(
            source_scalar_constructor_binding(&exact_environment, &name),
            Some(ScalarConstructorBinding {
                name: name.clone(),
                universe_arity: 0,
                value: true,
            })
        );

        let mut forged = exact;
        forged.cidx = 0;
        let forged_environment = Environment::new()
            .add_decl(ConstantInfo::Ctor(forged))
            .expect("the untrusted imported fixture can carry a forged row");
        assert_eq!(
            source_scalar_constructor_binding(&forged_environment, &name),
            None,
            "a Bool.true spelling cannot grant scalar true authority to a nonmatching row"
        );
    }

    #[test]
    fn checked_global_named_true_remains_an_ordinary_nat_definition() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the exact Bool block passes the dual-checker council")
            .into_complete()
            .expect("the bounded Bool source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[b"def true : Nat := 7", b"def answer := Nat.add true 1"],
                &options,
                test_limits(),
            )
            .expect("a checked exact global named true wins ordinary name resolution");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary true-name batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::Scalar(8)))
        );
    }

    #[test]
    fn checked_definitions_named_bool_comparisons_remain_ordinary() {
        let options = KVMap::new();
        let engine = engine_with_string_type();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def Nat.beq (left right : Nat) : Nat := left",
                    b"def Nat.ble (left right : Nat) : Nat := right",
                    b"def String.decEq (left right : String) : String := left",
                    b"def numeric := Nat.beq (Nat.ble 1 2) 3",
                    b"def answer := String.decEq \"ordinary\" \"ignored\"",
                ],
                &options,
                test_limits(),
            )
            .expect("ordinary checked comparison names remain ordinary functions");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary comparison batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[3].exit),
            Ok(Some(ClosedVmValue::Scalar(2)))
        );
        assert_eq!(
            closed_vm_value(&completed.executions[4].exit),
            Ok(Some(ClosedVmValue::String("ordinary".to_owned())))
        );

        for execution in [&completed.executions[3], &completed.executions[4]] {
            let executable =
                fln_comp::flbc::decode_canonical(&execution.flbc_artifact, CodecLimits::default())
                    .expect("the exact ordinary comparison artifact decodes canonically");
            for forbidden in ["Nat.beq", "Nat.ble", "String.decEq"] {
                let row = fln_vm::extern_table_generated::EXTERN_ROWS
                    .iter()
                    .find(|row| row.name == forbidden)
                    .expect("the generated pin census contains the comparison row")
                    .id;
                assert!(executable.functions().iter().all(|function| {
                    function.code.iter().all(|instruction| {
                        !matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                    })
                }));
            }
        }
    }

    #[test]
    fn checked_definitions_named_string_length_metrics_remain_ordinary() {
        let options = KVMap::new();
        let engine = engine_with_string_type();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def choose (left right : Nat) : Nat := left",
                    b"def String.length (value : String) : Nat := 7",
                    b"def String.utf8ByteSize (value : String) : Nat := 8",
                    b"def answer := choose (String.length \"ordinary\") (String.utf8ByteSize \"ordinary\")",
                ],
                &options,
                test_limits(),
            )
            .expect("ordinary checked String metric names remain ordinary functions");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary String metric batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[3].exit),
            Ok(Some(ClosedVmValue::Scalar(7)))
        );
        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[3].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed ordinary String metric artifact decodes canonically");
        for forbidden in ["String.length", "String.utf8ByteSize"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == forbidden)
                .expect("the generated pin census contains the String metric row")
                .id;
            assert!(executable.functions().iter().all(|function| {
                function.code.iter().all(|instruction| {
                    !matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_definition_named_nat_add_is_not_replaced_by_the_seed_intrinsic() {
        let options = KVMap::new();
        let engine = seeded_engine();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def Nat.add (left right : Nat) : Nat := left",
                    b"def answer := 40 + 2",
                ],
                &options,
                test_limits(),
            )
            .expect("an ordinary checked definition named Nat.add remains an ordinary function");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary Nat.add definition batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::Scalar(40)))
        );
        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[1].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed ordinary-function FLBC decodes canonically");
        let nat_add_row = fln_vm::extern_table_generated::EXTERN_ROWS
            .iter()
            .find(|row| row.name == "Nat.add")
            .expect("the generated pin census contains Nat.add")
            .id;
        assert!(executable.functions().iter().all(|function| {
            function.code.iter().all(|instruction| {
                !matches!(
                    instruction,
                    Instruction::Intrinsic { row, .. } if row == nat_add_row
                )
            })
        }));
    }

    #[test]
    fn checked_definitions_named_nat_mul_and_sub_are_not_replaced_by_seed_intrinsics() {
        let options = KVMap::new();
        let engine = seeded_engine();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def Nat.mul (left right : Nat) : Nat := left",
                    b"def Nat.sub (left right : Nat) : Nat := right",
                    b"def answer := Nat.sub (Nat.mul 40 2) 3",
                ],
                &options,
                test_limits(),
            )
            .expect("ordinary checked arithmetic names remain ordinary functions");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary arithmetic definition batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[2].exit),
            Ok(Some(ClosedVmValue::Scalar(3)))
        );
        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[2].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed ordinary-function FLBC decodes canonically");
        for forbidden in ["Nat.mul", "Nat.sub"] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == forbidden)
                .expect("the generated pin census contains the arithmetic row")
                .id;
            assert!(executable.functions().iter().all(|function| {
                function.code.iter().all(|instruction| {
                    !matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_definitions_named_bounded_nat_rows_remain_ordinary() {
        let options = KVMap::new();
        let engine = seeded_engine();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def Nat.pred (value : Nat) : Nat := value",
                    b"def Nat.div (left right : Nat) : Nat := left",
                    b"def Nat.mod (left right : Nat) : Nat := left",
                    b"def Nat.gcd (left right : Nat) : Nat := left",
                    b"def Nat.land (left right : Nat) : Nat := left",
                    b"def Nat.lor (left right : Nat) : Nat := left",
                    b"def Nat.xor (left right : Nat) : Nat := left",
                    b"def Nat.pow (left right : Nat) : Nat := left",
                    b"def Nat.log2 (value : Nat) : Nat := value",
                    b"def Nat.shiftLeft (left right : Nat) : Nat := left",
                    b"def Nat.shiftRight (left right : Nat) : Nat := left",
                    b"def answer := Nat.shiftRight (Nat.shiftLeft (Nat.log2 (Nat.pow (Nat.xor (Nat.lor (Nat.land (Nat.gcd (Nat.mod (Nat.div (Nat.pred 1) 2) 3) 4) 5) 6) 7) 8)) 9) 10",
                ],
                &options,
                test_limits(),
            )
            .expect("ordinary checked bounded Nat names remain ordinary functions");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary bounded Nat batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[11].exit),
            Ok(Some(ClosedVmValue::Scalar(1)))
        );
        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[11].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed ordinary bounded Nat artifact decodes canonically");
        for forbidden in [
            "Nat.pred",
            "Nat.div",
            "Nat.mod",
            "Nat.gcd",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
            "Nat.pow",
            "Nat.log2",
            "Nat.shiftLeft",
            "Nat.shiftRight",
        ] {
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == forbidden)
                .expect("the generated pin census contains the bounded Nat row")
                .id;
            assert!(executable.functions().iter().all(|function| {
                function.code.iter().all(|instruction| {
                    !matches!(instruction, Instruction::Intrinsic { row: actual, .. } if actual == row)
                })
            }));
        }
    }

    #[test]
    fn checked_definition_named_string_append_is_not_replaced_by_the_seed_intrinsic() {
        let options = KVMap::new();
        let engine = engine_with_string_type();
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def String.append (left right : String) : String := left",
                    b"def message := \"ordinary\" ++ \"ignored\" ++ \"intrinsic\"",
                ],
                &options,
                test_limits(),
            )
            .expect("an ordinary checked String.append remains an ordinary function");
        let Outcome::Complete(completed) = completed else {
            panic!("the ordinary String.append definition batch must answer completely");
        };
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::String("ordinary".to_owned())))
        );
        let executable = fln_comp::flbc::decode_canonical(
            &completed.executions[1].flbc_artifact,
            CodecLimits::default(),
        )
        .expect("the exact executed ordinary-function FLBC decodes canonically");
        let append_row = fln_vm::extern_table_generated::EXTERN_ROWS
            .iter()
            .find(|row| row.name == "String.append")
            .expect("the generated pin census contains String.append")
            .id;
        assert!(executable.functions().iter().all(|function| {
            function.code.iter().all(|instruction| {
                !matches!(instruction, Instruction::Intrinsic { row, .. } if row == append_row)
            })
        }));
    }

    #[test]
    fn inferred_string_application_executes_on_the_source_door() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def copy (value : String) := value",
                    b"def message := copy \"inferred\"",
                ],
                &options,
                test_limits(),
            )
            .expect("an un-ascribed String application must not be stamped Nat");
        let Outcome::Complete(completed) = completed else {
            panic!("the inferred String application batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 2);
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::String("inferred".to_owned())))
        );
    }

    #[test]
    fn explicit_source_let_type_executes_and_a_mismatch_publishes_nothing() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let base_root = engine.logical_root(&options);
        let broken_name = Name::from_components(["broken"]);

        let mismatch = engine
            .execute_source_definition(
                b"def broken := let value : Nat := \"wrong\"; value",
                &options,
                test_limits(),
            )
            .expect_err("an explicit let type is checked against its value");
        // `String` against `Nat` is a rigid mismatch: refused at elaboration, as the pinned
        // lean does ("Type mismatch \"wrong\" has type String but is expected to have type
        // Nat", fln-azxg), never handed to K1 as a typed body.
        assert!(
            matches!(
                &mismatch,
                EngineExecutionError::Frontend(super::DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::TypeMismatch { .. }
                    )
                ))
            ),
            "unexpected explicit let mismatch: {mismatch:?}"
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&broken_name));

        let completed = engine
            .execute_source_definitions(
                &[
                    b"def copy (value : String) := value",
                    b"def message := let value : String := copy \"typed\"; value",
                ],
                &options,
                test_limits(),
            )
            .expect("a corrected explicitly typed let recovers on the same engine");
        let Outcome::Complete(completed) = completed else {
            panic!("the explicitly typed String let batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 2);
        assert_eq!(
            closed_vm_value(&completed.executions[1].exit),
            Ok(Some(ClosedVmValue::String("typed".to_owned())))
        );
    }

    #[test]
    fn inferred_function_alias_is_callable_on_the_source_door() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def copy (value : String) := value",
                    b"def alias := copy",
                    b"def message := alias \"via-alias\"",
                ],
                &options,
                test_limits(),
            )
            .expect("an un-ascribed function alias must stay a String function, not Nat");
        let Outcome::Complete(completed) = completed else {
            panic!("the function-alias batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 3);
        assert_eq!(
            closed_vm_value(&completed.executions[2].exit),
            Ok(Some(ClosedVmValue::String("via-alias".to_owned())))
        );
    }

    #[test]
    fn returning_a_function_from_a_parameter_is_eta_applied() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def copy (value : String) := value",
                    b"def wrap (ignored : String) := copy",
                    b"def message := wrap \"ignored\" \"kept\"",
                ],
                &options,
                test_limits(),
            )
            .expect("fun ignored => copy must compile as fun ignored value => copy value");
        let Outcome::Complete(completed) = completed else {
            panic!("the function-returning wrapper batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 3);
        assert_eq!(
            closed_vm_value(&completed.executions[2].exit),
            Ok(Some(ClosedVmValue::String("kept".to_owned())))
        );
    }

    #[test]
    fn partial_application_of_a_checked_function_eta_lifts_used_binders() {
        let options = KVMap::new();
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let completed = engine
            .execute_source_definitions(
                &[
                    b"def first (x y : Nat) := x",
                    b"def apply (n : Nat) := first n",
                    b"def answer := apply 17 2",
                ],
                &options,
                test_limits(),
            )
            .expect("fun n => first n must compile as fun n y => first n y");
        let Outcome::Complete(completed) = completed else {
            panic!("the partial-application batch must answer completely");
        };
        assert_eq!(completed.executions.len(), 3);
        assert_eq!(
            closed_vm_value(&completed.executions[2].exit),
            Ok(Some(ClosedVmValue::Scalar(17)))
        );
    }

    #[test]
    fn checked_runtime_catalog_refuses_unmapped_types_without_publishing() {
        let engine = engine_with_string_type();
        let options = KVMap::new();
        let token_type = Expr::const_(Name::from_components(["Token"]), Vec::new());
        let admitted = engine
            .admit_declaration(
                typed_axiom("Token", Expr::sort(Level::one())),
                &options,
                EngineAdmissionLimits::new(test_budget()),
            )
            .expect("the opaque test type reaches both council seats")
            .into_complete()
            .expect("the bounded opaque type admission answers completely");
        let base_root = admitted.engine.logical_root(&options);
        let name = Name::from_components(["tokenIdentity"]);

        let error = admitted
            .engine
            .execute_definition(
                identity_definition("tokenIdentity", token_type),
                &options,
                test_limits(),
            )
            .expect_err("an unmapped source type has no invented runtime ABI");
        assert!(matches!(
            error,
            EngineExecutionError::Ingress(IngressError::UnknownLambda { .. })
        ));
        assert_eq!(admitted.engine.logical_root(&options), base_root);
        assert!(!admitted.engine.environment().contains(&name));
    }

    #[test]
    fn checked_multi_parameter_nat_function_preserves_argument_order() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let first_name = Name::from_components(["first"]);
        let published = engine
            .execute_definition(first_nat_definition("first"), &options, test_limits())
            .expect("the two-parameter checked function is executable");
        let Outcome::Complete(published) = published else {
            panic!("the small checked function must answer completely");
        };

        let call = Expr::app(
            Expr::app(
                Expr::const_(first_name, Vec::new()),
                Expr::lit(Literal::Nat(NatLit::from_u64(17))),
            ),
            Expr::lit(Literal::Nat(NatLit::from_u64(29))),
        );
        let selected = published
            .engine
            .execute_definition(definition("selected", call), &options, test_limits())
            .expect("the environment-derived two-parameter catalog entry compiles");
        let Outcome::Complete(selected) = selected else {
            panic!("the checked function application must answer completely");
        };
        let VmExit::Returned(returned) = selected.exit else {
            panic!("the checked function application must return normally");
        };
        assert_eq!(returned.value.unbox(), 17);
    }

    #[test]
    fn bounded_source_calls_checked_nat_functions_and_recovers_after_an_argument_bound() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let published = engine
            .execute_definition(first_nat_definition("first"), &options, test_limits())
            .expect("the checked two-parameter function publishes");
        let Outcome::Complete(published) = published else {
            panic!("the small checked function must answer completely");
        };
        let base_root = published.engine.logical_root(&options);
        let selected_name = Name::from_components(["selected"]);

        let mut constrained = test_limits();
        constrained.ingress.max_application_args = 1;
        let error = published
            .engine
            .execute_nat_definition(b"def selected := first 17 29", &options, constrained)
            .expect_err("two source arguments exceed the explicit one-argument bound");
        assert_eq!(
            error,
            EngineExecutionError::Ingress(IngressError::ResourceLimit {
                resource: IngressResource::ApplicationArguments,
                limit: 1,
                observed: 2,
            })
        );
        assert_eq!(published.engine.logical_root(&options), base_root);
        assert!(!published.engine.environment().contains(&selected_name));

        let selected = published
            .engine
            .execute_nat_definition(b"def selected := first 17 29", &options, test_limits())
            .expect("the same source application recovers under sufficient bounds");
        let Outcome::Complete(selected) = selected else {
            panic!("the bounded source call must answer completely");
        };
        let VmExit::Returned(returned) = selected.exit else {
            panic!("the bounded source call must return normally");
        };
        assert_eq!(returned.value.unbox(), 17);
        assert!(selected.engine.environment().contains(&selected_name));
    }

    #[test]
    fn checked_definition_batch_publishes_a_function_and_dependent_call_atomically() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let identity_name = Name::from_components(["identity"]);
        let declarations = [
            nat_identity_definition("identity"),
            definition(
                "answer",
                Expr::app(
                    Expr::const_(identity_name.clone(), Vec::new()),
                    Expr::lit(Literal::Nat(NatLit::from_u64(42))),
                ),
            ),
        ];
        let completed = engine
            .execute_definitions(&declarations, &options, test_limits())
            .expect("the elaborated project uses the checked batch door");
        let Outcome::Complete(completed) = completed else {
            panic!("the small checked project must answer completely");
        };

        assert_eq!(completed.executions.len(), 2);
        assert_eq!(completed.engine.environment().len(), 3);
        assert_eq!(completed.base_logical_root, engine.logical_root(&options));
        assert_eq!(
            completed.executions[0].result_logical_root,
            completed.executions[1].base_logical_root
        );
        assert!(completed.engine.environment().contains(&identity_name));
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
        let VmExit::Returned(returned) = &completed.executions[1].exit else {
            panic!("the dependent checked definition must return normally");
        };
        assert_eq!(value_kind(&returned.value), ValueKind::Scalar);
        assert_eq!(returned.value.unbox(), 42);
    }

    #[test]
    fn checked_definition_batch_hides_partial_progress_and_recovers_after_refusal() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let empty: [Declaration; 0] = [];
        assert_eq!(
            engine
                .execute_definitions(&empty, &options, test_limits())
                .expect_err("an empty elaborated project is not a successful batch"),
            EngineExecutionError::EmptyBatch
        );

        let postulate_name = Name::from_components(["postulate"]);
        let declarations = [
            definition("answer", Expr::lit(Literal::Nat(NatLit::from_u64(42)))),
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: postulate_name.clone(),
                    level_params: Vec::new(),
                    type_: nat_type(),
                },
                is_unsafe: false,
            }),
        ];
        let error = engine
            .execute_definitions(&declarations, &options, test_limits())
            .expect_err("a declaration without executable content aborts the project");
        assert!(matches!(
            error,
            EngineExecutionError::BatchCommand {
                index: 1,
                error,
                ..
            } if matches!(
                error.as_ref(),
                EngineExecutionError::UnsupportedDeclaration { kind: "axiom" }
            )
        ));
        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(engine.environment().len(), 1);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
        assert!(!engine.environment().contains(&postulate_name));

        let recovered = engine
            .execute_definitions(&declarations[..1], &options, test_limits())
            .expect("the original snapshot accepts a corrected retry");
        let Outcome::Complete(recovered) = recovered else {
            panic!("the corrected project must answer completely");
        };
        assert_eq!(recovered.engine.environment().len(), 2);
        let VmExit::Returned(returned) = &recovered.executions[0].exit else {
            panic!("the recovered checked definition must return normally");
        };
        assert_eq!(returned.value.unbox(), 42);
    }

    #[test]
    fn checked_definition_ingress_refuses_non_executable_declarations_atomically() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let declaration = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: Name::from_components(["postulate"]),
                level_params: Vec::new(),
                type_: nat_type(),
            },
            is_unsafe: false,
        });
        let error = engine
            .execute_definition(declaration, &options, test_limits())
            .expect_err("an axiom has no executable body");

        assert_eq!(
            error,
            EngineExecutionError::UnsupportedDeclaration { kind: "axiom" }
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["postulate"]))
        );
    }

    #[test]
    fn checked_definition_ingress_hides_a_successor_when_compilation_refuses() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let name = Name::from_components(["universe"]);
        let declaration = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            value: Expr::sort(Level::zero()),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name.clone()],
        });
        let error = engine
            .execute_definition(declaration, &options, test_limits())
            .expect_err("K1 accepts the sort definition but compiler ingress refuses it");

        assert!(matches!(error, EngineExecutionError::Ingress(_)));
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(!engine.environment().contains(&name));
    }

    #[test]
    fn bounded_source_batch_chains_real_root_transitions_in_order() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let sources: [&[u8]; 2] = [b"def first := 1", b"def second := first"];
        let completed = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect("both supported commands execute");
        let Outcome::Complete(completed) = completed else {
            panic!("the small bounded batch must answer completely");
        };

        assert_eq!(completed.executions.len(), 2);
        assert_eq!(completed.engine.environment().len(), 3);
        assert_eq!(completed.base_logical_root, engine.logical_root(&options));
        assert_eq!(
            completed.executions[0].result_logical_root,
            completed.executions[1].base_logical_root
        );
        assert_eq!(
            completed.result_logical_root,
            completed.engine.logical_root(&options)
        );
        let VmExit::Returned(returned) = &completed.executions[1].exit else {
            panic!("the dependent second definition must return normally");
        };
        assert_eq!(returned.value.unbox(), 1);
    }

    #[test]
    fn closed_source_modules_derive_import_order_and_execute_the_entry_last() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let middle = Name::from_components(["Project", "Middle"]);
        let base = Name::from_components(["Project", "Base"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Project.Middle\ndef answer : Nat := Nat.add middle 1",
            },
            SourceModuleInput {
                name: &base,
                source: b"def base : Nat := 20",
            },
            SourceModuleInput {
                name: &middle,
                source: b"import Project.Base\ndef middle : Nat := Nat.mul base 2",
            },
        ];

        let completed = engine
            .execute_source_modules(&modules, &main, &options, test_limits())
            .expect("the exact closed source graph reaches the native pipeline");
        let Outcome::Complete(completed) = completed else {
            panic!("the bounded source graph must answer completely");
        };

        let names = completed
            .executions
            .iter()
            .map(|execution| match &execution.declaration {
                Declaration::Defn(definition) => definition.base.name.to_display_string(),
                other => panic!("source execution produced non-definition {other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(names, ["base", "middle", "answer"]);
        assert_eq!(completed.source_module_order, [base, middle, main]);
        let VmExit::Returned(returned) = &completed.executions[2].exit else {
            panic!("the entry definition must return normally");
        };
        assert_eq!(returned.value.unbox(), 41);
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
    }

    #[test]
    fn closed_source_modules_require_a_supported_command_in_the_entry_only() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let dependency = Name::from_components(["Dependency"]);
        let empty_entry = [
            SourceModuleInput {
                name: &main,
                source: b"import Dependency\n",
            },
            SourceModuleInput {
                name: &dependency,
                source: b"def dependency : Nat := 42",
            },
        ];
        let base_root = engine.logical_root(&options);

        let error = engine
            .execute_source_modules(&empty_entry, &main, &options, test_limits())
            .expect_err("a dependency result must not masquerade as the entry product");
        assert_eq!(
            error,
            EngineExecutionError::EmptySourceEntry {
                module: main.clone(),
            }
        );
        assert_eq!(
            error.to_string(),
            "source entry module `Main` contains no supported command to execute"
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["dependency"]))
        );

        let empty_dependency = [
            SourceModuleInput {
                name: &main,
                source: b"import Dependency\ndef answer : Nat := 42",
            },
            SourceModuleInput {
                name: &dependency,
                source: b"",
            },
        ];
        let completed = engine
            .execute_source_modules(&empty_dependency, &main, &options, test_limits())
            .expect("only the entry needs an executable product")
            .into_complete()
            .expect("the repaired entry answers completely");
        assert_eq!(completed.executions.len(), 1);
        assert_eq!(completed.source_module_order, [dependency, main]);
        assert!(matches!(completed.executions[0].exit, VmExit::Returned(_)));
        if let VmExit::Returned(returned) = &completed.executions[0].exit {
            assert_eq!(returned.value.unbox(), 42);
        }
    }

    #[test]
    fn source_modules_cannot_borrow_declarations_from_unimported_siblings() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let provider = Name::from_components(["A"]);
        let consumer = Name::from_components(["B"]);
        let leaking = [
            SourceModuleInput {
                name: &main,
                source: b"import A\nimport B\ndef answer : Nat := Nat.add borrowed 1",
            },
            SourceModuleInput {
                name: &provider,
                source: b"def leaked : Nat := 40",
            },
            SourceModuleInput {
                name: &consumer,
                source: b"def borrowed : Nat := Nat.add leaked 1",
            },
        ];
        let base_root = engine.logical_root(&options);

        let error = engine
            .execute_source_modules(&leaking, &main, &options, test_limits())
            .expect_err("topological order must not grant one sibling visibility into another");
        assert_eq!(
            error,
            EngineExecutionError::SourceModuleVisibility {
                module: consumer.clone(),
                declaration: Name::from_components(["borrowed"]),
                referenced: Name::from_components(["leaked"]),
                owner: provider.clone(),
            }
        );
        assert_eq!(engine.logical_root(&options), base_root);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["borrowed"]))
        );

        let closed = [
            SourceModuleInput {
                name: &main,
                source: b"import B\ndef answer : Nat := Nat.add leaked 2",
            },
            SourceModuleInput {
                name: &provider,
                source: b"def leaked : Nat := 40",
            },
            SourceModuleInput {
                name: &consumer,
                source: b"import A\ndef borrowed : Nat := Nat.add leaked 1",
            },
        ];
        let completed = engine
            .execute_source_modules(&closed, &main, &options, test_limits())
            .expect("adding the missing transitive import repairs the same source closure")
            .into_complete()
            .expect("the repaired source closure answers completely");
        assert_eq!(completed.source_module_order, [provider, consumer, main]);
        let VmExit::Returned(returned) = &completed.executions[2].exit else {
            panic!("the repaired entry definition must return normally");
        };
        assert_eq!(returned.value.unbox(), 42);
    }

    #[test]
    fn source_module_visibility_scan_is_bounded_and_recoverable() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the bounded source seed reaches both council seats")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let dependency = Name::from_components(["Dependency"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Dependency\ndef answer : Nat := dependency",
            },
            SourceModuleInput {
                name: &dependency,
                source: b"def dependency : Nat := 7",
            },
        ];
        let mut exhausted = test_limits();
        exhausted.source_modules.max_dependency_presentations = 0;

        assert_eq!(
            engine
                .execute_source_modules(&modules, &main, &options, exhausted)
                .expect_err("zero visibility presentations is a typed resource stop"),
            EngineExecutionError::SourceDependencyPresentationLimit {
                observed: 1,
                limit: 0,
            }
        );
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );

        assert!(matches!(
            engine.execute_source_modules(&modules, &main, &options, test_limits()),
            Ok(Outcome::Complete(_))
        ));
    }

    #[test]
    fn unresolved_source_imports_never_enter_the_legacy_ordered_batch() {
        let engine = seeded_engine();
        let imports: [&[u8]; 1] = [b"import Missing\ndef answer := 1"];
        let error = engine
            .execute_source_definitions(&imports, &KVMap::new(), test_limits())
            .expect_err("an ordered byte batch is not import resolver authority");
        assert!(matches!(
            error,
            EngineExecutionError::ImportsRequireResolver { imports }
                if imports == vec![Name::from_components(["Missing"])]
        ));
        assert_eq!(engine.environment().len(), 1);
    }

    #[test]
    fn closed_source_modules_refuse_missing_duplicate_cyclic_and_unused_rows() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let other = Name::from_components(["Other"]);
        let missing = [SourceModuleInput {
            name: &main,
            source: b"import Absent\ndef answer := 1",
        }];
        assert!(matches!(
            engine.execute_source_modules(&missing, &main, &options, test_limits()),
            Err(EngineExecutionError::MissingSourceImports { module, imports })
                if module == main && imports == vec![Name::from_components(["Absent"])]
        ));
        let empty_missing = [SourceModuleInput {
            name: &main,
            source: b"import Absent\n",
        }];
        assert!(matches!(
            engine.execute_source_modules(&empty_missing, &main, &options, test_limits()),
            Err(EngineExecutionError::MissingSourceImports { module, imports })
                if module == main && imports == vec![Name::from_components(["Absent"])]
        ));

        let duplicate = [
            SourceModuleInput {
                name: &main,
                source: b"def first := 1",
            },
            SourceModuleInput {
                name: &main,
                source: b"def second := 2",
            },
        ];
        assert!(matches!(
            engine.execute_source_modules(&duplicate, &main, &options, test_limits()),
            Err(EngineExecutionError::DuplicateSourceModule { module }) if module == main
        ));

        let cycle = [
            SourceModuleInput {
                name: &main,
                source: b"import Other\ndef answer := other",
            },
            SourceModuleInput {
                name: &other,
                source: b"import Main\ndef other := answer",
            },
        ];
        assert!(matches!(
            engine.execute_source_modules(&cycle, &main, &options, test_limits()),
            Err(EngineExecutionError::SourceModuleCycle { modules }) if modules.len() == 2
        ));

        let unused = [
            SourceModuleInput {
                name: &main,
                source: b"def answer := 1",
            },
            SourceModuleInput {
                name: &other,
                source: b"def other := 2",
            },
        ];
        assert!(matches!(
            engine.execute_source_modules(&unused, &main, &options, test_limits()),
            Err(EngineExecutionError::UnreachableSourceModules { entry, modules })
                if entry == main && modules == vec![other]
        ));
        assert_eq!(engine.environment().len(), 1);
    }

    #[test]
    fn closed_source_module_planning_limits_are_typed_and_recoverable() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let main = Name::from_components(["Main"]);
        let dependency = Name::from_components(["Dependency"]);
        let modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Dependency\ndef answer := dependency",
            },
            SourceModuleInput {
                name: &dependency,
                source: b"def dependency := 7",
            },
        ];
        let mut limited = test_limits();
        limited.source_modules.max_imports = 0;
        assert_eq!(
            engine
                .execute_source_modules(&modules, &main, &options, limited)
                .expect_err("zero import presentations is an explicit planning stop"),
            EngineExecutionError::SourceImportLimit {
                observed: 1,
                limit: 0,
            }
        );
        assert_eq!(engine.environment().len(), 1);

        let completed = engine
            .execute_source_modules(&modules, &main, &options, test_limits())
            .expect("the same graph recovers under the ordinary bound");
        assert!(matches!(completed, Outcome::Complete(_)));

        let hierarchical = Name::from_components(["Project", "Dependency"]);
        let hierarchical_modules = [
            SourceModuleInput {
                name: &main,
                source: b"import Project.Dependency\ndef answer := dependency",
            },
            SourceModuleInput {
                name: &hierarchical,
                source: b"def dependency := 7",
            },
        ];
        let mut shallow = test_limits();
        shallow.source_modules.max_name_depth = 1;
        assert!(matches!(
            engine.execute_source_modules(&hierarchical_modules, &main, &options, shallow),
            Err(EngineExecutionError::SourceModuleNameLimit {
                module,
                observed: 2,
                limit: 1,
            }) if module == hierarchical
        ));
    }

    #[test]
    fn bounded_source_batch_flattens_multiple_commands_in_one_file() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let sources: [&[u8]; 1] = [
            b"-- def hidden\r\ndef first (x y : Nat) : Nat := x\r\ndef selected : Nat := first 17 29",
        ];
        let completed = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect("both commands in the file execute");
        let Outcome::Complete(completed) = completed else {
            panic!("the bounded source file must answer completely");
        };

        assert_eq!(completed.executions.len(), 2);
        assert_eq!(completed.engine.environment().len(), 3);
        assert_eq!(
            completed.executions[0].result_logical_root,
            completed.executions[1].base_logical_root
        );
        let VmExit::Returned(returned) = &completed.executions[1].exit else {
            panic!("the dependent command must return normally");
        };
        assert_eq!(returned.value.unbox(), 17);
    }

    #[test]
    fn bounded_source_batch_rebases_later_parse_refusals_to_the_file() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let sources: [&[u8]; 1] = [b"def first := 1\r\ndef second : String := first"];
        let error = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect_err("the unsupported second result type must abort the file");

        assert!(matches!(
            error,
            EngineExecutionError::BatchCommand {
                index: 1,
                error,
                ..
            } if matches!(
                error.as_ref(),
                EngineExecutionError::Frontend(NatDefinitionFrontendError::Parse(
                    fln_parse::NatDefinitionParseError::OutsideSeedGrammar { at, .. }
                )) if at.0 == 29
            )
        ));
        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(engine.environment().len(), 1);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["first"]))
        );
    }

    #[test]
    fn bounded_source_batch_composes_first_order_nat_functions_through_a_let_chain() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let sources: [&[u8]; 3] = [
            b"def first (x y : Nat) : Nat := x",
            b"def choose (x : Nat) : Nat := first x 29",
            b"def selected : Nat := let input := 17; let copied := input; choose copied",
        ];
        let completed = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect("composed source-defined functions execute atomically");
        let Outcome::Complete(completed) = completed else {
            panic!("the bounded source project must answer completely");
        };

        assert_eq!(completed.executions.len(), 3);
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["first"]))
        );
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["choose"]))
        );
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["selected"]))
        );
        let VmExit::Returned(returned) = &completed.executions[2].exit else {
            panic!("the source call must return normally");
        };
        assert_eq!(returned.value.unbox(), 17);
    }

    #[test]
    fn bounded_source_batch_exposes_no_successor_after_a_later_refusal() {
        let engine = seeded_engine();
        let options = KVMap::new();
        let base_root = engine.logical_root(&options);
        let empty: [&[u8]; 0] = [];
        assert_eq!(
            engine
                .execute_nat_definitions(&empty, &options, test_limits())
                .expect_err("a zero-command batch is not a successful project"),
            EngineExecutionError::EmptyBatch
        );

        let sources: [&[u8]; 2] = [b"def answer := 1", b"def answer := 2"];
        let error = engine
            .execute_nat_definitions(&sources, &options, test_limits())
            .expect_err("the duplicate second command must abort the batch");
        assert!(matches!(
            error,
            EngineExecutionError::BatchCommand {
                index: 1,
                error,
                ..
            } if matches!(
                error.as_ref(),
                EngineExecutionError::KernelRejected {
                    class: RejectClass::AlreadyDeclared,
                    ..
                }
            )
        ));
        assert_eq!(engine.logical_root(&options), base_root);
        assert_eq!(engine.environment().len(), 1);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["answer"]))
        );
    }

    /// End-to-end test that the bounded source's new `<=` and `<` infix
    /// spellings reach the VM and produce the right Bool. Exercises the full
    /// source → K1 → independent checker → FIR → FLBC → Golem path with the
    /// decision-procedure extern rows that were previously unbridged in the
    /// bounded source bridge.
    #[test]
    fn bounded_source_supports_nat_le_and_lt_infix_end_to_end() {
        let engine = Engine::with_source_seed(EngineAdmissionLimits::new(test_budget()))
            .expect("the source seed passes the dual-checker council")
            .into_complete()
            .expect("the bounded source seed answers completely");
        let options = KVMap::new();
        let sources: [&[u8]; 5] = [
            b"def lt_pos : Bool := 1 < 2",
            b"def lt_eq : Bool := 2 < 2",
            b"def le_pos : Bool := 1 <= 2",
            b"def le_eq : Bool := 2 <= 2",
            b"def le_neg : Bool := 3 <= 2",
        ];
        let completed = engine
            .execute_source_definitions(&sources, &options, test_limits())
            .expect("the bounded source reaches Golem for every comparison shape")
            .into_complete()
            .expect("the bounded batch answers completely");
        let vm_exits: Vec<_> = completed
            .executions
            .iter()
            .map(|execution| {
                let VmExit::Returned(returned) = &execution.exit else {
                    panic!("the bounded comparison must return normally");
                };
                assert_eq!(value_kind(&returned.value), ValueKind::Scalar);
                let scalar = returned.value.unbox();
                assert!(
                    scalar == 0 || scalar == 1,
                    "Bool must be 0 or 1, got {scalar}"
                );
                scalar
            })
            .collect();
        assert_eq!(vm_exits, vec![1, 0, 1, 1, 0], "1<2, 2<2, 1<=2, 2<=2, 3<=2");
        // The published engine now holds every comparison; the seed
        // additionally exposes Nat.decLe and Nat.decLt by name.
        assert!(
            engine.environment().len() <= completed.engine.environment().len(),
            "the published snapshot must extend the seed"
        );
        assert!(
            completed
                .engine
                .environment()
                .contains(&Name::from_components(["lt_pos"]))
        );
    }

    /// fln-32rr: shared subterms are presented once. The term doubles one node
    /// 64 times, so as a tree it has 2^65 - 1 nodes; as a DAG, 65.
    #[test]
    fn constant_references_present_each_shared_node_once() {
        let mut term = Expr::const_(Name::from_components(["shared"]), Vec::new());
        for _ in 0..64 {
            term = Expr::app(term.clone(), term);
        }
        let mut names = std::collections::BTreeSet::new();
        let mut presentations = 0;
        assert_eq!(
            super::collect_constant_references(&term, &mut names, &mut presentations, 65),
            Ok(())
        );
        assert_eq!(presentations, 65);
        assert_eq!(
            names.into_iter().collect::<Vec<_>>(),
            [Name::from_components(["shared"])]
        );
        let mut presentations = 0;
        assert_eq!(
            super::collect_constant_references(
                &term,
                &mut std::collections::BTreeSet::new(),
                &mut presentations,
                64
            ),
            Err(super::ConstantReferenceCollectionError::PresentationLimit {
                observed: 65,
                limit: 64
            }),
            "the limit still bounds distinct nodes"
        );
    }

    /// A refused host allocation inside one module's check is that module's typed
    /// non-answer, and the process goes on (fln-frontier-oom-abort-w9dx). The
    /// allocation really fails: the test re-runs itself under a 4 GiB address-space
    /// limit (`prlimit --as`), installs the hook, and asks for 8 GiB inside the
    /// frontier's guard.
    #[test]
    fn a_refused_host_allocation_in_a_module_check_is_that_module_s_non_answer() {
        const CHILD: &str = "FLN_W9DX_HOST_ALLOCATION_CHILD";
        const MARKER: &str = "w9dx: the run continued past a refused allocation";
        const REQUESTED: usize = 8 << 30;
        if std::env::var_os(CHILD).is_some() {
            super::install_host_allocation_failure_hook();
            let done = super::frontier_guarded(7, true, std::time::Instant::now(), || {
                let block = std::hint::black_box(vec![0_u8; std::hint::black_box(REQUESTED)]);
                // Reached only if the limit did not hold: an accepted row fails the
                // assertions below.
                super::FrontierDone {
                    index: 7,
                    host_memory_refusal: false,
                    verdict: super::OleanModuleVerdict::Accepted {
                        declarations: block.len(),
                    },
                    accepted: None,
                    engine: None,
                    elapsed: std::time::Duration::ZERO,
                    retained: None,
                    memory: super::OleanFrontierMemoryAttribution::default(),
                    policy_summary: super::CheckerPolicySummary::empty(
                        super::VerificationPolicy::Release,
                    ),
                }
            });
            assert_eq!(done.index, 7);
            assert!(done.accepted.is_none() && done.engine.is_none());
            assert!(
                matches!(
                    &done.verdict,
                    super::OleanModuleVerdict::Inconclusive(fln_core::outcome::Inconclusive {
                        cause: fln_core::outcome::InconclusiveCause::DependencyUnavailable { what },
                        ..
                    }) if what.text() == format!(
                        "host memory: the host refused an allocation of {REQUESTED} bytes"
                    )
                ),
                "the module's row must be a typed non-answer, got {:?}",
                done.verdict
            );
            assert!(
                matches!(
                    done.retained,
                    Some(super::FrontierRetained::Failed(
                        OleanCheckError::HostMemory {
                            requested: REQUESTED
                        }
                    ))
                ),
                "a retained job keeps the typed error"
            );
            let after = std::hint::black_box(vec![1_u8; 1 << 20]);
            assert_eq!(after.len(), 1 << 20);
            println!("{MARKER}");
            return;
        }
        let test = "tests::a_refused_host_allocation_in_a_module_check_is_that_module_s_non_answer";
        let binary = std::env::current_exe().expect("the test binary's path");
        // util-linux `prlimit` sets the child's address-space limit and execs it;
        // no shell is involved.
        let output = std::process::Command::new("prlimit")
            .arg(format!("--as={}", 4_u64 << 30))
            .arg("--")
            .arg(&binary)
            .args(["--exact", test, "--nocapture", "--test-threads", "1"])
            .env(CHILD, "1")
            .output()
            .expect("run the test binary under prlimit's address-space limit");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success() && stdout.contains(MARKER),
            "the limited child did not survive its refused allocation: {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            output.status
        );
        assert!(
            stderr.contains(&format!("memory allocation of {REQUESTED} bytes failed")),
            "the hook names the refused request on stderr:\n{stderr}"
        );
    }

    /// FL-INV-07: a frontier row whose council had no answer, or which ran past a
    /// structural limit, is a non-answer. Only a disagreement or a kernel
    /// rejection is a failure.
    #[test]
    fn frontier_rows_type_non_answers_as_inconclusive_and_refusals_as_failed() {
        use fln_core::outcome::{Inconclusive, InconclusiveCause};

        let no_answer = super::frontier_error_verdict(OleanCheckError::Admission(
            EngineAdmissionError::BatchDeclaration {
                index: 3,
                error: Box::new(EngineAdmissionError::CouncilNoAnswer {
                    summary: "checker: budget exhausted".to_owned(),
                }),
            },
        ));
        assert!(
            matches!(
                &no_answer,
                super::OleanModuleVerdict::Inconclusive(Inconclusive {
                    cause: InconclusiveCause::DependencyUnavailable { what },
                    ..
                }) if what.text().contains("checker: budget exhausted")
            ),
            "a nested council non-answer must be inconclusive, got {no_answer:?}"
        );

        for error in [
            OleanCheckError::DependencyPresentationLimit {
                observed: 101,
                limit: 100,
            },
            OleanCheckError::DeclarationLimit {
                observed: 7,
                limit: 6,
            },
        ] {
            let verdict = super::frontier_error_verdict(error);
            assert!(
                matches!(
                    &verdict,
                    super::OleanModuleVerdict::Inconclusive(Inconclusive {
                        cause: InconclusiveCause::ResourceExhausted { usage },
                        ..
                    }) if usage.is_genuine_exhaustion()
                ),
                "a structural limit must be a genuine exhaustion, got {verdict:?}"
            );
        }

        for error in [
            OleanCheckError::HostMemory { requested: 8 << 30 },
            OleanCheckError::AllocationFailure {
                resource: "olean frontier rows",
                requested: 3,
            },
            OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                index: 2,
                error: Box::new(EngineAdmissionError::AllocationFailure {
                    resource: "admission batch",
                    requested: 5,
                }),
            }),
        ] {
            let verdict = super::frontier_error_verdict(error);
            assert!(
                matches!(
                    &verdict,
                    super::OleanModuleVerdict::Inconclusive(Inconclusive {
                        cause: InconclusiveCause::DependencyUnavailable { what },
                        ..
                    }) if what.text().starts_with("host memory: ")
                ),
                "a refused allocation is a non-answer, never a refusal, got {verdict:?}"
            );
        }

        for error in [
            OleanCheckError::Admission(EngineAdmissionError::CouncilHalted {
                summary: "checker disagreed".to_owned(),
            }),
            OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                index: 0,
                error: Box::new(EngineAdmissionError::KernelRejected {
                    class: RejectClass::LooseBVar,
                    message: "loose bound variable".to_owned(),
                }),
            }),
        ] {
            let verdict = super::frontier_error_verdict(error);
            assert!(
                matches!(verdict, super::OleanModuleVerdict::Failed(_)),
                "a disagreement or rejection must stay a failure, got {verdict:?}"
            );
        }

        for error in [
            OleanCheckError::InternalInvariant {
                detail: "frontier module was visited twice",
            },
            OleanCheckError::Admission(EngineAdmissionError::BatchDeclaration {
                index: 1,
                error: Box::new(EngineAdmissionError::CheckerBridge {
                    detail: "the checker council agreed without an admission record".to_owned(),
                }),
            }),
        ] {
            let verdict = super::frontier_error_verdict(error);
            assert!(
                matches!(verdict, super::OleanModuleVerdict::InternalFault(_)),
                "our own accounting failing is an internal fault, got {verdict:?}"
            );
        }
    }

    /// fln-s97y's residue: a decode stop against an explicit allowance is a typed
    /// resource exhaustion carrying that allowance, a host refusal is a host-memory
    /// non-answer, and malformed input still fails. A stop whose numbers do not show an
    /// overrun is not promoted to an exhaustion it cannot demonstrate.
    #[test]
    fn frontier_rows_type_decode_budget_stops_with_their_allowance() {
        use fln_core::diag::{ResourceReason, StructuralUnit};
        use fln_core::outcome::{Inconclusive, InconclusiveCause};

        let module = Name::from_components(["Planted"]);
        let in_module = |error: OleanDecodeError| OleanCheckError::ModuleDecode {
            module: module.clone(),
            error,
        };
        let budget_cases = [
            (
                OleanCheckError::Decode(OleanDecodeError::Declaration(
                    OleanDeclarationError::Budget {
                        visited: 6,
                        budget: 5,
                    },
                )),
                StructuralUnit::ProducedNodes,
                5,
                6,
            ),
            (
                in_module(OleanDecodeError::Region(
                    OleanRegionError::BudgetExhausted {
                        visited: 11,
                        budget: 10,
                    },
                )),
                StructuralUnit::ProducedNodes,
                10,
                11,
            ),
            (
                in_module(OleanDecodeError::CompanionRegion {
                    part: super::OleanCompanionPart::Server,
                    error: OleanRegionError::PayloadBudgetExhausted {
                        required: 300,
                        budget: 256,
                    },
                }),
                StructuralUnit::InputBytes,
                256,
                300,
            ),
            (
                in_module(OleanDecodeError::CompanionDeclaration {
                    part: super::OleanCompanionPart::Private,
                    error: OleanDeclarationError::Budget {
                        visited: 9,
                        budget: 8,
                    },
                }),
                StructuralUnit::ProducedNodes,
                8,
                9,
            ),
            (
                in_module(OleanDecodeError::ArtifactTooLarge {
                    bytes: 2048,
                    limit: 1024,
                }),
                StructuralUnit::InputBytes,
                1024,
                2048,
            ),
            (
                in_module(OleanDecodeError::Declaration(
                    OleanDeclarationError::ChainTooLarge {
                        bytes: 4096,
                        limit: 4000,
                    },
                )),
                StructuralUnit::InputBytes,
                4000,
                4096,
            ),
        ];
        for (error, unit, allowed, observed) in budget_cases {
            let verdict = super::frontier_error_verdict(error);
            match &verdict {
                super::OleanModuleVerdict::Inconclusive(Inconclusive {
                    cause: InconclusiveCause::ResourceExhausted { usage },
                    ..
                }) => {
                    assert_eq!(usage.reason, ResourceReason::StructuralBudget { unit });
                    assert_eq!((usage.allowed, usage.observed), (allowed, observed));
                    assert!(usage.is_genuine_exhaustion());
                }
                other => panic!("a decode budget stop must carry its allowance, got {other:?}"),
            }
        }

        let refused = super::frontier_error_verdict(in_module(OleanDecodeError::Declaration(
            OleanDeclarationError::AllocationRefused { requested: 7 },
        )));
        assert!(
            matches!(
                &refused,
                super::OleanModuleVerdict::Inconclusive(Inconclusive {
                    cause: InconclusiveCause::DependencyUnavailable { what },
                    ..
                }) if what.text().starts_with("host memory: ")
            ),
            "a refused decode reservation is a host non-answer, got {refused:?}"
        );

        for error in [
            in_module(OleanDecodeError::Region(OleanRegionError::BadMagic)),
            in_module(OleanDecodeError::Declaration(
                OleanDeclarationError::Shape {
                    offset: 64,
                    what: "planted shape",
                },
            )),
            OleanCheckError::Decode(OleanDecodeError::UnexpectedCompanionParts),
            // Numbers that do not show an overrun: never promoted to an exhaustion.
            in_module(OleanDecodeError::ArtifactTooLarge {
                bytes: 1024,
                limit: 1024,
            }),
            in_module(OleanDecodeError::Declaration(
                OleanDeclarationError::Budget {
                    visited: 5,
                    budget: 5,
                },
            )),
        ] {
            let verdict = super::frontier_error_verdict(error);
            assert!(
                matches!(verdict, super::OleanModuleVerdict::Failed(_)),
                "malformed input, or a stop that cannot show its overrun, stays failed, got {verdict:?}"
            );
        }
    }

    /// The real frontier over a real artifact whose mutual definitions name a member
    /// list the planner cannot rebuild: the row is an `Unsupported` non-answer naming
    /// the declaration, and the well-formed control is accepted.
    #[test]
    fn a_planted_unbuildable_mutual_envelope_is_an_unsupported_frontier_row() {
        use fln_core::outcome::{Inconclusive, InconclusiveCause};

        let engine = Engine::from_environment(Environment::new());
        let module = Name::from_components(["Planted"]);
        let row = |constants: &[ConstantInfo]| {
            let bytes = standalone_olean(constants);
            let inputs = [OleanModuleInput {
                name: &module,
                artifact: &bytes,
                server_artifact: None,
                private_artifact: None,
            }];
            let frontier = engine
                .check_olean_frontier(
                    &inputs,
                    &KVMap::new(),
                    OleanCheckLimits::new(bytes.len(), test_budget()),
                )
                .expect("a one-module set is a frontier, not a whole-set refusal");
            assert_eq!(frontier.rows.len(), 1);
            frontier.rows.into_iter().next().expect("one row").verdict
        };
        let mut mismatched = mutual_olean_declarations();
        let ConstantInfo::Defn(right) = &mut mismatched[0] else {
            panic!("the fixture's first row is the right mutual definition")
        };
        right.all.reverse();
        match row(&mismatched) {
            super::OleanModuleVerdict::Inconclusive(Inconclusive {
                cause: InconclusiveCause::Unsupported { construct },
                ..
            }) => assert!(
                construct.text().contains("Fixture.mutualRight"),
                "the row names the declaration: {construct:?}"
            ),
            other => panic!("an unbuildable envelope is not a failed module, got {other:?}"),
        }
        let control = row(&mutual_olean_declarations());
        assert!(
            matches!(control, super::OleanModuleVerdict::Accepted { .. }),
            "the well-formed mutual block is accepted, got {control:?}"
        );
    }
}
