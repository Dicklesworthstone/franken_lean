//! Execute an explicitly selected closure of Reference-produced library/user IR
//! on Golem (D-24). Toolchain API bodies are never interpreted.
//!
//! The input remains untrusted: selection, IR validation, FIR validation and
//! FLBC's independent ownership pass all precede execution. The supported
//! slice includes calls, closures, acyclic join points, immutable constructors,
//! packed scalar fields and checked native reference-cell operations.
//! Reference cells retain State effects. An explicit bounded output capability
//! can additionally capture native stdout/stderr; other host I/O and runtime-global
//! effects remain refused. Equivalent object updates use fresh construction.
//! Other mutation, reset/reuse and observable reference counts are refused.
//! Its RC annotations are replaced by Golem's checked managed ownership, not
//! executed as additional retains/releases on already managed values.
//!
//! Explicit capabilities initialize either the selected named-global closure
//! or every initialization journal in the supplied module order, once per
//! execution. Neither admits kernel declarations nor replaces the sovereign
//! compiler. Every linked interpreted function retains Reference provenance
//! in the compiled object and its execution report.

use fln_comp::{fir, flbc};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_hash::ir_graph::{GraphArchiveLimits, GraphClass};
pub use fln_olean::ir::IrNat;
use fln_olean::ir::{IrBody, IrDecl, IrModule, IrStmt, IrTerminal, IrType};
use fln_olean::ir_archive::CensusPartition;
pub use fln_olean::ir_archive::parse_name_key;
use fln_olean::ir_types::{IrTypeValidationError, validate_ir_types};
use fln_olean::ir_validate::IrValidationLimits;
use fln_vm::extern_row::{self, Ownership};
use fln_vm::extern_table_generated::{EXTERN_ROWS, GeneratedExternRow};
use fln_vm::interpreter::{CancellationProbe, ExecutionLimits, VmExit};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use native_effects::StreamCapabilities;

mod boxed_library;
mod captured_output;
mod constructor_updates;
mod globals;
mod lower;
pub mod modules;
mod native_effects;
mod native_signature;
mod operands;
mod sha256;

/// Live pin tests compile a pair of regions. The body can point back into
/// its sibling signature even for a module that exports no user signatures.
/// Require the companion at the exact generated path. Standalone fixtures
/// continue to exercise the single-region reader.
#[cfg(test)]
pub(crate) fn decode_test_ir(
    path: &std::path::Path,
    artifact: &[u8],
    max_bytes: usize,
) -> Result<IrModule, crate::IrArtifactError> {
    assert_eq!(path.extension().and_then(|s| s.to_str()), Some("ir"));
    let companion = path.with_extension("ir.sig");
    let sig = std::fs::read(&companion)
        .unwrap_or_else(|error| panic!("read pinned {}: {error}", companion.display()));
    assert!(artifact.len().saturating_add(sig.len()) <= max_bytes);
    decode_ir_artifact_with_sig(artifact, Some(&sig), max_bytes)
}

/// Decode the compiled declarations stored in one `.ir` file of the pinned
/// Reference epoch, optionally chained against its `.ir.sig` companion region.
///
/// `max_bytes` is the caller's byte allowance for the artifact; the capture
/// allowance scales by 64x to match [`crate::decode_ir_artifact`].
pub fn decode_ir_artifact_with_sig(
    artifact: &[u8],
    sig: Option<&[u8]>,
    max_bytes: usize,
) -> Result<IrModule, crate::IrArtifactError> {
    let capture = max_bytes.saturating_mul(64);
    let view = match sig {
        Some(sig) => fln_olean::region::OleanView::parse_with_dependencies(artifact, &[sig]),
        None => fln_olean::region::OleanView::parse(artifact),
    }
    .map_err(|error| crate::IrArtifactError::Container {
        phase: "container",
        error,
    })?;
    let blocks = view
        .extension_payloads(crate::OleanWalkBudget::default(), capture)
        .map_err(|error| crate::IrArtifactError::Container {
            phase: "entries",
            error,
        })?;
    fln_olean::ir::decode_ir(
        &blocks,
        crate::IrDecodeLimits {
            max_bytes: capture,
            ..crate::IrDecodeLimits::default()
        },
    )
    .map_err(crate::IrArtifactError::Decode)
}

/// A census whose complete bytes match the checked-in pinned publication.
/// Constructing the graph reader's annotation-only `CensusPartition` cannot
/// construct this execution policy.
#[derive(Debug)]
pub struct VerifiedPartition {
    partition: CensusPartition,
}

impl VerifiedPartition {
    #[cfg(test)]
    pub(crate) fn user_fixture() -> Self {
        Self {
            partition: CensusPartition::parse("constant_count\t0\n", GraphArchiveLimits::default())
                .expect("empty test-only user partition"),
        }
    }

    /// Authenticate all policy bytes when discovery has no declaration
    /// to classify. This check alone cannot produce an execution capability.
    pub fn verify_pinned_digest(text: &str) -> Result<(), IrExecutionError> {
        let limits = GraphArchiveLimits::default();
        if text.len() > limits.max_bytes {
            return Err(IrExecutionError::Limit("partition bytes"));
        }
        let envelope = include_str!("../../../contracts/EXTERN_BUILTIN_ENVIRONMENT.txt");
        let expected = envelope
            .lines()
            .find_map(|line| line.strip_prefix("builtin-partition-sha256\t"))
            .ok_or(IrExecutionError::PartitionDigest)?;
        if sha256::hex_digest(text.as_bytes()) != expected {
            return Err(IrExecutionError::PartitionDigest);
        }
        Ok(())
    }

    pub fn from_pinned_tsv(text: &str) -> Result<Self, IrExecutionError> {
        Self::verify_pinned_digest(text)?;
        let partition = CensusPartition::parse(text, GraphArchiveLimits::default())
            .map_err(|error| IrExecutionError::Partition(error.to_string()))?;
        Ok(Self { partition })
    }

    pub fn classify(&self, name: &Name) -> Option<GraphClass> {
        self.partition.get(name)
    }
}

/// Values supplied to the zero-argument bytecode entry wrapper. Functions in
/// different input modules share one linked code table and closure identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryArgument {
    Nat(IrNat),
    String(String),
    /// IEEE-754 binary64 bits, including signed zero and NaN payloads.
    FloatBits(u64),
    /// IEEE-754 binary32 bits, including signed zero and NaN payloads.
    Float32Bits(u32),
    Erased,
}

/// Explicit resource ceilings for selection, lowering and validation.
#[derive(Clone, Copy, Debug)]
pub struct IrExecutionLimits {
    pub ir: IrValidationLimits,
    pub fir: fir::ValidationLimits,
    pub ownership: flbc::OwnershipLimits,
}

impl Default for IrExecutionLimits {
    fn default() -> Self {
        Self {
            ir: IrValidationLimits {
                max_declarations: 1 << 20,
                max_work: 8_000_000,
                max_depth: 128,
                one_based_variables: false,
            },
            fir: fir::ValidationLimits::default(),
            ownership: flbc::OwnershipLimits::default(),
        }
    }
}

/// Explicit preparation capabilities for one isolated imported execution.
#[derive(Clone, Copy, Debug, Default)]
pub struct IrExecutionOptions {
    pub limits: IrExecutionLimits,
    pub capture_output_bytes: Option<usize>,
    /// Initialize only the named globals needed by the selected entry and
    /// their initializer dependencies. This is not whole-module startup:
    /// named globals are refused if any supplied module has standalone actions,
    /// as are phase-sensitive runtime services in selected code. Unselected
    /// named initializers are not run, including any effects they might perform.
    pub initialize_globals: bool,
    /// Replay all named initializers and standalone actions in the supplied
    /// modules, preserving module and journal order. Imports must precede their
    /// consumers. Every action is authorized and validated before any executes;
    /// an initializer reading a later global is refused. Host effects still
    /// require their separate capabilities. This includes named initialization.
    pub initialize_modules: bool,
}

#[derive(Debug)]
pub enum IrExecutionError {
    PartitionDigest,
    Partition(String),
    DuplicateDeclaration(Name),
    MissingDeclaration(Name),
    ToolchainApi(Name),
    Unclassified(Name),
    UserOverridesCensus(Name),
    UnknownUser(Name),
    InitializerContract {
        declaration: Name,
        detail: &'static str,
    },
    Unsupported {
        declaration: Name,
        form: &'static str,
    },
    NativeContract {
        declaration: Name,
        detail: String,
    },
    EntryArity {
        expected: usize,
        actual: usize,
    },
    Limit(&'static str),
    IrValidation(IrTypeValidationError),
    FirValidation(fir::ValidationError),
    Lowering(fir::LoweringError),
}

impl fmt::Display for IrExecutionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PartitionDigest => {
                f.write_str("IR execution requires the exact pinned census partition")
            }
            Self::Partition(detail) => write!(f, "IR execution census: {detail}"),
            Self::DuplicateDeclaration(name) => write!(
                f,
                "IR execution: duplicate declaration {}",
                name.to_display_string()
            ),
            Self::MissingDeclaration(name) => write!(
                f,
                "IR execution: missing declaration {}",
                name.to_display_string()
            ),
            Self::ToolchainApi(name) => write!(
                f,
                "IR execution refuses toolchain API body {}; a native implementation is required",
                name.to_display_string()
            ),
            Self::Unclassified(name) => write!(
                f,
                "IR execution refuses unclassified declaration {}",
                name.to_display_string()
            ),
            Self::UserOverridesCensus(name) => write!(
                f,
                "IR user classification cannot override the census for {}",
                name.to_display_string()
            ),
            Self::UnknownUser(name) => write!(
                f,
                "IR user declaration {} is absent from the supplied modules",
                name.to_display_string()
            ),
            Self::InitializerContract {
                declaration,
                detail,
            } => write!(
                f,
                "IR initializer for {}: {detail}",
                declaration.to_display_string()
            ),
            Self::Unsupported { declaration, form } => write!(
                f,
                "IR execution: {}: unsupported {form}",
                declaration.to_display_string()
            ),
            Self::NativeContract {
                declaration,
                detail,
            } => write!(
                f,
                "IR native contract for {}: {detail}",
                declaration.to_display_string()
            ),
            Self::EntryArity { expected, actual } => write!(
                f,
                "IR entry expects {expected} arguments, received {actual}"
            ),
            Self::Limit(resource) => write!(f, "IR execution preparation exhausted {resource}"),
            Self::IrValidation(error) => write!(f, "{error}"),
            Self::FirValidation(error) => write!(f, "{error}"),
            Self::Lowering(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for IrExecutionError {}

impl IrExecutionError {
    /// Resource stops remain inconclusive at every validation layer.
    pub fn is_resource(&self) -> bool {
        match self {
            Self::Limit(_) => true,
            Self::IrValidation(error) => error.is_resource(),
            Self::FirValidation(error) => error.is_resource_exhaustion(),
            Self::Lowering(error) => error.is_resource_exhaustion(),
            _ => false,
        }
    }
}

/// Provenance is attached to each linked interpreted function. This is the
/// conservative linked set, not a claim that every function ran on every branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceFunction {
    pub name: Name,
    pub function: flbc::FunctionId,
}

impl ReferenceFunction {
    pub const fn producer(&self) -> &'static str {
        "reference"
    }
}

#[derive(Debug, Clone, Copy)]
enum ScalarResult {
    Float(crate::FloatWidth),
    UInt64,
    USize,
}

#[derive(Debug)]
pub struct CompiledIr {
    program: flbc::OwnershipProgram,
    reference_functions: Vec<ReferenceFunction>,
    native_externs: Vec<String>,
    output_byte_limit: Option<usize>,
    stdin: Option<Box<[u8]>>,
    initialization: Option<globals::InitializationPlan>,
    scalar_result: Option<ScalarResult>,
    callable_entry: Option<(flbc::FunctionId, usize)>,
}

/// A selected Reference function that accepts caller-supplied ABI values.
///
/// Its canonical program has an ordinary zero-argument entry that returns the
/// selected closure. Calling it never substitutes placeholder data for the
/// actual arguments. With explicit initialization, that closure creates fresh
/// global storage before entering user code. The same selection, native-effect
/// policy, IR validation, and independent bytecode ownership check apply as
/// for [`compile`].
#[derive(Debug)]
pub struct CompiledCallableIr {
    compiled: CompiledIr,
    entry: flbc::FunctionId,
    arity: usize,
}

impl CompiledCallableIr {
    pub const fn arity(&self) -> usize {
        self.arity
    }

    /// The validated callable entry, including its initializer wrapper when
    /// one was requested. It differs from the zero-argument bootstrap entry.
    pub const fn entry_function(&self) -> flbc::FunctionId {
        self.entry
    }

    pub fn program(&self) -> &flbc::ValidatedProgram {
        self.compiled.program.program()
    }

    pub fn reference_functions(&self) -> &[ReferenceFunction] {
        self.compiled.reference_functions()
    }

    pub fn native_externs(&self) -> &[String] {
        self.compiled.native_externs()
    }

    /// Arguments transfer owned handles into a fresh invocation. Malformed
    /// values remain runtime refusals; they acquire no declaration authority.
    pub fn execute(
        &self,
        arguments: Vec<fln_rt::obj::Obj>,
        limits: ExecutionLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> IrExecution {
        let (outcome, captured_output) = match self.compiled.output_byte_limit {
            Some(max_bytes) => {
                let (outcome, output) = captured_output::execute_function(
                    self.program(),
                    self.entry,
                    arguments,
                    limits,
                    cancellation,
                    max_bytes,
                );
                (outcome, Some(output))
            }
            None => (
                fln_vm::interpreter::execute_function(
                    self.program(),
                    self.entry,
                    arguments,
                    limits,
                    cancellation,
                ),
                None,
            ),
        };
        self.compiled.finish_execution(outcome, captured_output)
    }
}

/// The original IO-result object returned by a failed initializer. A malformed
/// result is retained too; neither kind is exposed as a successful entry value.
pub struct IrInitializationFailure {
    pub declaration: Name,
    pub initializer: Name,
    pub result: fln_rt::obj::Obj,
    pub malformed: bool,
}

impl fmt::Debug for IrInitializationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IrInitializationFailure")
            .field("declaration", &self.declaration)
            .field("initializer", &self.initializer)
            .field(
                "result_kind",
                &fln_vm::interpreter::value_kind(&self.result),
            )
            .field("malformed", &self.malformed)
            .finish()
    }
}

/// The ordered bytes emitted into one isolated execution capture.
///
/// Native stdout and runtime diagnostics share this bound. On an inconclusive
/// execution the accepted prefix is retained for inspection, never as a
/// successful result or a claim that later writes occurred.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrCapturedOutput {
    pub bytes: Vec<u8>,
    pub max_bytes: usize,
}

/// The execution result and the producer identities of its linked code.
#[derive(Debug)]
pub struct IrExecution {
    pub outcome: Outcome<VmExit>,
    pub reference_functions: Vec<ReferenceFunction>,
    pub native_externs: Vec<String>,
    pub captured_output: Option<IrCapturedOutput>,
    pub initialization_failure: Option<IrInitializationFailure>,
}

impl CompiledIr {
    /// Read raw scalar bits only when the selected IR entry or reviewed native
    /// signature declares a floating-point result. Generic boxes stay opaque.
    pub fn closed_float_value(
        &self,
        exit: &VmExit,
    ) -> Result<Option<crate::ClosedFloatValue>, crate::ClosedVmValueError> {
        match self.scalar_result {
            Some(ScalarResult::Float(width)) => width.project(exit).map(Some),
            _ => Ok(None),
        }
    }

    /// Project the raw unsigned word only for an entry whose IR result or
    /// reviewed native signature declares this carrier. An ordinary constructor
    /// can have exactly the same layout and must remain opaque.
    pub fn closed_word_value(
        &self,
        exit: &VmExit,
    ) -> Result<Option<u64>, crate::ClosedVmValueError> {
        let source_type = match self.scalar_result {
            Some(ScalarResult::UInt64) => "UInt64",
            Some(ScalarResult::USize) => "USize",
            _ => return Ok(None),
        };
        let VmExit::Returned(returned) = exit else {
            return Err(crate::ClosedVmValueError::NonReturningExit);
        };
        let value = &returned.value;
        let error = crate::ClosedVmValueError::InvalidWordRepresentation { source_type };
        if value.is_scalar() || value.header().tag != 0 || value.header().other != 0 {
            return Err(error);
        }
        let word = value.try_ctor_scalar_u64(0).ok_or(error)?;
        if matches!(self.scalar_result, Some(ScalarResult::USize)) && usize::try_from(word).is_err()
        {
            return Err(crate::ClosedVmValueError::InvalidWordRepresentation { source_type });
        }
        Ok(Some(word))
    }

    pub fn reference_functions(&self) -> &[ReferenceFunction] {
        &self.reference_functions
    }

    pub fn native_externs(&self) -> &[String] {
        &self.native_externs
    }

    pub const fn output_byte_limit(&self) -> Option<usize> {
        self.output_byte_limit
    }

    pub fn execute(
        &self,
        limits: ExecutionLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> IrExecution {
        let (outcome, captured_output) = match (self.output_byte_limit, self.stdin.as_deref()) {
            (Some(_), _) | (_, Some(_)) => {
                let (outcome, output) = captured_output::execute(
                    self.program.program(),
                    limits,
                    cancellation,
                    self.output_byte_limit.unwrap_or(0),
                    self.stdin.as_deref(),
                );
                (outcome, self.output_byte_limit.map(|_| output))
            }
            (None, None) => (
                fln_vm::interpreter::execute(self.program.program(), limits, cancellation),
                None,
            ),
        };
        self.finish_execution(outcome, captured_output)
    }

    fn finish_execution(
        &self,
        outcome: Outcome<VmExit>,
        captured_output: Option<IrCapturedOutput>,
    ) -> IrExecution {
        let (outcome, initialization_failure) = match &self.initialization {
            Some(plan) => globals::finish(outcome, plan),
            None => (outcome, None),
        };
        IrExecution {
            outcome,
            reference_functions: self.reference_functions.clone(),
            native_externs: self.native_externs.clone(),
            captured_output,
            initialization_failure,
        }
    }
}

pub(super) fn unsupported(name: &Name, form: &'static str) -> IrExecutionError {
    IrExecutionError::Unsupported {
        declaration: name.clone(),
        form,
    }
}

fn native_row(name: &Name) -> Option<&'static GeneratedExternRow> {
    // Compare the structural Name, not its ambiguous dotted pretty printer.
    EXTERN_ROWS
        .iter()
        .find(|row| Name::from_components(row.name.split('.')) == *name)
}

// Compiler wrappers share the native owner's namespace even when no boxed
// implementation is registered. Reserving a name never authorizes a call.
fn reserved_native_name(name: &Name) -> bool {
    native_row(name).is_some()
        || native_signature::boxed_row(name).is_some()
        || fln_vm::macro_native::row_for_name(name).is_some()
        || (matches!(name.leaf_view(), fln_core::name::LeafView::Str("_boxed"))
            && fln_vm::macro_native::row_for_name(&name.parent()).is_some())
}

fn classified_ancestor(partition: &VerifiedPartition, name: &Name) -> Option<GraphClass> {
    let mut current = name.clone();
    loop {
        if let Some(class) = partition.classify(&current) {
            return Some(class);
        }
        let parent = current.parent();
        if parent == current {
            return None;
        }
        current = parent;
    }
}

fn authorize(
    partition: &VerifiedPartition,
    users: &BTreeSet<Name>,
    name: &Name,
) -> Result<(), IrExecutionError> {
    match partition.classify(name) {
        Some(GraphClass::ToolchainApi) => Err(IrExecutionError::ToolchainApi(name.clone())),
        Some(GraphClass::LibraryCode | GraphClass::Data) => Ok(()),
        _ if classified_ancestor(partition, name) == Some(GraphClass::ToolchainApi) => {
            Err(IrExecutionError::ToolchainApi(name.clone()))
        }
        None if users.contains(name) => Ok(()),
        _ => Err(IrExecutionError::Unclassified(name.clone())),
    }
}

fn is_closed_value(name: &Name) -> bool {
    matches!(name.leaf_view(), fln_core::name::LeafView::Str(component)
        if component.strip_prefix("_closed_").is_some_and(|index|
            !index.is_empty()
                && (index == "0" || !index.starts_with('0'))
                && index.bytes().all(|byte| byte.is_ascii_digit())))
}

// With every source argument erased the pin can retain one inert Void
// parameter. The census owner then returns a persistent closed value which
// calls the reduced worker with an erased token. Verify both forwarding edges
// before admitting this helper to the ordinary validation queue.
fn forwards_through_closed_value(
    partition: &VerifiedPartition,
    declarations: &BTreeMap<Name, &IrDecl>,
    worker: &Name,
    owner_body: &IrBody,
    result: &IrType,
) -> bool {
    use fln_olean::ir::{IrArg, IrExpr};
    let [
        IrStmt::VDecl {
            x,
            ty,
            expr:
                IrExpr::Fap {
                    function: closed,
                    args,
                },
        },
        IrStmt::Inc {
            x: retained,
            n: 1,
            checked: false,
            persistent: true,
        },
    ] = owner_body.stmts.as_slice()
    else {
        return false;
    };
    if ty != result
        || x != retained
        || !args.is_empty()
        || owner_body.terminal.as_ref() != &IrTerminal::Ret(IrArg::Var(*x))
        || !is_closed_value(closed)
        || closed.parent() != worker.parent()
        || partition.classify(closed).is_some()
        || reserved_native_name(closed)
    {
        return false;
    }
    let Some(IrDecl::Function {
        params,
        result: output,
        body,
        sorry_dep: None,
        ..
    }) = declarations.get(closed)
    else {
        return false;
    };
    params.is_empty()
        && output == result
        && matches!(body.stmts.as_slice(),
        [IrStmt::VDecl { x, ty, expr: IrExpr::Fap { function, args } }]
            if ty == result && function == worker && args.as_slice() == [IrArg::Erased]
                && body.terminal.as_ref() == &IrTerminal::Ret(IrArg::Var(*x)))
}

// Compiler-generated helpers have no census rows of their own. Require a
// verified forwarding relation to an exact library-code owner and select it
// too, so both declarations receive ordinary structural and type validation.
fn library_forwarding_origin(
    partition: &VerifiedPartition,
    declarations: &BTreeMap<Name, &IrDecl>,
    name: &Name,
    limits: IrExecutionLimits,
) -> Option<Name> {
    use fln_core::name::LeafView;
    use fln_olean::ir::{IrArg, IrExpr};
    let origin = name.parent();
    let reduced = Name::str(origin.clone(), "_redArg") == *name;
    let boxed = Name::str(origin.clone(), "_boxed") == *name;
    let closed = is_closed_value(name);
    // A boxed reduced-arity helper has two forwarding edges. The callee
    // returned here is still the immediate _redArg function: selecting it
    // must independently verify the census owner's erased-parameter call.
    let census_owner = if (boxed || closed)
        && matches!(origin.leaf_view(), LeafView::Str("_redArg"))
        && partition.classify(&origin).is_none()
    {
        origin.parent()
    } else {
        origin.clone()
    };
    if !(reduced || closed || boxed)
        || partition.classify(&census_owner) != Some(GraphClass::LibraryCode)
        || reserved_native_name(&origin)
        || (census_owner != origin && reserved_native_name(&census_owner))
    {
        return None;
    }
    let IrDecl::Function {
        params,
        result,
        body: helper_body,
        sorry_dep: None,
        ..
    } = *declarations.get(name)?
    else {
        return None;
    };
    // A nested closed value can be returned directly by the classified
    // owner. Its intermediate namespace alone conveys no authority.
    let forwarder = if closed { &census_owner } else { &origin };
    let IrDecl::Function {
        params: original,
        result: original_result,
        body,
        sorry_dep: None,
        ..
    } = *declarations.get(forwarder)?
    else {
        return None;
    };
    if boxed {
        return boxed_library::matches(
            params,
            result,
            helper_body,
            &origin,
            original,
            original_result,
            limits,
        )
        .then_some(origin);
    }
    if reduced && matches!(params.as_slice(), [p] if p.ty == IrType::Void && !p.borrow) {
        return (!original.is_empty()
            && original.len() as u64 <= limits.ir.max_work
            && original.iter().all(|p| p.ty == IrType::Erased && !p.borrow)
            && *result == IrType::Object
            && result == original_result
            && forwards_through_closed_value(partition, declarations, name, body, result))
        .then_some(origin);
    }
    if original.len() as u64 > limits.ir.max_work
        || params.len() > original.len()
        || (reduced && params.len() == original.len())
        || (closed && !params.is_empty())
        || check_type(name, result).is_err()
        || check_type(&origin, original_result).is_err()
        || result != original_result
    {
        return None;
    }
    let erased = original.len() - params.len();
    if original[..erased]
        .iter()
        .any(|p| p.ty != IrType::Erased || p.borrow)
        || !original[erased..].iter().zip(params).all(|(a, b)| {
            check_type(&origin, &a.ty).is_ok()
                && check_type(name, &b.ty).is_ok()
                && a.ty == b.ty
                && a.borrow == b.borrow
        })
    {
        return None;
    }
    let (call, retained) = match body.stmts.as_slice() {
        [call] if reduced => (call, None),
        [
            call,
            IrStmt::Inc {
                x,
                n: 1,
                checked: false,
                persistent: true,
            },
        ] if closed => (call, Some(*x)),
        _ => return None,
    };
    let IrStmt::VDecl {
        x,
        ty,
        expr: IrExpr::Fap { function, args },
    } = call
    else {
        return None;
    };
    if check_type(&origin, ty).is_err()
        || ty != result
        || function != name
        || retained.is_some_and(|retained| retained != *x)
        || args.len() != params.len()
        || !args
            .iter()
            .zip(&original[erased..])
            .all(|(arg, p)| *arg == IrArg::Var(p.x))
        || body.terminal.as_ref() != &IrTerminal::Ret(IrArg::Var(*x))
    {
        return None;
    }
    Some(forwarder.clone())
}

/// Compile only the statically reachable closure rooted at `entry`.
///
/// The partition is cryptographically pinned; `user_declarations` names actual
/// user code in the supplied modules and cannot reclassify a census name or a
/// compiler-generated descendant of one. Unknown imported library names remain
/// a refusal. Native census rows always select native implementations, even if
/// an input module also contains a body with that name.
pub fn compile(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    limits: IrExecutionLimits,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_options(
        modules,
        entry,
        arguments,
        partition,
        user_declarations,
        IrExecutionOptions {
            limits,
            ..IrExecutionOptions::default()
        },
    )
}

/// Compile with an explicit, per-execution native output capture allowance.
///
/// This admits the exact native `IO.getStdout`/`IO.getStderr` getters, recoverable
/// `panicCore` and strict `dbgTrace`, including their first-class boxed forms,
/// in addition to the effects allowed by [`compile`]. Diagnostic calls retain
/// their output effects even when their return values are unused.
/// Both streams append to one ordered, bounded sink. Native putStr callbacks
/// require the capture
/// and return the compiled Reference IO-result ABI. Stream reads, filesystem,
/// process, network, and initializer effects remain unavailable. The allowance
/// counts raw UTF-8 bytes, including NULs and newlines; a rejected write is not
/// partially appended. Every execution starts a fresh isolated sink.
pub fn compile_with_captured_output(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    limits: IrExecutionLimits,
    max_output_bytes: usize,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_options(
        modules,
        entry,
        arguments,
        partition,
        user_declarations,
        IrExecutionOptions {
            limits,
            capture_output_bytes: Some(max_output_bytes),
            initialize_globals: false,
            initialize_modules: false,
        },
    )
}

/// Compile a callable user/library function with object-valued parameters.
///
/// This is the metaprogram input door: Syntax and immutable context/state
/// objects may be supplied without serializing them as fake IR literals.
/// Unboxed numeric and erased-world parameters use the literal entry API;
/// this function deliberately accepts only Object/TObject parameters.
pub fn compile_callable(
    modules: &[IrModule],
    entry: &Name,
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    limits: IrExecutionLimits,
) -> Result<CompiledCallableIr, IrExecutionError> {
    compile_callable_with_options(
        modules,
        entry,
        partition,
        user_declarations,
        IrExecutionOptions {
            limits,
            ..IrExecutionOptions::default()
        },
    )
}

/// Compile an object-valued entry with explicit per-invocation capabilities.
///
/// Selected named globals initialize before the call, in the same VM run and
/// under the same cancellation, step, stack and output limits. Each invocation
/// owns fresh global storage and output; failed initialization never enters
/// user code. Whole-module startup and other effects remain unavailable.
pub fn compile_callable_with_options(
    modules: &[IrModule],
    entry: &Name,
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    options: IrExecutionOptions,
) -> Result<CompiledCallableIr, IrExecutionError> {
    let compiled = compile_with_policy(
        modules,
        entry,
        &[],
        partition,
        user_declarations,
        (options, None),
        true,
    )?;
    let (function, arity) = compiled
        .callable_entry
        .ok_or_else(|| unsupported(entry, "callable entry was not retained by lowering"))?;
    Ok(CompiledCallableIr {
        compiled,
        entry: function,
        arity,
    })
}

/// Compile a selected user/library closure with explicit initialization and
/// output capabilities. All code, including initializers, is authorized and
/// validated before any initializer can run.
pub fn compile_with_options(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    options: IrExecutionOptions,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_stdio(
        modules,
        entry,
        arguments,
        partition,
        user_declarations,
        options,
        None,
    )
}

/// Compile a selected entry with a UTF-8 transcript for its stdin stream.
pub fn compile_with_stdio(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    options: IrExecutionOptions,
    stdin: Option<&str>,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_stdin_bytes(
        modules,
        entry,
        arguments,
        partition,
        user_declarations,
        options,
        stdin.map(str::as_bytes),
    )
}

pub use fln_vm::interpreter::MAX_REFERENCE_STDIN_BYTES;

/// Compile with an optional byte transcript. Stream.read and Stream.getLine
/// advance one cursor per execution. A present empty transcript grants EOF.
/// Output authorization is independent and uses `options.capture_output_bytes`.
pub fn compile_with_stdin_bytes(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    options: IrExecutionOptions,
    stdin: Option<&[u8]>,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_policy(
        modules,
        entry,
        arguments,
        partition,
        user_declarations,
        (options, stdin),
        false,
    )
}

fn compile_with_policy(
    modules: &[IrModule],
    entry: &Name,
    arguments: &[EntryArgument],
    partition: &VerifiedPartition,
    user_declarations: &BTreeSet<Name>,
    (options, stdin): (IrExecutionOptions, Option<&[u8]>),
    callable: bool,
) -> Result<CompiledIr, IrExecutionError> {
    if stdin.is_some_and(|input| input.len() > fln_vm::interpreter::MAX_REFERENCE_STDIN_BYTES) {
        return Err(IrExecutionError::Limit("Reference stdin bytes"));
    }
    let IrExecutionOptions {
        limits,
        capture_output_bytes: output_byte_limit,
        initialize_globals,
        initialize_modules,
    } = options;
    let streams = StreamCapabilities {
        stdin: stdin.is_some(),
        output: output_byte_limit.is_some(),
    };
    let count = modules
        .iter()
        .try_fold(0usize, |n, m| {
            n.checked_add(m.decls.len())?
                .checked_add(m.initializers.len())
        })
        .ok_or(IrExecutionError::Limit("input declarations"))?;
    if count > limits.ir.max_declarations || user_declarations.len() > limits.ir.max_declarations {
        return Err(IrExecutionError::Limit("input declarations"));
    }
    if arguments.len() > limits.fir.max_operands {
        return Err(IrExecutionError::Limit("entry arguments"));
    }
    let literal_bytes = arguments
        .iter()
        .try_fold(0usize, |sum, argument| {
            let bytes = match argument {
                EntryArgument::Nat(IrNat::Big(limbs)) => limbs.len().checked_mul(8)?,
                EntryArgument::String(text) => text.len(),
                EntryArgument::FloatBits(_) => 8,
                EntryArgument::Float32Bits(_) => 4,
                _ => 0,
            };
            sum.checked_add(bytes)
        })
        .ok_or(IrExecutionError::Limit("entry literal bytes"))?;
    if literal_bytes > limits.fir.max_literal_bytes {
        return Err(IrExecutionError::Limit("entry literal bytes"));
    }
    let mut declarations = BTreeMap::new();
    for declaration in modules.iter().flat_map(|module| &module.decls) {
        if declarations
            .insert(declaration.name().clone(), declaration)
            .is_some()
        {
            return Err(IrExecutionError::DuplicateDeclaration(
                declaration.name().clone(),
            ));
        }
    }
    let initializer_index = globals::index(modules, limits)?;
    if initialize_modules {
        globals::validate_actions(&initializer_index, &declarations)?;
    }
    for name in user_declarations {
        if reserved_native_name(name) || classified_ancestor(partition, name).is_some() {
            return Err(IrExecutionError::UserOverridesCensus(name.clone()));
        }
        if !declarations.contains_key(name) {
            return Err(IrExecutionError::UnknownUser(name.clone()));
        }
    }
    let mut pending = BTreeSet::from([entry.clone()]);
    if initialize_modules {
        pending.extend(
            initializer_index
                .journal
                .iter()
                .map(|(name, _)| name.clone()),
        );
    }
    let mut selected = BTreeMap::new();
    let mut natives = BTreeMap::new();
    let mut work = 0u64;
    while let Some(name) = pending.pop_first() {
        if selected.contains_key(&name) || natives.contains_key(&name) {
            continue;
        }
        if selected.len().saturating_add(natives.len()) >= limits.fir.max_functions {
            return Err(IrExecutionError::Limit("selected functions"));
        }
        if let Some(row) = native_row(&name) {
            if initializer_index.named.contains_key(&name) {
                return Err(globals::contract(
                    &name,
                    "initializer cannot replace a native declaration",
                ));
            }
            let arity = match declarations.get(&name) {
                Some(IrDecl::Extern { params, result, .. }) => {
                    native_signature::validate_extern_signature(row, params, result)?;
                    params.len()
                }
                _ => native_signature::ir_arity(row)?,
            };
            natives.insert(name, Native::with_streams(row, arity, streams)?);
            continue;
        }
        if let Some(row) = native_signature::boxed_row(&name) {
            if initializer_index.named.contains_key(&name) {
                return Err(globals::contract(
                    &name,
                    "initializer cannot replace a native boxed wrapper",
                ));
            }
            let boxed = native_signature::BoxedNative::from_row(row)?
                .ok_or_else(|| unsupported(&name, "unreviewed native boxed wrapper"))?;
            if let Some(declaration) = declarations.get(&name) {
                boxed.validate_declaration(declaration)?;
            }
            // Select the canonical runtime primitive separately. The boxed
            // function forwards to it natively, with the original ownership
            // contract, and never executes a supplied Reference wrapper body.
            pending.insert(name.parent());
            natives.insert(name, Native::boxed(row, boxed, streams)?);
            continue;
        }
        if let Some(row) = fln_vm::macro_native::row_for_name(&name) {
            if initializer_index.named.contains_key(&name) {
                return Err(globals::contract(
                    &name,
                    "initializer cannot replace a native declaration",
                ));
            }
            natives.insert(name, Native::mirror(row));
            continue;
        }
        if let Err(error) = authorize(partition, user_declarations, &name) {
            if matches!(error, IrExecutionError::Unclassified(_))
                && let Some(origin) =
                    library_forwarding_origin(partition, &declarations, &name, limits)
            {
                pending.insert(origin);
            } else {
                return Err(error);
            }
        }
        let declaration = declarations
            .get(&name)
            .ok_or_else(|| IrExecutionError::MissingDeclaration(name.clone()))?;
        let IrDecl::Function {
            body,
            params,
            result,
            sorry_dep,
            ..
        } = declaration
        else {
            return Err(unsupported(&name, "extern absent from the native census"));
        };
        if sorry_dep.is_some() {
            return Err(unsupported(&name, "sorry-dependent executable"));
        }
        // Placeholder global bodies are replaced below, but they must still
        // satisfy structural budgets before the selected module is cloned.
        inspect_body(&name, body, &mut work, limits)?;
        if let Some(initializer) = initializer_index.named.get(&name) {
            if !initialize_globals && !initialize_modules {
                return Err(globals::contract(
                    &name,
                    "requires explicit initialized-global capability",
                ));
            }
            globals::validate_global(
                &name,
                declaration,
                initializer,
                &declarations,
                &initializer_index,
                initialize_modules,
            )?;
            pending.insert(initializer.clone());
            selected.insert(name, *declaration);
            continue;
        }
        for parameter in params {
            // The pin retains inert world parameters on both ST and IO
            // callbacks. The whole-body guard below refuses observations;
            // actual IO still needs its independent explicit capability.
            if parameter.ty == IrType::Void {
                continue;
            }
            check_type(&name, &parameter.ty)?;
        }
        check_type(&name, result)?;
        for callee in declaration.callees() {
            pending.insert(callee.clone());
        }
        selected.insert(name, *declaration);
    }
    let initialization = (initialize_globals || initialize_modules)
        .then(|| {
            if initialize_modules {
                globals::plan_journals(&initializer_index, &selected, limits)
            } else {
                globals::plan(&initializer_index, &selected, limits)
            }
        })
        .transpose()?;
    let mut selected_module = IrModule {
        decls: selected.values().map(|decl| (*decl).clone()).collect(),
        ..IrModule::default()
    };
    // The pin retains literal erased type/world slots on these reviewed
    // native state calls. Only those literals are removed; all data uses and
    // all instructions remain for the complete structural/type validation.
    native_effects::erase_state_arguments(&mut selected_module, &natives, limits)?;
    native_signature::erase_type_arguments(&mut selected_module, &natives, limits)?;
    let signatures = natives
        .iter()
        .map(|(name, native)| (name.clone(), native.ir_arity))
        .collect();
    // Validate and authorize the original closure before eliminating anything:
    // even an unchosen allocation branch cannot hide an invalid declaration.
    validate_ir_types(
        std::slice::from_ref(&selected_module),
        &signatures,
        limits.ir,
    )
    .map_err(IrExecutionError::IrValidation)?;
    for declaration in &selected_module.decls {
        if let IrDecl::Function {
            name, params, body, ..
        } = declaration
        {
            native_effects::validate_world_parameters(
                name,
                params,
                body,
                (name == entry).then_some(arguments),
            )?;
        }
    }
    let erased_worlds =
        native_effects::erase_world_arguments(&mut selected_module, &natives, limits)?;
    let updated_constructors = constructor_updates::normalize(&mut selected_module, limits)?;
    if erased_worlds || updated_constructors.changed {
        let signatures = natives
            .iter()
            .map(|(name, native)| {
                (
                    name.clone(),
                    native
                        .boxed
                        .map_or(native.arguments.len(), |boxed| boxed.arity()),
                )
            })
            .collect();
        validate_ir_types(
            std::slice::from_ref(&selected_module),
            &signatures,
            limits.ir,
        )
        .map_err(IrExecutionError::IrValidation)?;
    }
    let selected = selected_module
        .decls
        .iter()
        .map(|declaration| (declaration.name().clone(), declaration))
        .collect();
    let mut compiled = lower::compile(
        (&selected, &updated_constructors),
        &natives,
        entry,
        arguments,
        limits,
        initialization.as_ref(),
        callable,
    )?;
    compiled.output_byte_limit = output_byte_limit;
    compiled.stdin = stdin.map(Box::from);
    compiled.initialization = initialization;
    Ok(compiled)
}

fn check_type(name: &Name, ty: &IrType) -> Result<(), IrExecutionError> {
    match ty {
        IrType::Object
        | IrType::TObject
        | IrType::Tagged
        | IrType::Erased
        | IrType::UInt8
        | IrType::UInt16
        | IrType::UInt32
        | IrType::UInt64
        | IrType::Float
        | IrType::Float32
        | IrType::USize => Ok(()),
        _ => Err(unsupported(name, "packed/unboxed IR representation")),
    }
}

fn inspect_body(
    name: &Name,
    body: &IrBody,
    work: &mut u64,
    limits: IrExecutionLimits,
) -> Result<(), IrExecutionError> {
    let mut pending = vec![(body, 1usize)];
    while let Some((body, depth)) = pending.pop() {
        if depth > limits.ir.max_depth.min(128) {
            return Err(IrExecutionError::Limit("IR body depth"));
        }
        *work = work.saturating_add(body.stmts.len() as u64 + 1);
        if *work > limits.ir.max_work {
            return Err(IrExecutionError::Limit("IR selection work"));
        }
        for stmt in &body.stmts {
            match stmt {
                IrStmt::VDecl { ty, expr, .. } => {
                    if *ty == IrType::Void
                        && matches!(expr,
                        fln_olean::ir::IrExpr::Fap { function, .. }
                        if function == &Name::from_components(["Void", "mk"]))
                    {
                        // This native primitive returns the pin's inert zero
                        // token. No other instruction may create a Void value.
                    } else {
                        check_type(name, ty)?;
                    }
                    if matches!(ty, IrType::Float | IrType::Float32)
                        && matches!(expr, fln_olean::ir::IrExpr::Ctor { .. })
                    {
                        return Err(unsupported(name, "floating constructor"));
                    }
                    if let fln_olean::ir::IrExpr::Box { ty, .. } = expr {
                        check_type(name, ty)?;
                    }
                }
                IrStmt::JDecl { params, value, .. } => {
                    *work = work.saturating_add(params.len() as u64);
                    if *work > limits.ir.max_work {
                        return Err(IrExecutionError::Limit("IR selection work"));
                    }
                    for param in params {
                        check_type(name, &param.ty)?;
                    }
                    pending.push((value, depth + 1));
                }
                IrStmt::Inc { .. } | IrStmt::Dec { .. } | IrStmt::Del { .. } => {}
                // Lowering admits these only while filling a fresh, unread
                // constructor. The IR never acquires a mutable runtime handle.
                IrStmt::USet { .. } => {}
                IrStmt::SSet { ty, .. } => check_type(name, ty)?,
                // These reach lowering only if a bounded equivalence check
                // can replace the entire update region with fresh construction.
                // Any remaining mutation is still refused by the lowerer.
                IrStmt::Set { .. } | IrStmt::SetTag { .. } => {}
            }
        }
        if let IrTerminal::Case { alts, x_type, .. } = body.terminal.as_ref() {
            check_type(name, x_type)?;
            if matches!(x_type, IrType::Float | IrType::Float32) {
                return Err(unsupported(name, "floating constructor case"));
            }
            // Charge the complete frontier before enqueuing any of its bodies.
            *work = work.saturating_add(alts.len() as u64);
            if *work > limits.ir.max_work {
                return Err(IrExecutionError::Limit("IR selection work"));
            }
            for alt in alts {
                let child = match alt {
                    fln_olean::ir::IrAlt::Ctor { body, .. }
                    | fln_olean::ir::IrAlt::Default { body } => body,
                };
                pending.push((child, depth + 1));
            }
        }
    }
    Ok(())
}

struct Native {
    id: &'static str,
    ir_arity: usize,
    boxed: Option<native_signature::BoxedNative>,
    reference_state_telescope: bool,
    reference_base_io_task_telescope: bool,
    reference_diagnostic_telescope: bool,
    state_runtime_arity: Option<usize>,
    arguments: Vec<flbc::ArgumentOwnership>,
    result: flbc::ResultOwnership,
    effect: fir::EffectClass,
}

impl Native {
    fn mirror(row: &'static fln_vm::macro_native::MirrorRow) -> Self {
        Self {
            id: row.id,
            ir_arity: row.borrowed.len(),
            boxed: None,
            reference_state_telescope: false,
            reference_base_io_task_telescope: false,
            reference_diagnostic_telescope: false,
            state_runtime_arity: None,
            arguments: row.argument_ownership(),
            result: row.result_ownership(),
            effect: fir::EffectClass::Pure,
        }
    }

    fn new(row: &'static GeneratedExternRow, arity: usize) -> Result<Self, IrExecutionError> {
        Self::with_streams(row, arity, StreamCapabilities::default())
    }

    fn boxed(
        row: &'static GeneratedExternRow,
        boxed: native_signature::BoxedNative,
        streams: StreamCapabilities,
    ) -> Result<Self, IrExecutionError> {
        let mut native = Self::with_streams(row, native_signature::ir_arity(row)?, streams)?;
        native.ir_arity = boxed.arity();
        native.boxed = Some(boxed);
        Ok(native)
    }

    fn with_streams(
        row: &'static GeneratedExternRow,
        arity: usize,
        streams: StreamCapabilities,
    ) -> Result<Self, IrExecutionError> {
        let name = Name::from_components(row.name.split('.'));
        let effect = native_effects::classify(row, streams)?;
        if matches!(
            row.id,
            "extern:isExclusiveUnsafe" | "extern:dbgTraceIfShared" | "extern:ptrAddrUnsafe"
        ) {
            return Err(unsupported(
                &name,
                "native allocation or reference-count observation",
            ));
        }
        let error = |error: extern_row::ContractError| IrExecutionError::NativeContract {
            declaration: name.clone(),
            detail: error.to_string(),
        };
        let contract = Ownership::parse(row.ownership).map_err(error)?;
        // Explicit extern declarations and absent declarations use the same
        // runtime authority. A reviewed bridge may distinguish the original
        // IR telescope from Golem's native operands; both remain independently
        // validated rather than taking their shape from an observed call.
        let ir_arity = native_signature::validated_ir_arity(row, arity)?;
        let state_runtime_arity = native_signature::state_runtime_arity(row)?;
        let reference_state_telescope =
            state_runtime_arity.is_some_and(|runtime| arity == runtime + 3);
        let reference_base_io_task_telescope =
            native_signature::base_io_task_reference_telescope(row, arity)?;
        let reference_diagnostic_telescope =
            native_signature::diagnostic_reference_telescope(row, arity)?;
        let arguments =
            native_signature::argument_ownership(row, native_signature::inferred_arity(row)?)?
                .into_iter()
                .map(|o| match o {
                    extern_row::ArgumentOwnership::Owned => flbc::ArgumentOwnership::Owned,
                    extern_row::ArgumentOwnership::Borrowed => flbc::ArgumentOwnership::Borrowed,
                    extern_row::ArgumentOwnership::Unique => flbc::ArgumentOwnership::Unique,
                    extern_row::ArgumentOwnership::Scalar => flbc::ArgumentOwnership::Scalar,
                })
                .collect();
        let result = match contract.result_ownership().map_err(error)? {
            extern_row::ResultOwnership::Owned => flbc::ResultOwnership::Owned,
            extern_row::ResultOwnership::Borrowed => flbc::ResultOwnership::Borrowed,
            extern_row::ResultOwnership::Scalar => flbc::ResultOwnership::Scalar,
            extern_row::ResultOwnership::RawObject => flbc::ResultOwnership::RawObject,
        };
        Ok(Self {
            id: row.id,
            ir_arity,
            boxed: None,
            reference_state_telescope,
            reference_base_io_task_telescope,
            reference_diagnostic_telescope,
            state_runtime_arity,
            arguments,
            result,
            effect,
        })
    }
}

#[cfg(test)]
mod tests;
