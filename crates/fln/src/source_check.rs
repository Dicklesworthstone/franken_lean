//! Admission-only source batches. No compiler, VM, or artifact publication.
use super::*;
mod constructor_elims;
mod custom_eliminators;
mod ext;
pub(crate) mod grammar;
mod grind_attr;
mod grind_patterns;
pub mod inspect;
pub(crate) mod instance_attributes;
pub mod modules;
mod named_simp;
mod reducibility;
pub(crate) mod scopes;
mod symm;

pub(crate) fn source_site(
    source: &[u8],
) -> Result<fln_elab::source::scope::SourceSite, EngineExecutionError> {
    fln_syntax::source::SourceText::from_utf8(source)
        .map(fln_elab::source::scope::SourceSite::new)
        .map_err(fln_parse::NatDefinitionParseError::Source)
        .map_err(DefinitionFrontendError::Parse)
        .map_err(EngineExecutionError::Frontend)
}

#[derive(Debug, Clone, Copy)]
pub struct SourceCheckLimits {
    pub admission: EngineAdmissionLimits,
    pub max_bytes: usize,
    pub max_commands: usize,
    /// Worker-thread width for declaration-granular parallel elaboration of
    /// contiguous effect-free declarations (FL-INV-01). Defaults to `1`.
    pub worker_threads: usize,
}
impl SourceCheckLimits {
    pub fn new(admission: EngineAdmissionLimits) -> Self {
        Self {
            admission,
            max_bytes: 1024 * 1024,
            max_commands: 4096,
            worker_threads: 1,
        }
    }

    pub fn with_worker_threads(mut self, worker_threads: usize) -> Self {
        self.worker_threads = worker_threads.max(1);
        self
    }
}

/// A complete batch shares the ordinary dual-checker admission authority.
/// No successor is exposed on a failure in any file or command.
#[derive(Debug)]
pub struct SourceFileCheck {
    pub engine: Engine,
    pub files: usize,
    pub commands: usize,
    pub theorems: usize,
    pub base_logical_root: LogicalRoot,
    pub result_logical_root: LogicalRoot,
    /// Exact lexical state after the last file's checked command prefix.
    /// It is not an exported module effect and does not confer proof authority.
    pub scope: fln_elab::source::scope::SourceScope,
}

#[derive(Debug)]
pub enum SourceCheckError {
    Scope {
        file: usize,
        command: usize,
        offset: usize,
        message: String,
    },
    EmptyInput,
    Limit {
        resource: &'static str,
        limit: usize,
    },
    Command {
        file: usize,
        command: usize,
        offset: usize,
        error: Box<EngineExecutionError>,
    },
    ImportedMacro {
        file: usize,
        command: usize,
        offset: usize,
        error: Box<crate::imported_macros::source::SourceMacroError>,
    },
}
impl std::fmt::Display for SourceCheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Scope {
                file,
                command,
                offset,
                message,
            } => write!(
                f,
                "file {file}, command {command}, byte {offset}: {message}"
            ),
            Self::EmptyInput => write!(f, "source checking requires a nonempty file set"),
            Self::Limit { resource, limit } => {
                write!(f, "source check exceeds {resource} limit {limit}")
            }
            Self::Command {
                file,
                command,
                offset,
                error,
            } => write!(f, "file {file}, command {command}, byte {offset}: {error}"),
            Self::ImportedMacro {
                file,
                command,
                offset,
                error,
            } => {
                write!(f, "file {file}, command {command}, byte {offset}: {error}")
            }
        }
    }
}
impl std::error::Error for SourceCheckError {}

impl SourceCheckError {
    /// Reuse the same command effects in the execution stream without turning
    /// a resource stop into a source rejection. Imported-macro errors retain
    /// their classification here and their full typed cause in the file report.
    pub(crate) fn into_execution_error(self) -> EngineExecutionError {
        match self {
            Self::Scope { message, .. } => EngineExecutionError::ScopeTransition { message },
            Self::EmptyInput => EngineExecutionError::EmptyBatch,
            Self::Limit { resource, limit } => {
                EngineExecutionError::SourceScopeLimit { resource, limit }
            }
            Self::Command { error, .. } => *error,
            Self::ImportedMacro { error, .. } => EngineExecutionError::ImportedMacro {
                disposition: error.disposition(),
                message: error.to_string(),
            },
        }
    }

    /// Wire classification preserves frontend, compiler and codec resource
    /// stops as nonanswers, including commands executed in imported worlds.
    pub fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::EmptyInput | Self::Scope { .. } => ("input", false, 1),
            Self::Limit { .. } => ("resource", false, 3),
            Self::Command { error, .. } => classify(error),
            Self::ImportedMacro { error, .. } => error.disposition(),
        }
    }
}

/// Parser execution limits, unsupported descriptions, seed-table lexical stops,
/// seed-grammar boundaries, and whole-file UTF-8 decoding stops are nonanswers,
/// not judgments that the source is malformed (FL-INV-07). Authoritative pin
/// grammar refusals (`GeneratedParser` `Syntax`/`Recovered`) and header modifier
/// rules (`ModuleHeader`) remain exit-1 rejections. Keep this shared by source
/// checking, CLI loaders, and inspection paths.
pub fn classify_parse_error(
    error: &fln_parse::NatDefinitionParseError,
) -> (&'static str, bool, u8) {
    use fln_parse::builtin_interpreter::{CompileError, ParserFailure};
    match error {
        fln_parse::NatDefinitionParseError::GeneratedParser { error, .. } => match error {
            ParserFailure::Resource(_)
            | ParserFailure::Description(CompileError::DepthExceeded(_)) => ("resource", false, 3),
            ParserFailure::Description(_) => ("capability", false, 5),
            ParserFailure::Boundary => ("internal-fault", false, 4),
            ParserFailure::Syntax { .. } | ParserFailure::Recovered { .. } => ("input", false, 1),
        },
        fln_parse::NatDefinitionParseError::ModuleHeader { .. }
        | fln_parse::NatDefinitionParseError::DocCommentLink { .. } => ("input", false, 1),
        // Fixed pin core lexer refusals (malformed literals, unterminated comments,
        // unterminated `«` escapes) cannot be overridden by any syntax extension and
        // remain authoritative exit-1 rejections. Token-table misses (`"token"`, e.g.
        // `§` or an unimported operator) and empty diagnostics are seed-table stops.
        fln_parse::NatDefinitionParseError::Lexical { diagnostics }
            if !diagnostics.is_empty() && diagnostics.iter().all(|d| d.message != "token") =>
        {
            ("input", false, 1)
        }
        fln_parse::NatDefinitionParseError::OutsideSeedGrammar { .. }
        | fln_parse::NatDefinitionParseError::Lexical { .. }
        | fln_parse::NatDefinitionParseError::Source(_) => ("capability", false, 5),
        fln_parse::NatDefinitionParseError::Build(_) => ("internal-fault", false, 4),
    }
}

/// The class, authority and exit code this module reports for an engine error. A rejection
/// exits 1; a nonanswer (inconclusive, cancelled, resource, capability, internal fault) exits 3,
/// 4 or 5 and claims no authority.
pub fn classify(error: &EngineExecutionError) -> (&'static str, bool, u8) {
    use fln_elab::constraint::unify::UnificationError;
    use fln_elab::source::evaluation::PrintingError;
    use fln_elab::universe::UniverseInstantiationError;
    use fln_elab::{NatDefinitionElabError, source::SourceInferenceError};
    match error {
        EngineExecutionError::BatchCommand { error, .. } => classify(error),
        EngineExecutionError::ImportedMacro { disposition, .. } => *disposition,
        EngineExecutionError::KernelRejected { .. } => ("kernel-rejection", true, 1),
        EngineExecutionError::CouncilHalted { .. }
        | EngineExecutionError::CouncilNoAnswer { .. } => ("inconclusive", false, 3),
        EngineExecutionError::CheckerBridge { .. }
        | EngineExecutionError::UnexpectedPublication { .. } => ("internal-fault", false, 4),
        EngineExecutionError::AllocationFailure { .. }
        | EngineExecutionError::SourceScopeLimit { .. } => ("resource", false, 3),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Parse(error)) => {
            classify_parse_error(error)
        }
        EngineExecutionError::Ingress(error) if error.is_resource_exhaustion() => {
            ("resource", false, 3)
        }
        EngineExecutionError::Codec(error) if error.is_resource_exhaustion() => {
            ("resource", false, 3)
        }
        EngineExecutionError::Lowering(error) => {
            if error.is_resource_exhaustion() {
                ("resource", false, 3)
            } else if error.is_internal_fault() {
                ("internal-fault", false, 4)
            } else {
                ("execution", true, 1)
            }
        }
        EngineExecutionError::Ingress(_) | EngineExecutionError::Codec(_) => ("execution", true, 1),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::Inference(reason),
        )) => match reason {
            SourceInferenceError::ArithmeticInconclusive(_)
            | SourceInferenceError::NativeEvaluationInconclusive(_) => ("inconclusive", false, 3),
            SourceInferenceError::Tactic(
                fln_elab::source::TacticError::ArithmeticInvalidCertificate,
            ) => ("internal-fault", false, 4),
            // An interpretation this elaborator could neither establish nor rule out: it declines
            // to choose, which says nothing about whether the pin can.
            SourceInferenceError::SyntaxChoiceUndetermined { .. }
            | SourceInferenceError::OverloadUndetermined { .. } => ("capability", false, 5),
            SourceInferenceError::PatternMacroDiagnostic { .. } => ("macro", false, 1),
            SourceInferenceError::TacticMacro(error) => match error {
                fln_elab::tactic_macros::TacticMacroError::Diagnostic { .. } => ("macro", false, 1),
                fln_elab::tactic_macros::TacticMacroError::Unsupported(_) => {
                    ("capability", false, 5)
                }
                fln_elab::tactic_macros::TacticMacroError::Inconclusive(_) => {
                    ("inconclusive", false, 3)
                }
                fln_elab::tactic_macros::TacticMacroError::InternalFault(_) => {
                    ("internal-fault", false, 4)
                }
            },
            SourceInferenceError::OwnedMacroSuspension { .. } => ("capability", false, 5),
            // The option table's own reading: an option without a row "may exist at the pin", and a
            // value it cannot honor "would make the pin behave differently". Neither judges the
            // source. A value of the wrong type, which the pin refuses too, keeps its class.
            SourceInferenceError::Option(
                fln_elab::source::scope::options::OptionRefusal::Unknown { .. }
                | fln_elab::source::scope::options::OptionRefusal::Unsupported { .. },
            ) => ("capability", false, 5),
            SourceInferenceError::Tactic(
                fln_elab::source::TacticError::UnsupportedTactic(_)
                | fln_elab::source::TacticError::AuxLemmaUnsupported(_)
                | fln_elab::source::TacticError::UnfoldStuckMatch(_)
                | fln_elab::source::TacticError::SplitMatchUnsupported
                | fln_elab::source::TacticError::SplitBoundDecision
                | fln_elab::source::TacticError::SplitDependentCondition
                | fln_elab::source::TacticError::ConvUnsupported(_)
                | fln_elab::source::TacticError::SimpSuggestionUnsupported(_)
                | fln_elab::source::TacticError::SimprocUnsupported(_)
                | fln_elab::source::TacticError::SimpSetUnsupported(_)
                | fln_elab::source::TacticError::SimpTraceUnsupported(_)
                | fln_elab::source::TacticError::ClearNamedPatternEquality
                | fln_elab::source::TacticError::NoContradiction
                | fln_elab::source::TacticError::MalformedScript,
            ) => ("capability", false, 5),
            // Engine-subset elaboration stops (FL-INV-07, bead `dz1l`): these
            // variants report that FrankenLean's bounded deriving, recursion,
            // or pattern-matching subset was exceeded rather than proving that
            // the pinned Reference rejects the program.
            SourceInferenceError::Deriving(
                fln_elab::source::DerivingError::UnsupportedHandler(_)
                | fln_elab::source::DerivingError::UnsupportedFamily(_),
            ) => ("capability", false, 5),
            SourceInferenceError::Recursion(reason) if reason.is_capability_gap() => {
                ("capability", false, 5)
            }
            SourceInferenceError::Match(reason) if reason.is_capability_gap() => {
                ("capability", false, 5)
            }
            // A native evaluation this engine could not run is not a verdict on the source.
            SourceInferenceError::NativeEvaluation(
                fln_elab::native::NativeEvaluationError::Fault(_),
            ) => ("internal-fault", false, 4),
            SourceInferenceError::NativeEvaluation(_) => ("capability", false, 5),
            // elabTermForEval refuses proof and type values even when all
            // printers are available, and a type without an instance of any declared
            // printer class. A world that lacks one of those classes stays a gap.
            SourceInferenceError::EvaluationPrinting(
                PrintingError::Proof | PrintingError::Type | PrintingError::NoInstance(_),
            ) => ("elaboration", false, 1),
            SourceInferenceError::EvaluationPrinting(_)
            | SourceInferenceError::EquationTheorem(_)
            | SourceInferenceError::UnsupportedFinLiteralPattern(_)
            | SourceInferenceError::UnsupportedRecordConstructor(_)
            | SourceInferenceError::ComputedField(
                fln_elab::computed_fields::ComputedFieldError::Unsupported(_),
            )
            | SourceInferenceError::EliminatorTags(
                fln_elab::eliminator_tags::EliminatorTagError::UnsupportedEliminator(_),
            )
            | SourceInferenceError::GrindPattern(
                fln_elab::grind_patterns::GrindPatternError::Unsupported(_),
            )
            | SourceInferenceError::InstanceRegistry(
                fln_elab::instances::InstanceRegistryError::UnsupportedIndexUpdate(_),
            )
            | SourceInferenceError::PreresolvedReference { .. } => ("capability", false, 5),
            SourceInferenceError::SimpSet(
                fln_elab::source::scope::simp::SimpSetError::Malformed,
            )
            | SourceInferenceError::ProtectedJournal(
                fln_elab::protected_names::ProtectedError::Malformed,
            )
            | SourceInferenceError::DeprecationJournal(
                fln_elab::deprecations::DeprecationError::Malformed,
            )
            | SourceInferenceError::AuxiliaryJournal(
                fln_elab::aux_recursors::AuxRecursorError::Malformed,
            )
            | SourceInferenceError::EliminatorTags(
                fln_elab::eliminator_tags::EliminatorTagError::Malformed,
            ) => ("internal-fault", false, 4),
            SourceInferenceError::ResourceLimit
            | SourceInferenceError::GrindPattern(
                fln_elab::grind_patterns::GrindPatternError::Limit,
            )
            | SourceInferenceError::SimpSet(fln_elab::source::scope::simp::SimpSetError::Limit)
            | SourceInferenceError::ProtectedJournal(
                fln_elab::protected_names::ProtectedError::Limit,
            )
            | SourceInferenceError::DeprecationJournal(
                fln_elab::deprecations::DeprecationError::Limit,
            )
            | SourceInferenceError::Record(fln_elab::records::RecordError::ResourceLimit)
            | SourceInferenceError::Inductive(fln_elab::inductive::InductiveError::ResourceLimit)
            | SourceInferenceError::Auxiliary(
                fln_elab::inductive::auxiliaries::AuxiliaryError::ResourceLimit,
            )
            | SourceInferenceError::AuxiliaryJournal(
                fln_elab::aux_recursors::AuxRecursorError::Limit,
            )
            | SourceInferenceError::EliminatorTags(
                fln_elab::eliminator_tags::EliminatorTagError::Limit,
            )
            | SourceInferenceError::InstanceRegistry(
                fln_elab::instances::InstanceRegistryError::Limit,
            ) => ("resource", false, 3),
            SourceInferenceError::TypeObligation(outcome) => match outcome.as_ref() {
                Outcome::Complete(fln_kernel::verdict::Verdict::Rejected { .. }) => {
                    ("kernel-rejection", true, 1)
                }
                Outcome::Inconclusive(_) => ("inconclusive", false, 3),
                _ => ("internal-fault", false, 4),
            },
            SourceInferenceError::Universe(
                UniverseInstantiationError::VisitLimit { .. }
                | UniverseInstantiationError::LevelTooDeep(_),
            ) => ("resource", false, 3),
            SourceInferenceError::Unification(error) => match error.as_ref() {
                UnificationError::StepLimit { .. }
                | UnificationError::NodeLimit { .. }
                | UnificationError::AssignmentLimit { .. }
                | UnificationError::HeartbeatLimit => ("resource", false, 3),
                UnificationError::Reducibility(
                    fln_elab::reducibility::ReducibilityError::Limit
                    | fln_elab::reducibility::ReducibilityError::Instances(
                        fln_elab::instances::InstanceRegistryError::Limit,
                    ),
                )
                | UnificationError::InstanceRegistry(
                    fln_elab::instances::InstanceRegistryError::Limit,
                ) => ("resource", false, 3),
                UnificationError::Reducibility(_) | UnificationError::InstanceRegistry(_) => {
                    ("internal-fault", false, 4)
                }
                UnificationError::Cancelled => ("cancelled", false, 3),
                UnificationError::Universe(
                    UniverseInstantiationError::VisitLimit { .. }
                    | UniverseInstantiationError::LevelTooDeep(_),
                ) => ("resource", false, 3),
                UnificationError::AssignmentCheck { outcome, .. }
                | UnificationError::ConstraintCheck { outcome, .. }
                | UnificationError::ConversionCheck { outcome } => match outcome.as_ref() {
                    Outcome::Inconclusive(_) => ("inconclusive", false, 3),
                    Outcome::InternalFault(_) => ("internal-fault", false, 4),
                    _ => ("elaboration", false, 1),
                },
                _ => ("elaboration", false, 1),
            },
            _ => ("elaboration", false, 1),
        },
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::UnexpectedSyntax { .. },
        )) => ("capability", false, 5),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::InvalidModifier { .. }
            | NatDefinitionElabError::InvalidAttribute { .. }
            | NatDefinitionElabError::UnknownAttribute(_),
        )) => ("elaboration", false, 1),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::InvalidGeneratedEvaluationName
            | NatDefinitionElabError::InvalidGeneratedCheckName,
        )) => ("internal-fault", false, 4),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::TooManyParameters,
        )) => ("resource", false, 3),
        EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
            NatDefinitionElabError::AnonymousDeclarationName
            | NatDefinitionElabError::AnonymousReferenceName
            | NatDefinitionElabError::InvalidNaturalLiteral
            | NatDefinitionElabError::InvalidScientificLiteral
            | NatDefinitionElabError::InvalidStringLiteral,
        )) => ("input", false, 1),
        // The `lean` front door's `CAPABILITY_NOT_IMPLEMENTED_EXIT`: not a verdict.
        EngineExecutionError::NotImplemented { .. } => ("capability", false, 5),
        EngineExecutionError::EvaluationDependsOnSorry => ("elaboration", false, 1),
        EngineExecutionError::MissingCompilerConstant { .. } => ("compilation", false, 1),
        _ => ("input", false, 1),
    }
}

/// The non-expanding source controls have identical meaning in check-only and
/// executable files. Every metadata command publishes a whole successor only
/// after its names and registrations succeed; variables live solely in the
/// lexical scope. `file_base` prevents global attributes from rewriting imported
/// declarations' reducibility, including when the file executes on Golem.
pub(crate) fn apply_control_command(
    engine: &mut Engine,
    scope: &mut fln_elab::source::scope::SourceScope,
    file_base: &Environment,
    control: fln_parse::command_scope::ScopeCommand,
    limits: EngineAdmissionLimits,
    position @ (file, command, offset): (usize, usize, usize),
    options: &KVMap,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    use fln_parse::command_scope::ScopeCommand;

    match control {
        ScopeCommand::AddDeclDoc(requested) => {
            // `elabAddDeclDoc` resolves one global constant and refuses an
            // imported owner. As with inline declaration docs, this source
            // door validates documentation without publishing a doc journal.
            let name = fln_elab::source::scope::executable::resolve(
                engine.environment(),
                scope,
                &requested,
            )
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)
            .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
            .filter(|name| engine.environment().contains(name))
            .ok_or_else(|| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: format!(
                    "unknown add_decl_doc declaration `{}`",
                    requested.to_display_string()
                ),
            })?;
            if file_base.contains(&name) {
                return Err(SourceCheckError::Scope {
                    file,
                    command,
                    offset,
                    message: "invalid 'add_decl_doc', declaration is in an imported module".into(),
                });
            }
        }
        ScopeCommand::RecommendedSpelling(requested) => {
            // `elabRecommendedSpelling` (vendored Lean/Elab/RecommendedSpelling.lean:18-28)
            // resolves every listed global constant uniquely without overload (including
            // imported declarations and generated notation `ParserDescr` constants).
            for ident in requested {
                fln_elab::source::scope::executable::resolve(engine.environment(), scope, &ident)
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)
                    .map_err(|error| {
                        command_error(file, command, fln_parse::BytePos(offset), error)
                    })?
                    .filter(|name| engine.environment().contains(name))
                    .ok_or_else(|| SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: format!(
                            "unknown recommended_spelling declaration `{}`",
                            ident.to_display_string()
                        ),
                    })?;
            }
        }
        ScopeCommand::InitQuot => {
            // BuiltinCommand.elabInitQuot submits Declaration.quotDecl. Reuse
            // the canonical candidate builder, then require both admission
            // seats before publishing any of its four constants. Quot.sound
            // is a separate source axiom and is deliberately absent here.
            let batch = engine
                .admit_declarations(
                    &[fln_elab::seed::quotient_seed_declaration()],
                    options,
                    limits,
                )
                .map_err(EngineExecutionError::from)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            return Ok(match batch {
                Outcome::Complete(batch) => {
                    *engine = batch.engine;
                    Outcome::Complete(batch.admissions)
                }
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            });
        }
        ScopeCommand::OmitBinders(syntax) => {
            let variables =
                source_records::elaboration_outcome(fln_elab::source::scope::variables::omit(
                    &syntax,
                    engine.environment(),
                    limits.kernel,
                    scope,
                ))
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            scope.variables = match variables {
                Outcome::Complete(variables) => variables,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        ScopeCommand::Variable(syntax) => {
            let variables =
                source_records::elaboration_outcome(fln_elab::source::scope::variables::declare(
                    &syntax,
                    engine.environment(),
                    limits.kernel,
                    scope,
                ))
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            scope.variables = match variables {
                Outcome::Complete(variables) => variables,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        ScopeCommand::Instance(attribute) => {
            engine.environment = instance_attributes::apply(
                engine.environment(),
                scope,
                attribute,
                file,
                command,
                offset,
            )?;
        }
        ScopeCommand::GrindPattern(syntax) => {
            return grind_patterns::apply_private(engine, scope, &syntax, limits, position);
        }
        ScopeCommand::Symm(syntax) => {
            return symm::apply_private(engine, scope, &syntax, limits, position);
        }
        ScopeCommand::Ext(syntax) => {
            return ext::apply_private(engine, scope, &syntax, limits, position);
        }
        ScopeCommand::Grind(syntax) => {
            return grind_attr::apply_private(engine, scope, &syntax, limits, position);
        }
        ScopeCommand::CustomEliminator(syntax) => {
            return custom_eliminators::apply_private(engine, scope, file_base, &syntax, position);
        }
        ScopeCommand::ConstructorElims(syntax) => {
            return constructor_elims::apply_private(
                engine, scope, &syntax, limits, position, options,
            );
        }
        ScopeCommand::Reducibility(attribute) => {
            engine.environment =
                reducibility::apply(engine.environment(), file_base, scope, attribute, position)?;
        }
        ScopeCommand::Executable(syntax) => {
            let (rows, names) = fln_elab::source::scope::executable::command(&syntax, file_base)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            let mut environment = engine.environment.clone();
            for requested in names {
                let name =
                    fln_elab::source::scope::executable::resolve(&environment, scope, &requested)
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)
                        .map_err(|error| {
                            command_error(file, command, fln_parse::BytePos(offset), error)
                        })?
                        .ok_or_else(|| SourceCheckError::Scope {
                            file,
                            command,
                            offset,
                            message: format!(
                                "unknown executable attribute declaration `{}`",
                                requested.to_display_string()
                            ),
                        })?;
                if file_base.contains(&name)
                    && rows.iter().any(|row| !row.permits_imported_target())
                {
                    return Err(SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: "executable attributes cannot modify imported declarations".into(),
                    });
                }
                environment = fln_elab::source::scope::executable::apply(
                    &environment,
                    scope,
                    &name,
                    &rows,
                    true,
                )
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            }
            engine.environment = environment;
        }
        ScopeCommand::Simp(attribute) => {
            if fln_elab::source::scope::simp::named::is_set(&attribute.set) {
                return named_simp::apply(
                    engine, scope, file_base, &attribute, limits, position, options,
                );
            }
            // Resolve in the lexical scope, but retain exact declaration
            // identities. Equation candidates receive ordinary admission in
            // the staged successor; a later failure discards their receipts
            // together with every earlier metadata update in this command.
            let mut next = engine.clone();
            let mut admissions = Vec::new();
            for requested in attribute.declarations {
                let aliases =
                    fln_elab::aliases::AliasTable::read(next.environment()).map_err(|error| {
                        SourceCheckError::Scope {
                            file,
                            command,
                            offset,
                            message: error.to_string(),
                        }
                    })?;
                let protected = fln_elab::protected_names::ProtectedNames::read(next.environment())
                    .map_err(|error| SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: error.to_string(),
                    })?;
                let name = scope
                    .resolve_with_aliases(
                        &requested,
                        |name| next.environment().contains(name),
                        &aliases,
                        &protected,
                    )
                    .map_err(|error| SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: error.to_string(),
                    })?
                    .ok_or_else(|| SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: format!(
                            "unknown simp declaration `{}`",
                            requested.to_display_string()
                        ),
                    })?;
                let checked = match next
                    .apply_checked_source_simp(
                        &name,
                        attribute
                            .rule
                            .map(|(priority, reverse)| (priority, reverse, attribute.post)),
                        true,
                        !file_base.contains(&name),
                        options,
                        limits,
                    )
                    .map_err(|error| {
                        command_error(file, command, fln_parse::BytePos(offset), error)
                    })? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                next = checked.engine;
                admissions.extend(checked.admissions);
                if attribute.rule.is_some() {
                    scope.local_simp_erased.remove(&name);
                } else {
                    scope.local_simp.retain(|rule| rule.declaration != name);
                }
            }
            *engine = next;
            return Ok(Outcome::Complete(admissions));
        }
        _ => {
            return Err(SourceCheckError::Scope {
                file,
                command,
                offset,
                message: "lexical controls require the source scope driver".into(),
            });
        }
    }
    Ok(Outcome::Complete(Vec::new()))
}

/// Public section controls use the same exported world as public declarations.
/// Their successful native journal suffix is replayed into the private world;
/// a private section's attributes and local variables never enter that receipt.
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_module_control_command(
    engine: &mut Engine,
    scopes: &mut scopes::Scopes,
    file_base: &Environment,
    control: fln_parse::command_scope::ScopeCommand,
    limits: EngineAdmissionLimits,
    position: (usize, usize, usize),
    mut public: Option<&mut modules::visibility::PublicWorld<'_>>,
    options: &KVMap,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    use fln_parse::command_scope::ScopeCommand;

    // Documentation resolves in the actual lexical world, even in a public
    // section that documents an earlier private declaration. It exports no
    // declaration or metadata suffix under the existing doc-validation policy.
    if matches!(
        control,
        ScopeCommand::AddDeclDoc(_) | ScopeCommand::RecommendedSpelling(_)
    ) {
        return apply_control_command(
            engine,
            &mut scopes.current,
            file_base,
            control,
            limits,
            position,
            options,
        );
    }
    if let ScopeCommand::Export { namespace, names } = &control {
        let (file, command, offset) = position;
        let refuse = |message: String| SourceCheckError::Scope {
            file,
            command,
            offset,
            message,
        };
        scopes
            .check_limits(&control)
            .map_err(|(resource, limit)| SourceCheckError::Limit { resource, limit })?;
        let aliases = scopes
            .export_aliases(engine.environment(), namespace, names)
            .map_err(|error| error.into_source(file, command, offset))?;
        if let Some(public) = public {
            // `elabExport` adds aliasExtension entries regardless of the section's
            // declaration visibility (Lean/Elab/BuiltinCommand.lean). The native
            // journal currently requires every target to exist, so a private-only
            // target remains an explicit unsupported case, never a dropped alias
            // or a copied declaration. Public targets retain their distinct checked
            // implementations/signatures in the two worlds.
            let mut next = public.engine().clone();
            for (alias, declaration) in aliases {
                if !next.environment().contains(&declaration) {
                    return Err(refuse(format!(
                        "export of a private-only declaration `{}` requires hidden alias metadata",
                        declaration.to_display_string()
                    )));
                }
                next.environment =
                    fln_elab::aliases::register(next.environment(), &alias, &declaration)
                        .map_err(|error| refuse(error.to_string()))?;
            }
            return match public
                .publish(engine, next, Vec::new(), &scopes.public_scope(), options)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
            {
                Outcome::Complete(next) => {
                    *engine = next;
                    Ok(Outcome::Complete(Vec::new()))
                }
                Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
            };
        }
        let mut environment = engine.environment.clone();
        for (alias, declaration) in aliases {
            environment = fln_elab::aliases::register(&environment, &alias, &declaration)
                .map_err(|error| refuse(format!("{error:?}")))?;
        }
        engine.environment = environment;
        return Ok(Outcome::Complete(Vec::new()));
    }
    if let ScopeCommand::GrindPattern(syntax) = &control {
        return grind_patterns::apply_module(
            engine,
            scopes,
            syntax,
            limits,
            position,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::Symm(syntax) = &control {
        return symm::apply_module(
            engine,
            scopes,
            syntax,
            limits,
            position,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::Ext(syntax) = &control {
        return ext::apply_module(
            engine,
            scopes,
            syntax,
            limits,
            position,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::Grind(syntax) = &control {
        return grind_attr::apply_module(
            engine,
            scopes,
            syntax,
            limits,
            position,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::CustomEliminator(syntax) = &control {
        return custom_eliminators::apply_module(
            engine,
            scopes,
            file_base,
            syntax,
            position,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::ConstructorElims(syntax) = &control {
        return constructor_elims::apply_module(
            engine,
            scopes,
            syntax,
            limits,
            position,
            options,
            public.as_deref_mut(),
        );
    }
    if let ScopeCommand::Simp(attribute) = &control
        && fln_elab::source::scope::simp::named::is_set(&attribute.set)
    {
        return named_simp::apply_module(
            engine,
            scopes,
            file_base,
            attribute,
            limits,
            position,
            options,
            public.as_deref_mut(),
        );
    }
    // `attribute [local simp] x`: a rule of `simp`'s default set until the enclosing scope ends,
    // validated as a registered rule is, and never globally registered. Lazy
    // equation declarations still need their own retained admission receipts.
    if let ScopeCommand::Simp(attribute) = &control
        && attribute.local
        && let Some((priority, reverse)) = attribute.rule
    {
        let (file, command, offset) = position;
        let refuse = |message: String| SourceCheckError::Scope {
            file,
            command,
            offset,
            message,
        };
        let mut next = engine.clone();
        let mut public_next = public.as_deref().map(|world| world.engine().clone());
        let public_base = public_next
            .as_ref()
            .map(|engine| engine.logical_root(options));
        let mut public_declarations = Vec::new();
        let mut admissions = Vec::new();
        let mut rules = Vec::with_capacity(attribute.declarations.len());
        for requested in &attribute.declarations {
            let aliases = fln_elab::aliases::AliasTable::read(next.environment())
                .map_err(|error| refuse(error.to_string()))?;
            let protected = fln_elab::protected_names::ProtectedNames::read(next.environment())
                .map_err(|error| refuse(error.to_string()))?;
            let name = scopes
                .current
                .resolve_with_aliases(
                    requested,
                    |name| {
                        next.environment().contains(name)
                            || public_next
                                .as_ref()
                                .is_some_and(|engine| engine.environment().contains(name))
                    },
                    &aliases,
                    &protected,
                )
                .map_err(|error| refuse(error.to_string()))?
                .ok_or_else(|| {
                    refuse(format!(
                        "unknown simp declaration `{}`",
                        requested.to_display_string()
                    ))
                })?;
            // Exposed public owners realize public equation declarations even
            // when their simp activation is local. Stage their public world
            // separately so a later failed name cannot publish a prefix, and
            // a later global registration can reuse the same checked theorem.
            let public_owner = public_next.as_ref().is_some_and(|engine| {
                matches!(
                    engine.environment().find(&name),
                    Some(ConstantInfo::Defn(_) | ConstantInfo::Thm(_))
                )
            });
            let target = if public_owner {
                public_next.as_ref().expect("checked public owner")
            } else {
                &next
            };
            let checked = match target
                .apply_checked_source_simp(
                    &name,
                    Some((priority, reverse, attribute.post)),
                    false,
                    !file_base.contains(&name),
                    options,
                    limits,
                )
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
            {
                Outcome::Complete(checked) => checked,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            let mut rule = fln_elab::source::scope::simp::SimpEntry {
                declaration: name,
                proof: None,
                priority,
                reverse,
                post: attribute.post,
                order: usize::MAX - scopes.current.local_simp.len() - rules.len(),
            };
            fln_elab::source::scope::simp::export::normalize_selection(
                checked.engine.environment(),
                &mut rule,
            )
            .map_err(|error| refuse(error.to_string()))?;
            if public_owner {
                public_declarations.extend(
                    checked
                        .admissions
                        .iter()
                        .map(|admitted| admitted.declaration.clone()),
                );
                public_next = Some(checked.engine);
            } else {
                next = checked.engine;
            }
            admissions.extend(checked.admissions);
            rules.push(rule);
        }
        if let (Some(public), Some(staged)) = (public.as_deref_mut(), public_next)
            && Some(staged.logical_root(options)) != public_base
        {
            next = match public
                .publish(
                    &next,
                    staged,
                    public_declarations,
                    &scopes.public_scope(),
                    options,
                )
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
            {
                Outcome::Complete(engine) => engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        *engine = next;
        for rule in &rules {
            scopes.current.local_simp_erased.remove(&rule.declaration);
        }
        scopes.current.local_simp.extend(rules);
        return Ok(Outcome::Complete(admissions));
    }
    // `attribute [-simp] x` inside a nested scope (`in`, `section`, `namespace`)
    // changes only the lexical selection state and is restored automatically
    // when the enclosing scope frame ends; it never mutates the persistent
    // environment journal. Top-level `attribute [-simp]` keeps its existing
    // module-local journal path below.
    if let ScopeCommand::Simp(attribute) = &control
        && attribute.rule.is_none()
        && !scopes.is_top_level()
    {
        let (file, command, offset) = position;
        let refuse = |message: String| SourceCheckError::Scope {
            file,
            command,
            offset,
            message,
        };
        let aliases = fln_elab::aliases::AliasTable::read(engine.environment())
            .map_err(|error| refuse(error.to_string()))?;
        let protected = fln_elab::protected_names::ProtectedNames::read(engine.environment())
            .map_err(|error| refuse(error.to_string()))?;
        let mut to_erase = Vec::new();
        for requested in &attribute.declarations {
            let name = scopes
                .current
                .resolve_with_aliases(
                    requested,
                    |name| {
                        engine.environment().contains(name)
                            || public
                                .as_ref()
                                .is_some_and(|world| world.engine().environment().contains(name))
                    },
                    &aliases,
                    &protected,
                )
                .map_err(|error| refuse(error.to_string()))?
                .ok_or_else(|| {
                    refuse(format!(
                        "unknown simp declaration `{}`",
                        requested.to_display_string()
                    ))
                })?;
            let closure = fln_elab::source::scope::simp::erase_closure(engine.environment(), &name)
                .map_err(|error| refuse(error.to_string()))?;
            to_erase.extend(closure);
        }
        for name in to_erase {
            scopes
                .current
                .local_simp
                .retain(|rule| rule.declaration != name);
            scopes.current.local_simp_erased.insert(name);
        }
        return Ok(Outcome::Complete(Vec::new()));
    }
    // Erasure changes only the lexical selection state. In particular it must
    // not enter the persistent registration branch below or a module export.
    if let ScopeCommand::Instance(attribute) = &control
        && attribute.erase
    {
        let (file, command, offset) = position;
        if attribute.local || attribute.scoped || attribute.is_default {
            return Err(SourceCheckError::Scope {
                file,
                command,
                offset,
                message: "instance erasure has no registration kind".into(),
            });
        }
        if attribute.declarations.len() > 4096 {
            return Err(SourceCheckError::Limit {
                resource: "instance erasure declarations",
                limit: 4096,
            });
        }
        scopes
            .erase_instance_attribute(
                engine.environment(),
                public.as_ref().map(|world| world.engine().environment()),
                &attribute.declarations,
            )
            .map_err(|error| error.into_source(file, command, offset))?;
        return Ok(Outcome::Complete(Vec::new()));
    }
    // Local transparency belongs to the lexical scope, including a private
    // module body's scope. It must never be published as a public journal
    // suffix. The same handler validates all names before replacing the scope.
    if matches!(
        &control,
        ScopeCommand::Reducibility(attribute)
            if attribute.scope == fln_parse::command_scope::reducibility::AttributeScope::Local
    ) {
        return apply_control_command(
            engine,
            &mut scopes.current,
            file_base,
            control,
            limits,
            position,
            options,
        );
    }
    // `attribute [local instance] x`: selected until the enclosing scope ends, as a `local
    // instance` declaration is; nothing is written to the persistent registration journal.
    if let ScopeCommand::Instance(attribute) = &control
        && attribute.local
    {
        let (file, command, offset) = position;
        scopes
            .local_instance_attribute(
                engine.environment(),
                public.as_ref().map(|world| world.engine().environment()),
                &attribute.declarations,
                attribute.priority,
            )
            .map_err(|message| SourceCheckError::Scope {
                file,
                command,
                offset,
                message,
            })?;
        return Ok(Outcome::Complete(Vec::new()));
    }
    if !matches!(
        control,
        ScopeCommand::Variable(_)
            | ScopeCommand::OmitBinders(_)
            | ScopeCommand::InitQuot
            | ScopeCommand::Instance(_)
            | ScopeCommand::Reducibility(_)
            | ScopeCommand::Executable(_)
            | ScopeCommand::Symm(_)
            | ScopeCommand::Ext(_)
            | ScopeCommand::Grind(_)
            | ScopeCommand::CustomEliminator(_)
            | ScopeCommand::GrindPattern(_)
            | ScopeCommand::ConstructorElims(_)
            | ScopeCommand::Simp(_)
    ) {
        scopes
            .check_limits(&control)
            .map_err(|(resource, limit)| SourceCheckError::Limit { resource, limit })?;
        let (file, command, offset) = position;
        let namespace_command = matches!(control, ScopeCommand::Namespace(_));
        let transitioned = if let Some(public) = public.as_ref() {
            scopes.transition_worlds(
                control,
                engine.environment(),
                Some(public.engine().environment()),
            )
        } else {
            scopes.transition(control, engine.environment())
        };
        transitioned.map_err(|error| error.into_source(file, command, offset))?;
        if namespace_command {
            let register = |env: &Environment| {
                fln_elab::namespaces::register_source(env, &scopes.current.namespace).map_err(
                    |error| {
                        scopes::TransitionError::Registry(error).into_source(file, command, offset)
                    },
                )
            };
            if let Some(public) = public {
                let mut next = public.engine().clone();
                next.environment = register(next.environment())?;
                return match public
                    .publish(engine, next, Vec::new(), &scopes.public_scope(), options)
                    .map_err(|error| {
                        command_error(file, command, fln_parse::BytePos(offset), error)
                    })? {
                    Outcome::Complete(next) => {
                        *engine = next;
                        Ok(Outcome::Complete(Vec::new()))
                    }
                    Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
                };
            }
            engine.environment = register(engine.environment())?;
        }
        return Ok(Outcome::Complete(Vec::new()));
    }
    // Plain tags are global metadata on their targets, independent of the current
    // section's visibility. Stage every target first, splitting public and
    // private owners so a mixed command neither drops public tags nor exports
    // private names. Public suffixes are replayed only after all names validate.
    if let (ScopeCommand::Executable(syntax), Some(public)) = (&control, public.as_deref_mut()) {
        use fln_elab::source::scope::executable::{self, Attribute};
        let (file, command, offset) = position;
        let frontend = |error| {
            command_error(
                file,
                command,
                fln_parse::BytePos(offset),
                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(error)),
            )
        };
        let (rows, names) = executable::command(syntax, file_base).map_err(frontend)?;
        if rows
            .iter()
            .all(|row| row.is_tag() || matches!(row, Attribute::Extern(_)))
        {
            let mut private_next = engine.clone();
            let mut public_next = public.engine().clone();
            for requested in names {
                let name = executable::resolve(engine.environment(), &scopes.current, &requested)
                    .map_err(frontend)?
                    .ok_or_else(|| SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: format!(
                            "unknown attribute declaration `{}`",
                            requested.to_display_string()
                        ),
                    })?;
                if file_base.contains(&name)
                    && rows.iter().any(|row| !row.permits_imported_target())
                {
                    return Err(SourceCheckError::Scope {
                        file,
                        command,
                        offset,
                        message: "executable attributes cannot modify imported declarations".into(),
                    });
                }
                let target = if public_next.environment().contains(&name) {
                    &mut public_next
                } else {
                    &mut private_next
                };
                target.environment =
                    executable::apply(target.environment(), &scopes.current, &name, &rows, true)
                        .map_err(frontend)?;
            }
            return match public
                .publish(
                    &private_next,
                    public_next,
                    Vec::new(),
                    &scopes.public_scope(),
                    options,
                )
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
            {
                Outcome::Complete(next) => {
                    *engine = next;
                    Ok(Outcome::Complete(Vec::new()))
                }
                Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
            };
        }
    }
    // Global default attributes export according to each candidate's visibility,
    // including commands written in a private section or mixing both worlds.
    if !scopes.current.exports_declaration()
        && let (ScopeCommand::Instance(attribute), Some(public)) = (&control, public.as_deref_mut())
        && attribute.is_default
    {
        let (file, command, offset) = position;
        let next = instance_attributes::apply(
            engine.environment(),
            &scopes.current,
            attribute.clone(),
            file,
            command,
            offset,
        )?;
        return match public
            .publish_default_attributes(engine, next)
            .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
        {
            Outcome::Complete(next) => {
                *engine = next;
                Ok(Outcome::Complete(Vec::new()))
            }
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        };
    }
    // Quotient primitives enter both worlds even in a module's default-private
    // section. Their canonical root names are never namespace-prefixed or
    // abstracted over section variables (Environment.addDeclCore at the pin).
    let init_quot = matches!(control, ScopeCommand::InitQuot);
    let Some(public) = public.filter(|_| init_quot || scopes.current.exports_declaration()) else {
        return apply_control_command(
            engine,
            &mut scopes.current,
            file_base,
            control,
            limits,
            position,
            options,
        );
    };
    let mut scope = scopes.public_scope();
    if init_quot {
        scope.public_declarations = true;
        scope.expose_definitions = true;
    }
    let mut next = public.engine().clone();
    let admissions = match apply_control_command(
        &mut next,
        &mut scope,
        public.file_base(),
        control,
        limits,
        position,
        options,
    )? {
        Outcome::Complete(admissions) => admissions,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let (file, command, offset) = position;
    let declarations = admissions
        .iter()
        .map(|admitted| admitted.declaration.clone())
        .collect();
    match public
        .publish(engine, next, declarations, &scope, options)
        .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
    {
        Outcome::Complete(next) => {
            *engine = next;
            // Variable declarations are the only material control with a
            // lexical effect. Preserve the private journal's activation anchor.
            if !init_quot {
                scopes.current.variables = scope.variables;
            }
        }
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    }
    Ok(Outcome::Complete(admissions))
}

/// A read-only view before a written command. An editor observation can use
/// earlier declarations and the current grammar, never later admissions.
pub(crate) struct CommandPrefix<'a> {
    start: fln_parse::BytePos,
    command: &'a [u8],
    engine: &'a Engine,
    public: Option<&'a Engine>,
    scopes: &'a scopes::Scopes,
    grammar: &'a grammar::SourceGrammar,
}

impl Engine {
    /// Check ordered, import-free declarations with native namespace, section,
    /// open and universe scopes. File boundaries restore source scope; checked
    /// declarations survive. Earlier declarations are available later. Imports,
    /// evaluation and queries are not silently ignored: the parser refuses them.
    /// Limits apply across the batch; each kernel check uses the supplied budget.
    pub fn check_source_files(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: SourceCheckLimits,
    ) -> Result<Outcome<SourceFileCheck>, SourceCheckError> {
        self.check_source_files_recording(
            sources,
            options,
            limits,
            None,
            None,
            None,
            &[],
            None,
            None,
            None,
            false,
            None,
            None,
        )
    }

    /// Check ordered, import-free declarations using up to `jobs` worker threads
    /// for contiguous runs of effect-free declarations via
    /// [`crate::parallel_elab::check_source_definitions_parallel`].
    /// Schedule-independent by construction (FL-INV-01).
    pub fn check_source_files_with_jobs(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: SourceCheckLimits,
        jobs: usize,
    ) -> Result<Outcome<SourceFileCheck>, SourceCheckError> {
        self.check_source_files(sources, options, limits.with_worker_threads(jobs))
    }

    // Module imports record only the candidates that survived ordinary admission.
    // The optional recorder is private and never returned on a failed batch.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_source_files_recording(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: SourceCheckLimits,
        mut declarations: Option<&mut Vec<Declaration>>,
        private_module: Option<&Name>,
        source_module: Option<&Name>,
        import_all_modules: &[Name],
        mut public: Option<&mut modules::visibility::PublicWorld<'_>>,
        original_source: Option<(&[u8], fln_parse::BytePos)>,
        mut macros: Option<&mut crate::imported_macros::source::FileSession<'_>>,
        check_compiler_prerequisites: bool,
        cancellation: Option<&dyn crate::CancellationProbe>,
        mut observe: Option<&mut dyn FnMut(CommandPrefix<'_>)>,
    ) -> Result<Outcome<SourceFileCheck>, SourceCheckError> {
        if cancellation.is_some_and(crate::CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-check/before-commands",
            )));
        }
        if let Some(reason) = macros.as_deref().and_then(|session| session.cancelled()) {
            return Ok(Outcome::Inconclusive(reason));
        }
        if sources.is_empty() {
            return Err(SourceCheckError::EmptyInput);
        }
        if sources.len() > limits.max_commands {
            return Err(SourceCheckError::Limit {
                resource: "commands",
                limit: limits.max_commands,
            });
        }
        let mut bytes = 0_usize;
        for source in sources {
            bytes = bytes
                .checked_add(source.len())
                .filter(|n| *n <= limits.max_bytes)
                .ok_or(SourceCheckError::Limit {
                    resource: "source bytes",
                    limit: limits.max_bytes,
                })?;
        }
        let base_logical_root = self.logical_root(options);
        let mut engine = self.clone();
        let mut count = 0;
        // Commands before this index run one at a time.
        let mut source_order_until = 0;
        let mut theorems = 0;
        let mut final_scope = engine.source_scope_with_options(options);
        for (file, source) in sources.iter().enumerate() {
            let (original, source_offset) =
                original_source.unwrap_or((source, fln_parse::BytePos(0)));
            let site = source_site(original)
                .map_err(|error| command_error(file, count, fln_parse::BytePos(0), error))?;
            // Global reducibility attributes may change only definitions authored
            // in this file, never declarations supplied by its predecessor.
            let file_base = engine.environment.clone();
            let mut scopes = scopes::Scopes::new(&engine, options);
            scopes.current.private_module = private_module.cloned();
            scopes.current.source_module = source_module.cloned();
            scopes.current.import_all_modules = import_all_modules.to_vec();
            if let Some(session) = macros.as_deref() {
                scopes.set_imported_macros(session.registry());
            }
            // The syntax this file declares extends the grammar of what follows it.
            let grammar_header = if private_module.is_some() {
                original_source
                    .map(|(source, _)| modules::parse_source_header(source))
                    .transpose()
                    .map_err(|error| {
                        command_error(
                            file,
                            count,
                            fln_parse::BytePos(0),
                            EngineExecutionError::Frontend(NatDefinitionFrontendError::Parse(
                                error,
                            )),
                        )
                    })?
            } else {
                None
            };
            let mut grammar = grammar::SourceGrammar::for_engine_with_parsers(
                &engine,
                source_module,
                private_module.is_some(),
                private_module.is_some()
                    && grammar_header
                        .as_ref()
                        .is_none_or(|header| !header.module_system || header.prelude),
                grammar_header
                    .as_ref()
                    .map_or(&[], |header| header.imports.as_slice()),
                macros.as_deref().map(|session| session.parsers()),
            )
            .map_err(|error| command_error(file, count, fln_parse::BytePos(0), error))?;
            if let Some(session) = macros.as_deref() {
                grammar.bind_imported_macros(&session.registry());
            }
            grammar.extend_scopes(&mut scopes);
            grammar
                .reserve_section_captures(&mut scopes.current.variables)
                .map_err(|error| command_error(file, count, fln_parse::BytePos(0), error))?;
            let commands = grammar.enter(|| partition_commands(source, file, count))?;
            if commands.len() > limits.max_commands.saturating_sub(count) {
                return Err(SourceCheckError::Limit {
                    resource: "commands",
                    limit: limits.max_commands,
                });
            }
            // A work list rather than a plain loop: `open A in <command>` expands in place to
            // the pin's `section open A <command> end`, whose scope steps are not commands of
            // their own (they neither count nor run elaboration).
            let mut queue: std::collections::VecDeque<SourceStep<'_>> = commands
                .into_iter()
                .map(|command| SourceStep::Command(command, true))
                .collect();
            while let Some(step) = queue.pop_front() {
                if cancellation.is_some_and(crate::CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "source-check/command",
                    )));
                }
                if let Some(reason) = macros.as_deref().and_then(|session| session.cancelled()) {
                    return Ok(Outcome::Inconclusive(reason));
                }
                let ((start, command), top_level) = match step {
                    SourceStep::Command(command, top_level) => (command, top_level),
                    SourceStep::Scope(start, transition) => {
                        if let Some(session) = macros.as_deref() {
                            session
                                .check_native_control(
                                    scopes.imported_macros().expect("imported macro file scope"),
                                    &transition,
                                )
                                .map_err(|error| SourceCheckError::ImportedMacro {
                                    file,
                                    command: count,
                                    offset: start.0,
                                    error: Box::new(error),
                                })?;
                        }
                        grammar.observe(&transition);
                        scopes
                            .check_limits(&transition)
                            .map_err(|(resource, limit)| SourceCheckError::Limit {
                                resource,
                                limit,
                            })?;
                        scopes
                            .transition_worlds(
                                transition,
                                engine.environment(),
                                public.as_ref().map(|world| world.engine().environment()),
                            )
                            .map_err(|error| error.into_source(file, count, start.0))?;
                        continue;
                    }
                };
                scopes.current.source_site =
                    Some(site.at_offset(fln_parse::BytePos(source_offset.0 + start.0)));
                if top_level && let Some(observe) = observe.as_deref_mut() {
                    observe(CommandPrefix {
                        start,
                        command,
                        engine: &engine,
                        public: public.as_deref().map(|world| world.engine()),
                        scopes: &scopes,
                        grammar: &grammar,
                    });
                }
                if let Some(session) = macros.as_deref_mut() {
                    session.set_templates(
                        grammar
                            .templates()
                            .map_err(|error| command_error(file, count, start, error))?,
                    );
                }
                let control =
                    grammar.enter(|| parse_control_command(command, start, file, count))?;
                if matches!(
                    control,
                    Some(fln_parse::command_scope::ScopeCommand::Trivia)
                ) {
                    continue;
                }
                if top_level && let Some(session) = macros.as_deref_mut() {
                    match grammar.enter(|| session.observe_top_level_command(command)) {
                        Outcome::Complete(()) => {}
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                }
                if control.is_none()
                    && top_level
                    && limits.worker_threads > 1
                    && public.is_none()
                    && private_module.is_none()
                    && source_module.is_none()
                    && cancellation.is_none()
                    && macros.is_none()
                    && !grammar.has_declared_syntax()
                    && scopes.is_default_scope(&engine, options)
                    && !source_records::may_name_equation_theorems(command)
                    && count >= source_order_until
                    && let Some(first_name) =
                        grammar.enter(|| crate::parallel_elab::is_declaration_only_source(command))
                {
                    let mut batch_sources: Vec<&[u8]> = vec![command];
                    let mut seen_names = std::collections::BTreeSet::new();
                    seen_names.insert(first_name);
                    let mut extra = 0usize;
                    while let Some(SourceStep::Command((next_start, next_cmd), true)) =
                        queue.get(extra)
                    {
                        if grammar
                            .enter(|| {
                                parse_control_command(
                                    next_cmd,
                                    *next_start,
                                    file,
                                    count + 1 + extra,
                                )
                            })
                            .ok()
                            .flatten()
                            .is_some()
                        {
                            break;
                        }
                        if source_records::may_name_equation_theorems(next_cmd) {
                            break;
                        }
                        let Some(next_name) = grammar
                            .enter(|| crate::parallel_elab::is_declaration_only_source(next_cmd))
                        else {
                            break;
                        };
                        if !seen_names.insert(next_name) {
                            break;
                        }
                        batch_sources.push(next_cmd);
                        extra += 1;
                    }
                    if batch_sources.len() >= 2 {
                        match grammar.enter(|| {
                            crate::parallel_elab::check_source_definitions_parallel_with_declarations(
                                &engine,
                                &batch_sources,
                                options,
                                limits.worker_threads,
                                limits.admission,
                            )
                        }) {
                            Ok(Outcome::Complete(Some((checked, admitted_decls)))) => {
                                for _ in 0..extra {
                                    queue.pop_front();
                                }
                                theorems += admitted_decls
                                    .iter()
                                    .filter(|decl| matches!(decl, Declaration::Thm(_)))
                                    .count();
                                for decl in admitted_decls {
                                    scopes.admitted(&decl);
                                    if let Some(journal) = declarations.as_deref_mut() {
                                        journal.push(decl);
                                    }
                                }
                                engine = checked.engine;
                                count += batch_sources.len();
                                continue;
                            }
                            Ok(Outcome::Inconclusive(reason)) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Ok(Outcome::InternalFault(fault)) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                            // Fall back to ordinary sequential execution so
                            // error coordinates and messages stay bit-identical.
                            // The whole batch goes, or its tail would be tried
                            // again after every command.
                            Ok(Outcome::Complete(None)) | Err(_) => {
                                source_order_until = count + batch_sources.len();
                            }
                        }
                    }
                }
                if let Some(control) = control {
                    if let Some(session) = macros.as_deref() {
                        session
                            .check_native_control(
                                scopes.imported_macros().expect("imported macro file scope"),
                                &control,
                            )
                            .map_err(|error| SourceCheckError::ImportedMacro {
                                file,
                                command: count,
                                offset: start.0,
                                error: Box::new(error),
                            })?;
                    }
                    if let fln_parse::command_scope::ScopeCommand::In { head, body } = control {
                        for step in in_command_steps(start, command, head, body)
                            .into_iter()
                            .rev()
                        {
                            queue.push_front(step);
                        }
                        continue;
                    }
                    let expanded = match control {
                        fln_parse::command_scope::ScopeCommand::OpenIn {
                            names,
                            scoped,
                            body,
                        } => Ok((
                            if scoped {
                                fln_parse::command_scope::ScopeCommand::OpenScoped(names)
                            } else {
                                fln_parse::command_scope::ScopeCommand::Open(names)
                            },
                            body,
                        )),
                        fln_parse::command_scope::ScopeCommand::SetOptionIn {
                            name,
                            value,
                            body,
                        } => Ok((
                            fln_parse::command_scope::ScopeCommand::SetOption { name, value },
                            body,
                        )),
                        // A check-only pass prints nothing, so it cannot judge a guard's
                        // messages: a non-answer, not an unjudged acceptance.
                        fln_parse::command_scope::ScopeCommand::GuardMsgs { .. } => {
                            return Err(SourceCheckError::Command {
                                file,
                                command: count,
                                offset: start.0,
                                error: Box::new(EngineExecutionError::NotImplemented {
                                    feature: "`#guard_msgs` outside the `lean` front door",
                                }),
                            });
                        }
                        other => Err(other),
                    };
                    let control = match expanded {
                        Ok((scope, body)) => {
                            for step in in_steps(start, command, scope, body).into_iter().rev() {
                                queue.push_front(step);
                            }
                            continue;
                        }
                        Err(control) => control,
                    };
                    let control = if let Some(session) = macros.as_deref_mut() {
                        match session.expand_control(
                            &engine,
                            scopes.imported_macros().expect("imported macro file scope"),
                            command,
                            control,
                            &scopes.current,
                        ) {
                            Outcome::Complete(Ok(control)) => control,
                            Outcome::Complete(Err(error)) => {
                                return Err(SourceCheckError::ImportedMacro {
                                    file,
                                    command: count,
                                    offset: start.0,
                                    error: Box::new(error),
                                });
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
                    grammar.observe(&control);
                    match apply_module_control_command(
                        &mut engine,
                        &mut scopes,
                        &file_base,
                        control,
                        limits.admission,
                        (file, count, start.0),
                        public.as_deref_mut(),
                        options,
                    )? {
                        Outcome::Complete(admissions) => {
                            theorems += admissions
                                .iter()
                                .filter(|row| matches!(row.declaration, Declaration::Thm(_)))
                                .count();
                            for admitted in admissions {
                                scopes.admitted(&admitted.declaration);
                                if let Some(journal) = declarations.as_deref_mut() {
                                    journal.push(admitted.declaration);
                                }
                            }
                        }
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                    count += 1;
                    continue;
                }
                // Syntax registration also admits its generated parser definition when
                // the checked parser algebra is available in this source world.
                if grammar
                    .declare_checked(
                        &engine,
                        command,
                        grammar::resolver(engine.environment(), &scopes.current),
                        |name| engine.environment().contains(name),
                    )
                    .map_err(|error| command_error(file, count, start, error))?
                {
                    if let Some(session) = macros.as_deref() {
                        session
                            .check_native_syntax_declaration(
                                scopes.imported_macros().expect("imported macro file scope"),
                            )
                            .map_err(|error| SourceCheckError::ImportedMacro {
                                file,
                                command: count,
                                offset: start.0,
                                error: Box::new(error),
                            })?;
                        grammar
                            .export_native()
                            .map_err(|error| command_error(file, count, start, error))?;
                    }
                    let parser_scope = grammar
                        .parser_scope(&scopes.current)
                        .map_err(|error| command_error(file, count, start, error))?;
                    match grammar
                        .admit_parser(&engine, options, limits.admission, &parser_scope)
                        .map_err(|error| command_error(file, count, start, error))?
                    {
                        Outcome::Complete(Some(admitted)) => {
                            if grammar.exports_parser() {
                                let Some(public) = public.as_deref_mut() else {
                                    return Err(command_error(
                                        file,
                                        count,
                                        start,
                                        EngineExecutionError::UnexpectedPublication {
                                            detail: "a module parser requires its checked public predecessor",
                                        },
                                    ));
                                };
                                let mut public_scope = scopes.public_scope();
                                public_scope.expose_definitions = parser_scope.expose_definitions;
                                match public
                                    .admit_parser_interface(
                                        &engine,
                                        &admitted,
                                        &public_scope,
                                        options,
                                        limits.admission,
                                    )
                                    .map_err(|error| command_error(file, count, start, error))?
                                {
                                    Outcome::Complete(()) => {}
                                    Outcome::Inconclusive(reason) => {
                                        return Ok(Outcome::Inconclusive(reason));
                                    }
                                    Outcome::InternalFault(fault) => {
                                        return Ok(Outcome::InternalFault(fault));
                                    }
                                }
                            }
                            for row in &admitted.admissions {
                                scopes.admitted(&row.declaration);
                                if let Some(journal) = declarations.as_deref_mut() {
                                    journal.push(row.declaration.clone());
                                }
                            }
                            engine = admitted.engine;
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
                    count += 1;
                    continue;
                }
                let expanded = if let Some(session) = macros.as_deref_mut() {
                    let parsed = match grammar.enter(|| {
                        session.expand_command(
                            &engine,
                            scopes.imported_macros().expect("imported macro file scope"),
                            command,
                            &scopes.current,
                        )
                    }) {
                        Outcome::Complete(Ok(parsed)) => parsed,
                        Outcome::Complete(Err(error)) => {
                            return Err(SourceCheckError::ImportedMacro {
                                file,
                                command: count,
                                offset: start.0,
                                error: Box::new(error),
                            });
                        }
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    Some(parsed)
                } else {
                    let deriving = grammar
                        .enter(|| source_records::parse_deriving_command(command))
                        .map_err(|error| command_error(file, count, start, error))?
                        .map(|parsed| {
                            source_records::ScopedCommandSyntax::Deriving(parsed.syntax().clone())
                        });
                    if deriving.is_some() {
                        deriving
                    } else {
                        grammar
                            .enter(|| source_records::parse_native_command_macro(command))
                            .map_err(|error| command_error(file, count, start, error))?
                    }
                };
                let mut scope = if public.is_some() {
                    if let Some(parsed) = &expanded {
                        // A macro may change declaration modifiers. Choose the
                        // checking and export worlds from its exact result,
                        // with each world's own instance activation chronology.
                        let (mut scope, targets) = match parsed {
                            source_records::ScopedCommandSyntax::Deriving(syntax) => {
                                fln_elab::source::deriving::prepare_existing(
                                    syntax,
                                    engine.environment(),
                                    limits.admission.kernel,
                                    &scopes.current,
                                )
                                .map(|request| (request.scope, request.targets))
                            }
                            source_records::ScopedCommandSyntax::Mutual(members) => scopes
                                .current
                                .for_mutual_declarations(members)
                                .map(|scope| (scope, Vec::new())),
                            source_records::ScopedCommandSyntax::Example(parsed) => scopes
                                .current
                                .for_declaration(parsed.syntax())
                                .map(|scope| (scope, Vec::new())),
                            source_records::ScopedCommandSyntax::Definition(parsed) => scopes
                                .current
                                .for_declaration(parsed.syntax())
                                .map(|scope| (scope, Vec::new())),
                        }
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)
                        .map_err(|error| command_error(file, count, start, error))?;
                        scope.meta_declarations |= modules::phase::derives_meta(
                            engine.environment(),
                            &targets,
                            crate::IngressLimits::default(),
                        )
                        .map_err(|error| command_error(file, count, start, error))?;
                        if scope.exports_declaration() {
                            scope.instance_scopes = scopes.public_scope().instance_scopes;
                        }
                        scope
                    } else {
                        grammar
                            .enter(|| scopes.command_scope(command))
                            .map_err(EngineExecutionError::Frontend)
                            .map_err(|error| command_error(file, count, start, error))?
                    }
                } else {
                    scopes.current.clone()
                };
                if let Some(session) = macros.as_deref_mut() {
                    match session.bind_tactics(
                        scopes.imported_macros().expect("imported macro file scope"),
                        command,
                        &mut scope,
                    ) {
                        Outcome::Complete(Ok(())) => {}
                        Outcome::Complete(Err(error)) => {
                            return Err(SourceCheckError::ImportedMacro {
                                file,
                                command: count,
                                offset: start.0,
                                error: Box::new(error),
                            });
                        }
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                }
                let exported = scope.exports_declaration() && public.is_some();
                let deriving = matches!(
                    expanded,
                    Some(source_records::ScopedCommandSyntax::Deriving(_))
                );
                let (mut next, mut admitted) = if let Some(parsed) = expanded {
                    let admitted = if let Some(public) = public.as_deref_mut() {
                        if exported {
                            public.admit_command_syntax(
                                &engine,
                                command,
                                parsed,
                                options,
                                limits.admission,
                                &scope,
                                &scopes.current,
                                &file_base,
                            )
                        } else {
                            public
                                .admit_private_command_syntax(
                                    &engine,
                                    command,
                                    parsed,
                                    options,
                                    limits.admission,
                                    &scope,
                                    &file_base,
                                )
                                .map(|outcome| {
                                    outcome.map_complete(|result| (result.engine, result.admission))
                                })
                        }
                    } else {
                        engine
                            .admit_scoped_command_syntax_with_base(
                                command,
                                parsed,
                                options,
                                limits.admission,
                                &scope,
                                Some(&file_base),
                            )
                            .map(|outcome| {
                                outcome.map_complete(|admitted| (admitted.engine.clone(), admitted))
                            })
                    };
                    match admitted.map_err(|error| {
                        command_error_in_scope(
                            file,
                            count,
                            start,
                            error,
                            engine.environment(),
                            &scope,
                        )
                    })? {
                        Outcome::Complete(result) => result,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else if exported {
                    match grammar
                        .enter(|| {
                            public
                                .as_deref_mut()
                                .expect("public module receipt")
                                .admit_command(
                                    &engine,
                                    command,
                                    options,
                                    limits.admission,
                                    &scope,
                                    &scopes.current,
                                    &file_base,
                                )
                        })
                        .map_err(|error| {
                            command_error_in_scope(
                                file,
                                count,
                                start,
                                error,
                                engine.environment(),
                                &scope,
                            )
                        })? {
                        Outcome::Complete(result) => result,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else if source_records::may_name_equation_theorems(command)
                    && let Some(public) = public.as_deref_mut()
                {
                    match grammar
                        .enter(|| {
                            public.admit_private_command(
                                &engine,
                                command,
                                options,
                                limits.admission,
                                &scope,
                                &file_base,
                                None,
                            )
                        })
                        .map_err(|error| {
                            command_error_in_scope(
                                file,
                                count,
                                start,
                                error,
                                engine.environment(),
                                &scope,
                            )
                        })? {
                        Outcome::Complete(result) => (result.engine, result.admission),
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else {
                    match grammar
                        .enter(|| {
                            engine.admit_source_command_in_scope_with_base(
                                command,
                                options,
                                limits.admission,
                                &scope,
                                Some(&file_base),
                            )
                        })
                        .map_err(|error| {
                            command_error_in_scope(
                                file,
                                count,
                                start,
                                error,
                                engine.environment(),
                                &scope,
                            )
                        })? {
                        Outcome::Complete(admitted) => (admitted.engine.clone(), admitted),
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                };
                match modules::phase::record_command(
                    public.as_deref_mut(),
                    &mut next,
                    &mut admitted,
                    deriving,
                    &scope,
                    options,
                )
                .map_err(|error| command_error(file, count, start, error))?
                {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
                if check_compiler_prerequisites {
                    let noncomputable = crate::runtime::check_source_compiler_prerequisites(
                        next.environment(),
                        &admitted,
                        crate::IngressLimits::default(),
                        scope.noncomputable_section,
                    )
                    .map_err(|error| command_error(file, count, start, error))?;
                    if !noncomputable.is_empty() {
                        if exported && let Some(public) = public.as_deref_mut() {
                            // Preserve the checked public/private split, mirroring
                            // `evaluate_source_program` (`crates/fln/src/lib.rs`).
                            let mut tagged_public = public.engine().clone();
                            for &declaration in &noncomputable {
                                tagged_public.environment = source_records::tag_noncomputable(
                                    &tagged_public,
                                    &admitted.admissions[declaration].declaration,
                                    &Name::anonymous(),
                                    &scope,
                                )
                                .map_err(|error| command_error(file, count, start, error))?;
                            }
                            next = match public
                                .publish(&next, tagged_public, Vec::new(), &scope, options)
                                .map_err(|error| command_error(file, count, start, error))?
                            {
                                Outcome::Complete(engine) => engine,
                                Outcome::Inconclusive(reason) => {
                                    return Ok(Outcome::Inconclusive(reason));
                                }
                                Outcome::InternalFault(fault) => {
                                    return Ok(Outcome::InternalFault(fault));
                                }
                            };
                        } else {
                            for &declaration in &noncomputable {
                                next.environment = source_records::tag_noncomputable(
                                    &next,
                                    &admitted.admissions[declaration].declaration,
                                    &Name::anonymous(),
                                    &scope,
                                )
                                .map_err(|error| command_error(file, count, start, error))?;
                            }
                        }
                    }
                }
                theorems += admitted
                    .admissions
                    .iter()
                    .filter(|row| matches!(row.declaration, Declaration::Thm(_)))
                    .count();
                scopes
                    .admitted_batch(
                        &admitted,
                        next.environment(),
                        public
                            .as_deref()
                            .filter(|_| exported)
                            .map(|world| world.engine().environment()),
                    )
                    .map_err(|error| error.into_source(file, count, start.0))?;
                for row in &admitted.admissions {
                    if let Some(journal) = declarations.as_deref_mut() {
                        journal.push(row.declaration.clone());
                    }
                }
                engine = next;
                count += 1;
            }
            if let Some(public) = public.as_deref_mut() {
                public.retain_scope(scopes.public_scope());
            }
            if source_module.is_some() {
                let at = fln_parse::BytePos(source.len());
                if let Some(public) = public.as_deref_mut() {
                    match public
                        .publish_grammar(&engine, &grammar)
                        .map_err(|error| command_error(file, count, at, error))?
                    {
                        Outcome::Complete(next) => engine = next,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else {
                    engine.environment = grammar
                        .record(engine.environment())
                        .map_err(|error| command_error(file, count, at, error))?;
                }
            }
            final_scope = scopes.current;
        }
        if let Some(reason) = macros.as_deref().and_then(|session| session.cancelled()) {
            return Ok(Outcome::Inconclusive(reason));
        }
        Ok(Outcome::Complete(SourceFileCheck {
            result_logical_root: engine.logical_root(options),
            engine,
            files: sources.len(),
            commands: count,
            theorems,
            base_logical_root,
            scope: final_scope,
        }))
    }
}

/// Refuse a source batch that no environment could make parseable, before any
/// environment exists.
///
/// Runs every parser [`Engine::check_source_files`] runs, in the same order
/// and with the same error construction, and skips only elaboration. Each of
/// those parsers reads nothing but the command's bytes, so a refusal here is
/// the refusal the checked path reaches, with the same error. Success proves
/// nothing about elaboration. The checked path elaborates as it goes, so when
/// an earlier command fails elaboration and a later one fails to parse, it
/// reports the elaboration failure while this reports the parse failure;
/// either way the batch is refused.
///
/// Front doors call this before admitting an import closure, so malformed
/// source is refused before any `.olean` is read or checked.
pub fn preflight_source_files(sources: &[&[u8]]) -> Result<(), SourceCheckError> {
    let mut count = 0;
    for (file, source) in sources.iter().enumerate() {
        let mut grammar = grammar::SourceGrammar::implicit_init();
        for (mut start, mut command) in grammar.enter(|| partition_commands(source, file, count))? {
            // `open A in <command>`: the inner command is parsed as the checked path parses
            // it, at its own offset; the open itself is one command with it.
            loop {
                match grammar.enter(|| parse_control_command(command, start, file, count))? {
                    Some(fln_parse::command_scope::ScopeCommand::Trivia) => {}
                    Some(
                        fln_parse::command_scope::ScopeCommand::OpenIn { body, .. }
                        | fln_parse::command_scope::ScopeCommand::SetOptionIn { body, .. }
                        | fln_parse::command_scope::ScopeCommand::GuardMsgs { body, .. }
                        | fln_parse::command_scope::ScopeCommand::In { body, .. },
                    ) => {
                        start = fln_parse::BytePos(start.0 + body);
                        command = &command[body..];
                        continue;
                    }
                    Some(scope) => {
                        grammar.observe(&scope);
                        count += 1;
                    }
                    None => {
                        // A syntax declaration is registered, not parsed as a declaration;
                        // with no environment yet, its precheck is the checked path's.
                        let declared = grammar
                            .preflight_declaration(command)
                            .map_err(|error| command_error(file, count, start, error))?;
                        if !declared {
                            grammar
                                .enter(|| crate::source_records::parse_scoped_command(command))
                                .map_err(|error| command_error(file, count, start, error))?;
                        }
                        count += 1;
                    }
                }
                break;
            }
        }
    }
    Ok(())
}

/// [`preflight_source_files`] for one source module, reporting header and body
/// failures, and body positions relative to the whole module, exactly as
/// [`Engine::check_source_modules`] does.
pub fn preflight_source_module(
    module: &Name,
    source: &[u8],
) -> Result<(), modules::SourceModuleCheckError> {
    let header = modules::parse_source_header(source).map_err(|error| {
        modules::SourceModuleCheckError::Header {
            module: module.clone(),
            error,
        }
    })?;
    modules::validate_source_header(module, &header)?;
    let body = &source[header.body_start.0..];
    if body.is_empty() {
        return Ok(());
    }
    preflight_source_files(&[body]).map_err(|mut error| {
        if let SourceCheckError::Scope { offset, .. } | SourceCheckError::Command { offset, .. } =
            &mut error
        {
            *offset = offset.saturating_add(header.body_start.0);
        }
        modules::SourceModuleCheckError::Source {
            module: module.clone(),
            error,
        }
    })
}

/// One unit of a source file's command loop: a command's own bytes at its offset, or a scope
/// transition that an enclosing command implies.
enum SourceStep<'source> {
    Command((fln_parse::BytePos, &'source [u8]), bool),
    Scope(fln_parse::BytePos, fln_parse::command_scope::ScopeCommand),
}

/// `open A in <command>` as the pin's `Command.in` macro elaborates it: `section`, `open A`,
/// the command, `end`. The command keeps its true offset in the file.
/// The same macro serves `set_option o v in <command>`, with `set_option o v` as `scope`.
fn in_steps<'source>(
    start: fln_parse::BytePos,
    command: &'source [u8],
    scope: fln_parse::command_scope::ScopeCommand,
    body: usize,
) -> [SourceStep<'source>; 4] {
    use fln_parse::command_scope::ScopeCommand;
    [
        SourceStep::Scope(start, ScopeCommand::Section(None)),
        SourceStep::Scope(start, scope),
        SourceStep::Command(
            (fln_parse::BytePos(start.0 + body), &command[body..]),
            false,
        ),
        SourceStep::Scope(start, ScopeCommand::End(None)),
    ]
}

/// `<head> in <body>` (`Lean.Parser.Command.in`): the pin's `section <head> <body> end`, each
/// command at its own offset.
fn in_command_steps<'source>(
    start: fln_parse::BytePos,
    command: &'source [u8],
    head: usize,
    body: usize,
) -> [SourceStep<'source>; 4] {
    use fln_parse::command_scope::ScopeCommand;
    [
        SourceStep::Scope(start, ScopeCommand::Section(None)),
        SourceStep::Command((start, &command[..head]), false),
        SourceStep::Command(
            (fln_parse::BytePos(start.0 + body), &command[body..]),
            false,
        ),
        SourceStep::Scope(start, ScopeCommand::End(None)),
    ]
}

fn partition_commands(
    source: &[u8],
    file: usize,
    count: usize,
) -> Result<Vec<(fln_parse::BytePos, &[u8])>, SourceCheckError> {
    let refused = |command, error: fln_parse::NatDefinitionParseError| SourceCheckError::Command {
        file,
        command,
        offset: error.primary_offset().map_or(0, |at| at.0),
        error: Box::new(EngineExecutionError::Frontend(
            DefinitionFrontendError::Parse(error),
        )),
    };
    let commands =
        fln_parse::command_scope::partition(source).map_err(|error| refused(count, error))?;
    for (index, (start, command)) in commands.iter().enumerate() {
        let links = fln_parse::command_scope::refused_documentation_links(command);
        if let Some((at, message)) = links.into_iter().next() {
            let at = fln_parse::BytePos(start.0 + at.0);
            let error = fln_parse::NatDefinitionParseError::DocCommentLink { at, message };
            return Err(refused(count + index, error));
        }
    }
    Ok(commands)
}

fn parse_control_command(
    command: &[u8],
    start: fln_parse::BytePos,
    file: usize,
    count: usize,
) -> Result<Option<fln_parse::command_scope::ScopeCommand>, SourceCheckError> {
    fln_parse::command_scope::parse(command).map_err(|error| SourceCheckError::Command {
        file,
        command: count,
        offset: start
            .0
            .saturating_add(error.primary_offset().map_or(0, |at| at.0)),
        error: Box::new(EngineExecutionError::Frontend(
            DefinitionFrontendError::Parse(error),
        )),
    })
}

fn command_error_in_scope(
    file: usize,
    count: usize,
    start: fln_parse::BytePos,
    mut error: EngineExecutionError,
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
) -> SourceCheckError {
    crate::attach_lean_elaboration_diagnostics(&mut error, env, scope);
    command_error(file, count, start, error)
}

fn command_error(
    file: usize,
    count: usize,
    start: fln_parse::BytePos,
    error: EngineExecutionError,
) -> SourceCheckError {
    SourceCheckError::Command {
        file,
        command: count,
        offset: start
            .0
            .saturating_add(error.primary_source_offset().map_or(0, |at| at.0)),
        error: Box::new(error),
    }
}

#[cfg(test)]
mod classify_tests {
    use super::*;
    use fln_elab::NatDefinitionElabError;
    use fln_elab::source::{SourceInferenceError, TacticError};

    fn wrap(tactic: TacticError) -> EngineExecutionError {
        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(tactic)),
        ))
    }

    #[test]
    fn queued_kernel_stops_keep_their_source_disposition() -> Result<(), String> {
        use fln_elab::constraint::unify::{UnificationBudget, UnificationError};
        use fln_elab::constraint::{ConstraintKind, ConstraintSolveError};
        use fln_elab::txn::ElabTxn;

        let kernel = Budget::for_stack_bytes(1024 * 1024);
        let env = fln_elab::seed::bootstrap_nat_environment(kernel).unwrap();
        let mut txn = ElabTxn::new(env, KVMap::new(), 0);
        let row = txn.postpone(
            ConstraintKind::HasType {
                expr: Expr::lit(Literal::Nat(NatLit::from_u64(7))),
                expected_type: Expr::const_(Name::from_components(["Nat"]), vec![]),
            },
            0,
        );
        let disposition = |reason| {
            let error = EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                NatDefinitionElabError::Inference(SourceInferenceError::Unification(Box::new(
                    reason,
                ))),
            ));
            SourceCheckError::Command {
                file: 0,
                command: 0,
                offset: 0,
                error: Box::new(error),
            }
            .disposition()
        };
        let low = UnificationBudget::new(kernel.narrowed(0, kernel.depth));
        let result = txn.solve_constraints_with(&[row], low, &|| false);
        let Err(ConstraintSolveError::Unification(problem)) = result else {
            return Err(format!("expected a stopped kernel check, got {result:?}"));
        };
        assert!(matches!(
            &problem,
            UnificationError::ConstraintCheck { id, outcome }
                if *id == row && matches!(outcome.as_ref(), Outcome::Inconclusive(_))
        ));
        assert_eq!(disposition(problem), ("inconclusive", false, 3));
        let fault = fln_core::outcome::InternalFault::new("FL-INV-07", "queued check");
        assert_eq!(
            disposition(UnificationError::ConstraintCheck {
                id: row,
                outcome: Box::new(Outcome::InternalFault(fault)),
            }),
            ("internal-fault", false, 4)
        );
        // Exhaustion did not consume the obligation or publish a verdict.
        let report = txn
            .solve_constraints_with(&[row], UnificationBudget::new(kernel), &|| false)
            .unwrap();
        assert_eq!(report.solved, [row]);
        Ok(())
    }

    #[test]
    fn invalid_arithmetic_certificates_are_internal_faults() {
        assert_eq!(
            classify(&wrap(TacticError::ArithmeticInvalidCertificate)),
            ("internal-fault", false, 4)
        );
    }

    #[test]
    fn tactic_capability_gaps_classify_as_nonanswer_exit_5_while_rejections_stay_exit_1() {
        for gap in [
            TacticError::UnsupportedTactic(Name::from_components([
                "Lean", "Parser", "Tactic", "t",
            ])),
            TacticError::AuxLemmaUnsupported("test"),
            TacticError::UnfoldStuckMatch(Name::from_components(["f"])),
            TacticError::SplitMatchUnsupported,
            TacticError::SplitBoundDecision,
            TacticError::SplitDependentCondition,
            TacticError::ConvUnsupported("test"),
            TacticError::SimpSuggestionUnsupported("test"),
            TacticError::SimprocUnsupported("test"),
            TacticError::SimpSetUnsupported("test"),
            TacticError::SimpTraceUnsupported("test"),
            TacticError::ClearNamedPatternEquality,
            TacticError::NoContradiction,
            TacticError::MalformedScript,
        ] {
            assert_eq!(
                classify(&wrap(gap.clone())),
                ("capability", false, 5),
                "tactic gap must classify as capability nonanswer: {gap:?}"
            );
        }

        for rejection in [
            TacticError::ExplicitFailure,
            TacticError::UnsolvedGoals { count: 1 },
            TacticError::RewriteNoMatch,
            TacticError::NoGoals { offset: None },
            TacticError::ConvFailure("pattern was not found".to_owned()),
        ] {
            assert_eq!(
                classify(&wrap(rejection.clone())),
                ("elaboration", false, 1),
                "tactic rejection must keep elaboration exit 1: {rejection:?}"
            );
        }
    }

    #[test]
    fn undecided_elaboration_outcomes_classify_as_nonanswer_exit_5() {
        use fln_elab::constraint::unify::{UnificationDeferred, UnificationError};
        let inference = |reason: SourceInferenceError| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                NatDefinitionElabError::Inference(reason),
            ))
        };
        let deferred = |reason: UnificationDeferred| {
            inference(SourceInferenceError::Unification(Box::new(
                UnificationError::Deferred(reason),
            )))
        };
        // A deferred unification keeps the elaboration class: fln's tests stop at these reasons on
        // programs the pin rejects (`source_delta_inference`, `source_contextual_result_hints`).
        for reason in [
            UnificationDeferred::UnsupportedEquation,
            UnificationDeferred::NotAPattern,
        ] {
            assert_eq!(
                classify(&deferred(reason.clone())),
                ("elaboration", false, 1),
                "{reason:?}"
            );
        }
        for undecided in [
            SourceInferenceError::SyntaxChoiceUndetermined { alternative: 2 },
            SourceInferenceError::OverloadUndetermined {
                name: Name::from_components(["pick"]),
                candidate: Name::from_components(["Q", "Nat", "pick"]),
            },
        ] {
            assert_eq!(
                classify(&inference(undecided.clone())),
                ("capability", false, 5),
                "{undecided:?}"
            );
        }
        // The unifier's own budgets stay resource stops, and a cancellation stays one.
        assert_eq!(
            classify(&inference(SourceInferenceError::Unification(Box::new(
                UnificationError::StepLimit { limit: 1 }
            )))),
            ("resource", false, 3)
        );
        assert_eq!(
            classify(&inference(SourceInferenceError::Unification(Box::new(
                UnificationError::Cancelled
            )))),
            ("cancelled", false, 3)
        );
    }

    #[test]
    fn non_inference_elab_errors_classify_by_fl_inv_07_disposition() {
        let wrap_elab = |error: NatDefinitionElabError| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(error))
        };
        assert_eq!(
            classify(&wrap_elab(NatDefinitionElabError::UnexpectedSyntax {
                expected: "an inlined local without parameters",
            })),
            ("capability", false, 5),
        );
        assert_eq!(
            classify(&wrap_elab(NatDefinitionElabError::InvalidModifier {
                reason: "'unsafe' subsumes 'partial'",
            })),
            ("elaboration", false, 1),
        );
        for fault in [
            NatDefinitionElabError::InvalidGeneratedEvaluationName,
            NatDefinitionElabError::InvalidGeneratedCheckName,
        ] {
            assert_eq!(
                classify(&wrap_elab(fault.clone())),
                ("internal-fault", false, 4),
                "{fault:?}"
            );
        }
        assert_eq!(
            classify(&wrap_elab(NatDefinitionElabError::TooManyParameters)),
            ("resource", false, 3),
        );
        for input in [
            NatDefinitionElabError::AnonymousDeclarationName,
            NatDefinitionElabError::AnonymousReferenceName,
            NatDefinitionElabError::InvalidNaturalLiteral,
            NatDefinitionElabError::InvalidScientificLiteral,
            NatDefinitionElabError::InvalidStringLiteral,
        ] {
            assert_eq!(
                classify(&wrap_elab(input.clone())),
                ("input", false, 1),
                "{input:?}"
            );
        }
    }

    #[test]
    fn parse_errors_classify_by_fl_inv_07_disposition() {
        use fln_parse::builtin_interpreter::{CompileError, ParserFailure, ParserResourceLimit};
        use fln_parse::{BytePos, NatDefinitionExpectation, NatDefinitionParseError};

        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::GeneratedParser {
                at: BytePos(0),
                error: ParserFailure::Syntax {
                    unexpected: "')'".to_owned(),
                    expected: vec!["term".to_owned()],
                    end_at: None,
                },
            }),
            ("input", false, 1),
        );
        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::GeneratedParser {
                at: BytePos(0),
                error: ParserFailure::Recovered {
                    unexpected: "')'".to_owned(),
                    expected: vec!["term".to_owned()],
                    end_at: None,
                },
            }),
            ("input", false, 1),
        );
        let header_err =
            crate::source_check::modules::parse_source_header(b"module\npublic import all Foo\n")
                .unwrap_err();
        assert_eq!(classify_parse_error(&header_err), ("input", false, 1));
        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::Lexical {
                diagnostics: vec![fln_parse::ParseDiagnostic {
                    message: "invalid escape sequence",
                    at: BytePos(0),
                }],
            }),
            ("input", false, 1),
        );

        for nonanswer in [
            NatDefinitionParseError::OutsideSeedGrammar {
                at: BytePos(0),
                expected: NatDefinitionExpectation::DefinitionKeyword,
            },
            NatDefinitionParseError::Lexical {
                diagnostics: vec![fln_parse::ParseDiagnostic {
                    message: "token",
                    at: BytePos(0),
                }],
            },
            NatDefinitionParseError::Source(fln_syntax::source::SourceError::NotUtf8 {
                at: BytePos(0),
            }),
            NatDefinitionParseError::GeneratedParser {
                at: BytePos(0),
                error: ParserFailure::Description(CompileError::UnresolvedDecl(
                    "Test.unsupported".to_owned(),
                )),
            },
        ] {
            assert_eq!(
                classify_parse_error(&nonanswer),
                ("capability", false, 5),
                "{nonanswer:?}"
            );
        }

        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::GeneratedParser {
                at: BytePos(0),
                error: ParserFailure::Resource(ParserResourceLimit::Steps),
            }),
            ("resource", false, 3),
        );
        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::Build(
                fln_parse::build::BuildError::NoSuchToken { index: 0 },
            )),
            ("internal-fault", false, 4),
        );
        assert_eq!(
            classify_parse_error(&NatDefinitionParseError::GeneratedParser {
                at: BytePos(0),
                error: ParserFailure::Boundary,
            }),
            ("internal-fault", false, 4),
        );
    }

    #[test]
    fn elaboration_subset_limits_classify_as_capability_exit_5_while_pin_rules_stay_exit_1() {
        use fln_elab::source::{DerivingError, MatchError, RecursionError};

        let wrap_inf = |reason: SourceInferenceError| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                NatDefinitionElabError::Inference(reason),
            ))
        };

        for capability in [
            SourceInferenceError::Deriving(DerivingError::UnsupportedHandler(
                Name::from_components(["ReflBEq"]),
            )),
            SourceInferenceError::Deriving(DerivingError::UnsupportedFamily(
                Name::from_components(["Expr"]),
            )),
            SourceInferenceError::Recursion(RecursionError::MutualStructuralUnsupported(
                "nested inductive",
            )),
            SourceInferenceError::Recursion(RecursionError::MutualWellFoundedUnsupported(
                "non-Nat measure",
            )),
            SourceInferenceError::Recursion(RecursionError::WellFoundedMeasureRequired),
            SourceInferenceError::Recursion(RecursionError::WellFoundedMeasureSearchFailed),
            SourceInferenceError::Recursion(RecursionError::WellFoundedRelationUnsupported),
            SourceInferenceError::Recursion(RecursionError::WellFoundedMeasureOrderUnsupported),
            SourceInferenceError::Recursion(RecursionError::FixedArgumentConversionUnsupported),
            SourceInferenceError::Match(MatchError::UnsupportedFamily),
            SourceInferenceError::Match(MatchError::UnrefinedIndices),
            SourceInferenceError::Match(MatchError::UnrefinedIndexPattern),
            SourceInferenceError::Match(MatchError::UnsupportedGeneralization),
            SourceInferenceError::Match(MatchError::UnsupportedExplicitMotive),
            SourceInferenceError::Match(MatchError::UnsupportedDefinitionPattern("test")),
            SourceInferenceError::Tactic(TacticError::NoContradiction),
            SourceInferenceError::Tactic(TacticError::MalformedScript),
        ] {
            assert_eq!(
                classify(&wrap_inf(capability.clone())),
                ("capability", false, 5),
                "engine subset stop must classify as capability exit 5: {capability:?}"
            );
        }

        for rejection in [
            SourceInferenceError::Deriving(DerivingError::CannotDerive(Name::from_components([
                "Empty",
            ]))),
            SourceInferenceError::Deriving(DerivingError::CannotDeriveBEq(Name::from_components(
                ["Fn"],
            ))),
            SourceInferenceError::Recursion(RecursionError::NotDecreasing),
            SourceInferenceError::Recursion(RecursionError::TerminationBinderCount {
                bound: 2,
                available: 1,
            }),
            SourceInferenceError::Recursion(RecursionError::StructuralMeasureNotParameter),
            SourceInferenceError::Recursion(RecursionError::StructuralParameterNotInductive),
            SourceInferenceError::Match(MatchError::MissingConstructor),
            SourceInferenceError::Match(MatchError::DuplicateConstructor),
            SourceInferenceError::Match(MatchError::WrongArity),
            SourceInferenceError::Tactic(TacticError::ExplicitFailure),
            SourceInferenceError::Tactic(TacticError::UnsolvedGoals { count: 1 }),
        ] {
            assert_eq!(
                classify(&wrap_inf(rejection.clone())),
                ("elaboration", false, 1),
                "pin elaboration rejection must keep exit 1: {rejection:?}"
            );
        }
    }
}
