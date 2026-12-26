//! Execute source in each module's actual, council-admitted import world.
//! Imported library definitions reach the ordinary native compiler on demand.
//! Source exports retain declarations and metadata; evaluation candidates and
//! scratch queries never become another module's declarations.
use super::*;
use crate::imported_macros::source::FileSession;
use crate::{
    EngineExecutionLimits, EvaluationPresentation, SourceCommandBatchExecution, look_ahead,
};
use std::sync::Arc;

mod artifacts;
mod preflight;
pub use preflight::{CheckedSyntax, preflight_source_library};

pub use artifacts::{SourceArtifactTargets, SourceProgramArtifactError, SourceProgramArtifacts};

pub(super) struct ArtifactCapture<'a> {
    pub additional: &'a [Name],
    pub pending: Vec<Arc<super::artifacts::PendingArtifact>>,
}

/// A presentation callback borrowing one module's completed command observations.
pub(super) type SourceModuleObserver<'observer> = dyn for<'module, 'observation> FnMut(&'module Name, crate::SourceCommandObservation<'observation>)
    + 'observer;

#[derive(Debug, Clone, Copy)]
pub struct SourceProgramLimits {
    pub execution: EngineExecutionLimits,
    pub modules: SourceModuleCheckLimits,
}

impl SourceProgramLimits {
    pub fn new(execution: EngineExecutionLimits) -> Self {
        Self {
            execution,
            modules: SourceModuleCheckLimits::new(SourceCheckLimits::new(execution.admission())),
        }
    }
}

/// A module's own command stream, checked against its exact import context.
#[derive(Debug)]
pub struct SourceModuleExecution {
    pub module: Name,
    pub commands: SourceCommandBatchExecution,
}

/// Dependency-first executions, with a single entry last or several targets
/// in first-visit postorder. Each module has its own
/// base and successor: sibling environments are not a single publication chain.
/// A presentation must inspect every VM exit before exposing buffered output.
#[derive(Debug)]
pub struct SourceProgramExecution {
    pub modules: Vec<SourceModuleExecution>,
}

/// A source failure or a caller's refusal of a completed module. Validation
/// errors retain the caller's type and stop before any later module executes.
#[derive(Debug)]
pub enum SourceProgramExecutionError<E> {
    Source(SourceModuleCheckError),
    Validation { module: Name, error: E },
}

impl<E> From<SourceModuleCheckError> for SourceProgramExecutionError<E> {
    fn from(error: SourceModuleCheckError) -> Self {
        Self::Source(error)
    }
}

impl SourceProgramExecutionError<std::convert::Infallible> {
    fn into_source_error(self) -> SourceModuleCheckError {
        match self {
            Self::Source(error) => error,
            Self::Validation { error, .. } => match error {},
        }
    }
}

fn source_error(module: &Name, error: EngineExecutionError) -> SourceModuleCheckError {
    SourceModuleCheckError::Source {
        module: module.clone(),
        error: source_command_error(error),
    }
}

fn source_command_error(error: EngineExecutionError) -> SourceCheckError {
    let (command, offset, error) = match error {
        EngineExecutionError::BatchCommand { index, at, error } => {
            (index, at.map_or(0, |at| at.0), error)
        }
        error => (
            0,
            error.primary_source_offset().map_or(0, |at| at.0),
            Box::new(error),
        ),
    };
    SourceCheckError::Command {
        file: 0,
        command,
        offset,
        error,
    }
}

fn parse_error(
    module: &Name,
    command: usize,
    at: fln_parse::BytePos,
    error: DefinitionParseError,
) -> SourceModuleCheckError {
    source_error(module, parse_command_error(command, at, error))
}

fn parse_command_error(
    command: usize,
    at: fln_parse::BytePos,
    error: DefinitionParseError,
) -> EngineExecutionError {
    EngineExecutionError::BatchCommand {
        index: command,
        at: Some(at),
        error: Box::new(EngineExecutionError::Frontend(
            DefinitionFrontendError::Parse(error.with_original_offset(at)),
        )),
    }
}

fn commands<'a>(
    module: &Name,
    source: &'a [u8],
    header: &SourceHeader,
) -> Result<Vec<(fln_parse::BytePos, &'a [u8])>, SourceModuleCheckError> {
    command_bytes(source, header).map_err(|error| parse_error(module, 0, header.body_start, error))
}

fn command_bytes<'a>(
    source: &'a [u8],
    header: &SourceHeader,
) -> Result<Vec<(fln_parse::BytePos, &'a [u8])>, DefinitionParseError> {
    fln_parse::command_scope::partition(&source[header.body_start.0..]).map(|commands| {
        commands
            .into_iter()
            .filter(|(_, bytes)| {
                fln_parse::command_scope::starts_as_declaration(bytes)
                    || !matches!(
                        fln_parse::command_scope::parse(bytes),
                        Ok(Some(fln_parse::command_scope::ScopeCommand::Trivia))
                    )
            })
            .map(|(at, bytes)| (fln_parse::BytePos(header.body_start.0 + at.0), bytes))
            .collect()
    })
}

/// Parse the same mixed command grammar as execution before admitting a costly
/// import closure. This performs no elaboration, execution or publication.
pub fn preflight_source_program<'a>(
    modules: &[SourceModuleInput<'a>],
    limits: SourceModuleCheckLimits,
) -> Result<CheckedSyntax<'a>, SourceModuleCheckError> {
    preflight::check(modules, limits, false)
}

/// Preflight ordinary Lean modules with their implicit `Init` import edges.
/// Source bytes and diagnostic positions remain the caller's original input.
pub fn preflight_lean_source_program<'a>(
    modules: &[SourceModuleInput<'a>],
    limits: SourceModuleCheckLimits,
) -> Result<CheckedSyntax<'a>, SourceModuleCheckError> {
    preflight::check(modules, limits, true)
}

/// Validate module names, headers, byte/import/work limits and source cycles
/// before importing an artifact grammar. Command parsing is deferred until the
/// checked per-module parser projection exists; execution retains its aggregate
/// command bound. `implicit_init` adds ordinary Lean's default import edges.
pub fn preflight_source_program_headers(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
) -> Result<(), SourceModuleCheckError> {
    preflight::check_headers(modules, limits, implicit_init)
}

/// Whether a preflight refusal on the Lean door can be deferred to
/// command-by-command execution so earlier and later valid commands still
/// elaborate and emit diagnostics in source order (`2pxy` Part 3), while
/// preserving zero-`.olean` fast-fail for single-command unparseable files
/// (`j8p6`) and immediate failure for headers, dependencies, limits, and
/// nonanswers (`FL-INV-07`).
pub fn lean_preflight_allows_command_continuation(
    error: &SourceModuleCheckError,
    inputs: &[SourceModuleInput<'_>],
    entry_name: &Name,
) -> bool {
    let Some(entry) = inputs.iter().find(|module| module.name == entry_name) else {
        return false;
    };
    let SourceModuleCheckError::Source {
        module,
        error:
            SourceCheckError::Command {
                command,
                error: execution,
                ..
            },
    } = error
    else {
        return false;
    };
    if module != entry.name {
        return false;
    }
    let mut unwrapped = execution.as_ref();
    while let EngineExecutionError::BatchCommand { error, .. } = unwrapped {
        unwrapped = error;
    }
    let EngineExecutionError::Frontend(crate::DefinitionFrontendError::Parse(parse_error)) =
        unwrapped
    else {
        return false;
    };
    if crate::is_unexpected_trailing_input_parse_error(parse_error) {
        return true;
    }
    let Ok(header) = parse_source_header(entry.source) else {
        return false;
    };
    let grammar = grammar::SourceGrammar::for_header_in_world(
        Some(entry.name),
        header.module_system,
        header.prelude,
        &header.imports,
        grammar::PreludeWorld::EmptyClosure,
    );
    let Ok(commands) = grammar.enter(|| command_bytes(entry.source, &header)) else {
        return false;
    };
    // A scope command followed by a non-command token (e.g. `open Nat\n2\n`)
    // reports `EndOfCommand` from `command_scope::parse`; only defer when the
    // generated parser actually splits a complete leading command before
    // lexable trailing input, keeping genuine capability stops at exit 5.
    if crate::is_splittable_trailing_parse_error(parse_error) {
        return commands.get(*command).is_some_and(|(_, slice)| {
            grammar
                .enter(|| fln_parse::split_leading_source_command(slice))
                .ok()
                .flatten()
                .is_some()
        });
    }
    if crate::source_check::classify(execution).2 != 1
        || crate::lean_parse_diagnostic(parse_error).is_none()
    {
        return false;
    }
    commands.len() > 1
}

fn declarations(
    completed: &SourceCommandBatchExecution,
    meter: &mut Meter,
) -> Result<Vec<Declaration>, SourceModuleCheckError> {
    let mut ordered = BTreeMap::<usize, Vec<Declaration>>::new();
    // A command's admissions precede its executions: the equation theorems it names are
    // admitted before it (`source_records::equation_theorems`), and replay re-admits in order.
    for admission in &completed.batch.source_admissions {
        for checked in &admission.admission.admissions {
            meter.work(1)?;
            ordered
                .entry(admission.command_index)
                .or_default()
                .push(checked.declaration.clone());
        }
    }
    let evaluations: std::collections::BTreeSet<_> = completed
        .batch
        .source_evaluation_indices
        .iter()
        .copied()
        .collect();
    for (index, (&command, execution)) in completed
        .execution_command_indices
        .iter()
        .zip(&completed.batch.executions)
        .enumerate()
    {
        meter.work(1)?;
        if !evaluations.contains(&index) {
            ordered
                .entry(command)
                .or_default()
                .push(execution.declaration.clone());
            for helper in &execution.local_functions {
                meter.work(1)?;
                ordered
                    .entry(command)
                    .or_default()
                    .push(helper.declaration.clone());
            }
        }
    }
    Ok(ordered.into_values().flatten().collect())
}

impl imported::SourceOleanImport {
    /// An empty import world for explicit `prelude` programs. No declaration,
    /// metadata registration or imported module is installed. The private
    /// contexts retain that empty world independently of the public reports.
    pub fn empty(options: &KVMap) -> Self {
        let engine = Engine::from_environment(Environment::new());
        let root = engine.logical_root(options);
        let checked = CheckedOleanSet {
            engine: engine.clone(),
            base_logical_root: root,
            result_logical_root: root,
            modules: Vec::new(),
        };
        let contexts =
            contexts::ImportContexts::capture(&engine, &engine, &checked, &[], BTreeMap::new());
        Self {
            contexts,
            macro_journals: Vec::new(),
            parser_journals: Vec::new(),
            parser_selection: Default::default(),
            engine,
            checked,
            result_logical_root: root,
            modules: Vec::new(),
            base_image_module_owners: Default::default(),
        }
    }

    /// Compile and run an explicit source import graph against this receipt's
    /// private checked contexts. An imported declaration is executable library
    /// input, never an upstream runtime component. No seed is installed.
    ///
    /// Every source module starts with exactly its transitive imports. Local
    /// registrations and artifact metadata replay in declared import order.
    /// Dependencies execute once; only their real declarations and exported
    /// metadata are replayed into consumers. Failure returns no partial program
    /// or successor, and cancellation is observed at module/replay boundaries.
    pub fn execute_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceProgramExecution>, SourceModuleCheckError> {
        self.execute_source_modules_with_presentation(
            modules,
            entry,
            options,
            limits,
            cancellation,
            EvaluationPresentation::Raw,
        )
    }

    /// Execute the same explicit import graph with an opt-in presentation for
    /// pure `#eval` values. Lean presentation uses only actual imported Repr or
    /// ToString instances; each checked printer result is marked on its private
    /// execution evidence. Imported worlds, source exports and IO stay exact.
    pub fn execute_source_modules_with_presentation(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        presentation: EvaluationPresentation,
    ) -> Result<Outcome<SourceProgramExecution>, SourceModuleCheckError> {
        self.execute_source_modules_with_implicit_init(
            modules,
            None,
            entry,
            options,
            limits,
            cancellation,
            false,
            presentation,
            &mut |_, _| Ok::<(), std::convert::Infallible>(()),
            None,
            None,
            None,
        )
        .map_err(SourceProgramExecutionError::into_source_error)
    }

    /// Compile and run ordinary Lean source modules, including the implicit
    /// `Init` dependency of every module that does not declare `prelude`.
    /// `Init` must be supplied by this receipt or the source graph; the method
    /// never installs a seed or obtains authority from the public reports.
    ///
    /// The implicit import is a graph edge, not a change to the source bytes.
    /// Source budgets and diagnostic positions refer to the original input.
    /// Execution, import isolation and cancellation follow
    /// [`Self::execute_source_modules`].
    pub fn execute_lean_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceProgramExecution>, SourceModuleCheckError> {
        self.execute_lean_source_modules_with_presentation(
            modules,
            entry,
            options,
            limits,
            cancellation,
            EvaluationPresentation::Raw,
        )
    }

    /// Execute the ordinary implicit-Init graph with checked source printing.
    /// The graph, source positions and admission rules are identical to
    /// [`Self::execute_lean_source_modules`].
    pub fn execute_lean_source_modules_with_presentation(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        presentation: EvaluationPresentation,
    ) -> Result<Outcome<SourceProgramExecution>, SourceModuleCheckError> {
        self.execute_source_modules_with_implicit_init(
            modules,
            None,
            entry,
            options,
            limits,
            cancellation,
            true,
            presentation,
            &mut |_, _| Ok::<(), std::convert::Infallible>(()),
            None,
            None,
            None,
        )
        .map_err(SourceProgramExecutionError::into_source_error)
    }

    /// Execute ordinary Lean modules, validating each completed command stream
    /// before exporting its declarations or executing another module. The
    /// validator sees the module's retained command evidence, including guards
    /// and checked printer results. A refusal returns its exact error and no
    /// partial program; the remaining source modules do not execute.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_lean_source_modules_with_validation<E>(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        presentation: EvaluationPresentation,
        validate: &mut impl FnMut(&Name, &SourceCommandBatchExecution) -> Result<(), E>,
    ) -> Result<Outcome<SourceProgramExecution>, SourceProgramExecutionError<E>> {
        self.execute_source_modules_with_implicit_init(
            modules,
            None,
            entry,
            options,
            limits,
            cancellation,
            true,
            presentation,
            validate,
            None,
            None,
            None,
        )
    }

    /// Execute and validate ordinary Lean modules while retaining observation-only
    /// messages from a completed command prefix when a later command fails.
    /// Whole-program syntax preflight and the atomic result are unchanged. `syntax` is that
    /// preflight, if the caller has run it on the same modules already.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_lean_source_modules_with_observer_and_validation<E>(
        &self,
        modules: &[SourceModuleInput<'_>],
        syntax: Option<&CheckedSyntax<'_>>,
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        presentation: EvaluationPresentation,
        observe: &mut dyn FnMut(&Name, crate::SourceCommandObservation<'_>),
        validate: &mut impl FnMut(&Name, &SourceCommandBatchExecution) -> Result<(), E>,
    ) -> Result<Outcome<SourceProgramExecution>, SourceProgramExecutionError<E>> {
        self.execute_source_modules_with_implicit_init(
            modules,
            syntax,
            entry,
            options,
            limits,
            cancellation,
            true,
            presentation,
            validate,
            None,
            Some(observe),
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn execute_source_modules_with_implicit_init<E>(
        &self,
        modules: &[SourceModuleInput<'_>],
        syntax: Option<&CheckedSyntax<'_>>,
        entry: &Name,
        options: &KVMap,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        implicit_init: bool,
        presentation: EvaluationPresentation,
        validate: &mut impl FnMut(&Name, &SourceCommandBatchExecution) -> Result<(), E>,
        mut macros: Option<&mut imported_macros::ModuleMacroSession>,
        mut observe: Option<&mut SourceModuleObserver<'_>>,
        mut artifacts: Option<&mut ArtifactCapture<'_>>,
    ) -> Result<Outcome<SourceProgramExecution>, SourceProgramExecutionError<E>> {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-program/before-plan",
            )));
        }
        let continue_entry = observe.is_some() && presentation == EvaluationPresentation::Lean;
        // Ordinary programs retain their early syntax preflight. Artifact
        // syntax needs the authoritative import plan before its preflight,
        // which still finishes for the whole graph before any execution.
        // On the Lean door with an observer, exit-1 body parse errors in a
        // multi-command or trailing-input entry module defer to command-by-command
        // execution (`2pxy` Part 3).
        if macros.is_none()
            && !syntax
                .is_some_and(|checked| checked.covers(modules, &limits.modules, implicit_init))
            && let Err(error) = preflight::check(modules, limits.modules, implicit_init)
            && !(continue_entry
                && lean_preflight_allows_command_continuation(&error, modules, entry))
        {
            return Err(error.into());
        }
        let mut meter = Meter {
            work: 0,
            bytes: 0,
            limits: limits.modules,
        };
        let mut imports = Meter::for_imports(limits.modules);
        let additional = artifacts
            .as_ref()
            .map_or(&[][..], |capture| capture.additional);
        let plan = graph::Plan::for_targets(
            modules,
            entry,
            additional,
            self.contexts.complete.imported_modules(),
            &mut meter,
            implicit_init,
        )?;
        if self.contexts.has_inherited_imports()
            && plan.headers.iter().any(|header| header.module_system)
        {
            return Err(SourceModuleCheckError::ImportContext {
                module: entry.clone(),
                reason: "modern artifact imports require a retained SourceOleanImport receipt from an unambiguous import origin",
            }.into());
        }
        contexts::check_module_imports(Some(&self.contexts), &plan, modules)?;
        if let Some(session) = macros.as_deref() {
            let indices: BTreeMap<_, _> = modules
                .iter()
                .enumerate()
                .map(|(index, module)| (module.name, index))
                .collect();
            if let Err(error) = preflight::check_with_parsers(
                modules,
                limits.modules,
                implicit_init,
                self.contexts.complete.environment(),
                |module| {
                    let index = *indices.get(module).expect("planned source module");
                    let steps = self.contexts.order(index, &plan, modules, &mut imports)?;
                    self.contexts.require_syntax_views(&steps)?;
                    let imports: Vec<_> = steps
                        .iter()
                        .filter_map(|step| match step {
                            contexts::Step::External(name, _) => Some(name.clone()),
                            contexts::Step::Source(_, _) => None,
                        })
                        .collect();
                    session
                        .parsers_for_preflight(&imports, &self.contexts.complete)
                        .map_err(|error| SourceModuleCheckError::Source {
                            module: module.clone(),
                            error,
                        })
                },
            ) && !(continue_entry
                && lean_preflight_allows_command_continuation(&error, modules, entry))
            {
                return Err(error.into());
            }
        }
        let mut replay = contexts::ImportReplay::new(
            &self.contexts.complete,
            Some(&self.contexts),
            &plan,
            modules,
            options,
            cancellation,
        );
        let mut completed_modules = Vec::new();
        let mut entry_projection = None;
        let mut parsed_commands = 0usize;
        for &index in &plan.order {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-program/before-module",
                )));
            }
            let steps = self.contexts.order(index, &plan, modules, &mut imports)?;
            let before = (imports.work, imports.bytes);
            let ready = self
                .contexts
                .ready_world(&steps, options, &mut imports, cancellation)?;
            let (mut engine, complete_external_replayed, local_declarations) =
                if self.contexts.session_seed.is_none() || ready.is_some() {
                    let finished = match ready {
                        Some(ready) => Some(ready),
                        None => {
                            self.contexts
                                .project_complete(&steps, &mut imports, cancellation)?
                        }
                    };
                    match finished {
                        Some(Outcome::Complete(engine)) => (engine, true, None),
                        Some(Outcome::Inconclusive(reason)) => {
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        Some(Outcome::InternalFault(fault)) => {
                            return Ok(Outcome::InternalFault(fault));
                        }
                        None => match self.contexts.project_local(
                            &steps,
                            options,
                            &mut imports,
                            cancellation,
                        )? {
                            Outcome::Complete((engine, local)) => (engine, false, local),
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        },
                    }
                } else {
                    match self.contexts.project_local(
                        &steps,
                        options,
                        &mut imports,
                        cancellation,
                    )? {
                        Outcome::Complete((engine, local)) => (engine, false, local),
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                };
            if index == plan.entry
                && self.contexts.session_seed.is_some()
                && let Some(local) = &local_declarations
            {
                entry_projection = Some(Arc::clone(&local.projection));
            }
            if !complete_external_replayed {
                engine = match replay.declarations(engine, &steps, false, &mut imports)? {
                    Outcome::Complete((engine, _)) => engine,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                for step in &steps {
                    let replayed = match step {
                        contexts::Step::External(name, private) => self.contexts.replay_metadata(
                            name,
                            *private,
                            engine,
                            &mut imports,
                            cancellation,
                        )?,
                        contexts::Step::Source(dependency, private) => replay
                            .export(*dependency)
                            .for_import(*private)
                            .replay_metadata(
                                engine,
                                modules[*dependency].name,
                                &mut imports,
                                cancellation,
                            )?,
                    };
                    engine = match replayed {
                        Outcome::Complete(engine) => engine,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                }
                self.contexts
                    .keep_world(&steps, options, &engine, before, &imports);
            }
            engine =
                match contexts::finish_imports(engine, &mut replay, index, false, &mut imports)? {
                    Outcome::Complete(engine) => engine,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            let module = modules[index];
            let header = &plan.headers[index];
            let import_all_modules =
                contexts::import_all_modules(header.module_system, &steps, modules);
            let prelude_world = if presentation == EvaluationPresentation::Lean {
                grammar::PreludeWorld::EmptyClosure
            } else {
                grammar::PreludeWorld::SeedFallback
            };
            // Preserve the ordinary path's grammar/phase check at this point.
            // Macro sessions obtain their checked parser projection below.
            let ordinary_grammar = if macros.is_none() {
                Some(
                    grammar::SourceGrammar::for_engine_with_header_in_world(
                        &engine,
                        Some(module.name),
                        header.module_system,
                        header.prelude,
                        &header.imports,
                        prelude_world,
                    )
                    .map_err(|error| source_error(module.name, error))?,
                )
            } else {
                None
            };
            let public_imports = if plan.headers[index].module_system {
                match visibility::imports(&mut replay, local_declarations, index, &mut imports)? {
                    Outcome::Complete((engine, _)) => Some(engine),
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
            } else {
                None
            };
            let mut public = public_imports.map(|engine| {
                visibility::PublicWorld::new(module.name, engine, &mut meter, cancellation)
            });
            let capture_artifacts = artifacts.is_some();
            let mut physical_parsers = None;
            let execute = |session: Option<&mut FileSession<'_>>| {
                if capture_artifacts {
                    physical_parsers = session.as_deref().map(|session| session.parsers().clone());
                }
                // Binding and complete-journal validation precede even the
                // first partition, including an empty forwarding module.
                let grammar = match ordinary_grammar {
                    Some(grammar) => grammar,
                    None => grammar::SourceGrammar::for_engine_with_parsers_in_world(
                        &engine,
                        Some(module.name),
                        header.module_system,
                        header.prelude,
                        &header.imports,
                        session.as_deref().map(|session| session.parsers()),
                        prelude_world,
                    )
                    .map_err(source_command_error)?,
                };
                let body = grammar
                    .enter(|| command_bytes(module.source, header))
                    .map_err(|error| {
                        source_command_error(parse_command_error(0, header.body_start, error))
                    })?;
                if session.is_some() {
                    parsed_commands = parsed_commands
                        .checked_add(body.len())
                        .filter(|count| *count <= limits.modules.source.max_commands)
                        .ok_or(SourceCheckError::Limit {
                            resource: "source commands",
                            limit: limits.modules.source.max_commands,
                        })?;
                }
                if body.is_empty() {
                    let mut completed = engine.empty_source_command_execution(options);
                    completed.scope.private_module =
                        header.module_system.then(|| module.name.clone());
                    completed.scope.import_all_modules = import_all_modules;
                    completed.scope.source_module = Some(module.name.clone());
                    if let Some(observe) = observe.as_mut() {
                        observe(module.name, completed.observation());
                    }
                    Ok(Outcome::Complete(completed))
                } else {
                    let observing = observe.is_some();
                    let mut report = |observations: crate::SourceCommandObservation<'_>| {
                        if let Some(observe) = observe.as_mut() {
                            observe(module.name, observations);
                        }
                    };
                    let private_context = header
                        .module_system
                        .then_some((module.name, import_all_modules.as_slice()));
                    let files = [(module.source, Some(module.name))];
                    let recovers = observing && module.name == entry;
                    // A macro session counts work across commands, and a trace records work in the
                    // order it is done.
                    let drafted = public
                        .as_ref()
                        .filter(|_| {
                            session.is_none()
                                && engine.trace_sink.is_none()
                                && limits.execution.proof_workers > 0
                                && look_ahead::draft::is_worthwhile(
                                    body.iter().map(|(_, command)| *command),
                                )
                        })
                        .map(|world| (world.engine().with_own_runtime_views(), body.clone()));
                    let publish = || {
                        engine.execute_source_command_stream(
                            body,
                            options,
                            limits.execution,
                            true,
                            &[],
                            private_context,
                            Some(module.name),
                            public.as_mut(),
                            presentation,
                            &files,
                            session,
                            observing.then_some(
                                &mut report as &mut dyn FnMut(crate::SourceCommandObservation<'_>),
                            ),
                            // Query candidates retain their checked engine and
                            // FLBC in execution evidence only. Exporting their
                            // metadata without their anonymous declarations
                            // would poison a downstream module's journals.
                            false,
                            recovers,
                        )
                    };
                    match drafted {
                        None => publish(),
                        Some((importers, commands)) => {
                            let start = (&engine, &importers);
                            let engine = engine.with_own_runtime_views();
                            let draft = || {
                                let mut meter = Meter {
                                    work: 0,
                                    bytes: 0,
                                    limits: limits.modules,
                                };
                                let mut public = visibility::PublicWorld::new(
                                    module.name,
                                    importers.clone(),
                                    &mut meter,
                                    None,
                                );
                                // The publisher follows it command by command. How it ends says
                                // nothing.
                                let _ = engine.execute_source_command_stream(
                                    commands,
                                    options,
                                    limits.execution,
                                    true,
                                    &[],
                                    private_context,
                                    Some(module.name),
                                    Some(&mut public),
                                    presentation,
                                    &files,
                                    None,
                                    None,
                                    false,
                                    recovers,
                                );
                            };
                            let workers = limits.execution.proof_workers;
                            look_ahead::draft::beside(workers, start, draft, publish)
                        }
                    }
                    .map_err(source_command_error)
                }
            };
            let result = if let Some(macros) = macros.as_deref_mut() {
                let macro_imports: Vec<_> = steps
                    .iter()
                    .filter_map(|step| match step {
                        contexts::Step::External(name, _) => Some(name.clone()),
                        contexts::Step::Source(_, _) => None,
                    })
                    .collect();
                macros.check_module(
                    module.name,
                    &macro_imports,
                    &engine,
                    cancellation,
                    |session| execute(Some(session)),
                )
            } else {
                execute(None)
            }
            .map_err(|error| SourceModuleCheckError::Source {
                module: module.name.clone(),
                error,
            })?;
            let completed = match result {
                Outcome::Complete(completed) => completed,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-program/after-module",
                )));
            }
            validate(module.name, &completed).map_err(|error| {
                SourceProgramExecutionError::Validation {
                    module: module.name.clone(),
                    error,
                }
            })?;
            let public_base = public.as_ref().map(|world| world.file_base().clone());
            let (public_export, public_checked) = public
                .map(|world| world.finish(completed.batch.engine.environment()))
                .transpose()?
                .unzip();
            if index != plan.entry || artifacts.is_some() {
                let declarations = declarations(&completed, &mut meter)?;
                let private = replay::Export::capture(
                    module.name,
                    engine.environment(),
                    completed.batch.engine.environment(),
                    declarations,
                    &mut meter,
                )?;
                let export = match public_export {
                    Some(public) => public.with_private(private),
                    None => private,
                };
                if let Some(artifacts) = artifacts.as_mut() {
                    export.require_artifact_support(module.name)?;
                    // Raw and silent Unit evaluations can retain scratch
                    // successors in the execution evidence. Rebuild the
                    // implementation from its checked declarations only.
                    let checked = match export.for_import(true).replay(
                        engine.clone(),
                        module.name,
                        options,
                        &mut meter,
                        cancellation,
                    )? {
                        Outcome::Complete(checked) => checked,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    // PublicWorld admits only exported declarations. As in
                    // the check-only path, keep its exact finalized journals.
                    // Replaying public axioms alone loses the checked private
                    // witnesses for projected attributes such as @[inline].
                    let product = super::artifacts::PendingArtifact::capture(
                        module.name,
                        header,
                        super::artifacts::ArtifactImports {
                            environment: engine.environment(),
                            parsers: physical_parsers.as_ref(),
                        },
                        &checked,
                        public_base.as_ref().zip(public_checked.as_ref()),
                        options,
                        &mut meter,
                    )?;
                    artifacts.pending.push(Arc::new(product));
                }
                if index != plan.entry || !additional.is_empty() {
                    replay.insert(index, Arc::new(export.for_source_imports()));
                }
            }
            completed_modules.push(SourceModuleExecution {
                module: module.name.clone(),
                commands: completed,
            });
        }
        if let (Some(seed), Some(projection)) = (&self.contexts.session_seed, entry_projection) {
            // Concurrent completions can only supply a hint. Every use goes
            // through DeclarationProjection::replay on this exact receipt.
            seed.get_or_init(|| projection);
        }
        Ok(Outcome::Complete(SourceProgramExecution {
            modules: completed_modules,
        }))
    }
}
