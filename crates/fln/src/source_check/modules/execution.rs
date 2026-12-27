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

pub(super) fn source_error(module: &Name, error: EngineExecutionError) -> SourceModuleCheckError {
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

pub(super) fn parse_error(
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

pub(super) fn command_bytes<'a>(
    source: &'a [u8],
    header: &SourceHeader,
) -> Result<Vec<(fln_parse::BytePos, &'a [u8])>, DefinitionParseError> {
    let commands = fln_parse::command_scope::partition(&source[header.body_start.0..])?;
    Ok(in_the_file(commands, header.body_start))
}

/// The commands of `source` from one place to another, where one that is not finished does not
/// cost the others. The one before it or itself then has what does not seem to be a command.
pub(crate) fn commands_from(
    source: &[u8],
    from: fln_parse::BytePos,
    to: usize,
) -> Result<Vec<(fln_parse::BytePos, &[u8])>, DefinitionParseError> {
    let commands = fln_parse::command_scope::partition_broken(&source[from.0..to])?;
    Ok(in_the_file(commands, from))
}

/// Those of `commands` that are more than blanks and comments, where the first one is at `from`.
fn in_the_file(
    commands: Vec<(fln_parse::BytePos, &[u8])>,
    from: fln_parse::BytePos,
) -> Vec<(fln_parse::BytePos, &[u8])> {
    commands
        .into_iter()
        .filter(|(_, bytes)| !is_trivia(bytes))
        .map(|(at, bytes)| (fln_parse::BytePos(from.0 + at.0), bytes))
        .collect()
}

pub(crate) fn is_trivia(bytes: &[u8]) -> bool {
    !fln_parse::command_scope::starts_as_declaration(bytes)
        && matches!(
            fln_parse::command_scope::parse(bytes),
            Ok(Some(fln_parse::command_scope::ScopeCommand::Trivia))
        )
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
        error: SourceCheckError::Command {
            error: execution, ..
        },
    } = error
    else {
        return false;
    };
    if module != entry.name {
        return false;
    }
    let Some(parse_error) = crate::parse_refusal(execution) else {
        return false;
    };
    // What the pin says about it is not known yet.
    if crate::lean_parse_diagnostic(parse_error).is_none() {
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
    // The one command of a file can turn out to be two.
    let end = entry.source.len();
    grammar.enter(|| {
        commands_from(entry.source, header.body_start, end).is_ok_and(|commands| {
            commands.len() > 1
                || fln_parse::CommandReader::of(entry.source)
                    .and_then(|reader| reader.next(header.body_start, None))
                    .is_ok_and(|next| !is_trivia(&entry.source[next.next().0..]))
        })
    })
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

fn prelude_world(presentation: EvaluationPresentation) -> grammar::PreludeWorld {
    if presentation == EvaluationPresentation::Lean {
        grammar::PreludeWorld::EmptyClosure
    } else {
        grammar::PreludeWorld::SeedFallback
    }
}

/// What a run of the commands of one module has to know besides them.
pub(super) struct ModuleRun<'a> {
    pub(super) module: SourceModuleInput<'a>,
    /// Whether the file belongs to the module system.
    pub(super) is_module: bool,
    pub(super) import_all_modules: &'a [Name],
    pub(super) options: &'a KVMap,
    pub(super) limits: SourceProgramLimits,
    pub(super) presentation: EvaluationPresentation,
    /// Whether the run goes on after a command with an error.
    pub(super) recovers: bool,
}

impl ModuleRun<'_> {
    /// Run `body` after `engine`, the imports. `public` is what importers see of the module so far.
    pub(super) fn execute(
        &self,
        engine: &Engine,
        body: Vec<(fln_parse::BytePos, &[u8])>,
        public: Option<&mut visibility::PublicWorld<'_>>,
        session: Option<&mut FileSession<'_>>,
        observe: Option<&mut dyn FnMut(crate::SourceCommandObservation<'_>)>,
        course: Option<document::Course<'_>>,
    ) -> Result<Outcome<SourceCommandBatchExecution>, EngineExecutionError> {
        let Self {
            module,
            options,
            presentation,
            recovers,
            ..
        } = *self;
        let execution = self.limits.execution;
        let private_context = self
            .is_module
            .then_some((module.name, self.import_all_modules));
        let files = [(module.source, Some(module.name))];
        // A macro session counts work across commands, and a trace records work in the
        // order it is done.
        let drafted = public
            .as_ref()
            .filter(|_| {
                session.is_none()
                    && engine.trace_sink.is_none()
                    && execution.proof_workers > 0
                    && look_ahead::draft::is_worthwhile(body.iter().map(|(_, command)| *command))
            })
            .map(|world| {
                let start = course.as_ref().and_then(document::Course::start).cloned();
                (world.start(), body.clone(), start)
            });
        let first = course.as_ref().map_or(0, |course| course.first);
        let publish = |course| {
            engine.execute_source_command_stream(
                body,
                options,
                execution,
                true,
                &[],
                private_context,
                Some(module.name),
                public,
                presentation,
                &files,
                session,
                observe,
                // Query candidates retain their checked engine and
                // FLBC in execution evidence only. Exporting their
                // metadata without their anonymous declarations
                // would poison a downstream module's journals.
                false,
                recovers,
                course,
            )
        };
        let Some((importers, commands, start)) = drafted else {
            return publish(course);
        };
        let private = start.as_ref().map_or(engine, |start| &start.engine).clone();
        let importers_engine = importers.engine().clone();
        let engine = engine.with_own_runtime_views();
        let draft = || {
            let mut meter = Meter {
                work: 0,
                bytes: 0,
                limits: self.limits.modules,
            };
            let mut public = importers.open(module.name, &mut meter, None);
            let course = document::Course {
                first,
                start: start.map(document::Start::with_own_runtime_views),
                ..document::Course::default()
            };
            // The publisher follows it command by command. How it ends says nothing.
            let _ = engine.execute_source_command_stream(
                commands,
                options,
                execution,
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
                Some(course),
            );
        };
        look_ahead::draft::beside(
            execution.proof_workers,
            (&private, &importers_engine),
            draft,
            || publish(course),
        )
    }
}

/// A module that has been run for those that import it.
pub(super) struct RunForImporters {
    pub(super) export: replay::Export,
    pub(super) commands: usize,
    pub(super) theorems: usize,
}

/// Run `module` for those that import it. An error ends the run.
pub(super) fn run_for_importers(
    module: SourceModuleInput<'_>,
    header: &SourceHeader,
    start: contexts::ModuleStart,
    options: &KVMap,
    limits: SourceProgramLimits,
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<RunForImporters>, SourceModuleCheckError> {
    let engine = &start.engine;
    let grammar = start.grammar.as_ref().expect("no session reads the file");
    let body = grammar
        .enter(|| command_bytes(module.source, header))
        .map_err(|error| parse_error(module.name, 0, header.body_start, error))?;
    let mut public = start
        .public
        .map(|engine| visibility::PublicWorld::new(module.name, engine, meter, cancellation));
    let completed = if body.is_empty() {
        engine.empty_source_command_execution(options)
    } else {
        let ran = ModuleRun {
            module,
            is_module: header.module_system,
            import_all_modules: &start.import_all_modules,
            options,
            limits,
            presentation: EvaluationPresentation::Lean,
            recovers: false,
        }
        .execute(
            engine,
            body,
            public.as_mut(),
            None,
            None,
            Some(document::Course {
                cancellation,
                ..document::Course::default()
            }),
        )
        .map_err(|error| source_error(module.name, error))?;
        match ran.non_answer_for() {
            Ok(stopped) => return Ok(stopped),
            Err(completed) => completed,
        }
    };
    let public = public
        .map(|world| world.finish(completed.batch.engine.environment()))
        .transpose()?;
    let declarations = declarations(&completed, meter)?;
    let theorems = declarations
        .iter()
        .filter(|declaration| matches!(declaration, Declaration::Thm(_)))
        .count();
    let private = replay::Export::capture(
        module.name,
        engine.environment(),
        completed.batch.engine.environment(),
        declarations,
        meter,
    )?;
    let export = match public {
        Some((public, _)) => public.with_private(private),
        None => private,
    };
    Ok(Outcome::Complete(RunForImporters {
        export: export.for_source_imports(),
        commands: completed.command_count,
        theorems,
    }))
}

impl contexts::ImportContexts {
    /// The world in which the commands of a module of the plan of `replay` begin. Its imports from
    /// that plan have run already. `with_grammar` is for a file that no session of imported macros
    /// reads.
    pub(super) fn start_module(
        &self,
        replay: &mut contexts::ImportReplay<'_>,
        index: usize,
        presentation: EvaluationPresentation,
        with_grammar: bool,
        imports: &mut Meter,
    ) -> Result<Outcome<contexts::ModuleStart>, SourceModuleCheckError> {
        let (plan, modules, options) = (replay.plan, replay.modules, replay.options);
        let cancellation = replay.cancellation;
        let steps = self.order(index, plan, modules, imports)?;
        // A session that takes over the declarations of this run wants them by themselves. A sealed
        // import has no others than those of the complete world.
        let ready = if self.session_seed.is_none() || self.is_sealed() {
            self.finished_world(&steps, options, imports, cancellation)?
        } else {
            self.ready_world(&steps, options, imports, cancellation)?
        };
        let external = match ready {
            Some(_) => Outcome::Complete(None),
            None => self.external_part(&steps, options, imports, cancellation)?,
        };
        let external = match external.non_answer_for() {
            Ok(stopped) => return Ok(stopped),
            Err(external) => external,
        };
        let (mut engine, complete_external_replayed, local_declarations) =
            if let Some(external) = &external {
                (external.engine.clone(), false, None)
            } else {
                match ready {
                    Some(ready) => match ready.non_answer_for() {
                        Ok(stopped) => return Ok(stopped),
                        Err(engine) => (engine, true, None),
                    },
                    None => {
                        let local = self.project_local(&steps, options, imports, cancellation)?;
                        match local.non_answer_for() {
                            Ok(stopped) => return Ok(stopped),
                            Err((engine, local)) => (engine, false, local),
                        }
                    }
                }
            };
        let projection = local_declarations
            .as_ref()
            .map(|local| Arc::clone(&local.projection));
        if !complete_external_replayed {
            let declared = replay.declarations(engine, &steps, false, imports)?;
            engine = match declared.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err((engine, _)) => engine,
            };
            let replayed = replay.metadata(engine, &steps, external.as_ref(), imports)?;
            engine = match replayed.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(engine) => engine,
            };
        }
        let finished = contexts::finish_imports(engine, replay, index, false, imports)?;
        let engine = match finished.non_answer_for() {
            Ok(stopped) => return Ok(stopped),
            Err(engine) => engine,
        };
        let module = modules[index];
        let header = &plan.headers[index];
        let import_all_modules =
            contexts::import_all_modules(header.module_system, &steps, modules);
        // Preserve the ordinary path's grammar/phase check at this point.
        // Macro sessions obtain their checked parser projection later.
        let grammar = if with_grammar {
            Some(
                grammar::SourceGrammar::for_engine_with_header_in_world(
                    &engine,
                    Some(module.name),
                    header.module_system,
                    header.prelude,
                    &header.imports,
                    prelude_world(presentation),
                )
                .map_err(|error| source_error(module.name, error))?,
            )
        } else {
            None
        };
        let public = if header.module_system {
            let public = visibility::imports(replay, local_declarations, index, imports)?;
            match public.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err((engine, _)) => Some(engine),
            }
        } else {
            None
        };
        Ok(Outcome::Complete(contexts::ModuleStart {
            steps,
            engine,
            import_all_modules,
            grammar,
            public,
            projection,
        }))
    }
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
            reflexivity: Default::default(),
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
            let module = modules[index];
            let header = &plan.headers[index];
            let started = self.contexts.start_module(
                &mut replay,
                index,
                presentation,
                macros.is_none(),
                &mut imports,
            )?;
            let contexts::ModuleStart {
                steps,
                engine,
                import_all_modules,
                grammar: ordinary_grammar,
                public: public_imports,
                projection,
            } = match started.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(started) => started,
            };
            if index == plan.entry && self.contexts.session_seed.is_some() {
                entry_projection = projection;
            }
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
                        prelude_world(presentation),
                    )
                    .map_err(source_command_error)?,
                };
                let body = grammar
                    .enter(|| {
                        if continue_entry && index == plan.entry {
                            commands_from(module.source, header.body_start, module.source.len())
                        } else {
                            command_bytes(module.source, header)
                        }
                    })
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
                    ModuleRun {
                        module,
                        is_module: header.module_system,
                        import_all_modules: &import_all_modules,
                        options,
                        limits,
                        presentation,
                        recovers: observing && module.name == entry,
                    }
                    .execute(
                        &engine,
                        body,
                        public.as_mut(),
                        session,
                        observing.then_some(
                            &mut report as &mut dyn FnMut(crate::SourceCommandObservation<'_>),
                        ),
                        None,
                    )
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
