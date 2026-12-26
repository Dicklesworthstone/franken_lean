//! `fln run` and the drop-in `lean` over explicit source and `.olean` imports.
//! `fln run` presents FlN's raw result surface; `lean` presents the entry file's
//! command output through that door's own printer. FlN can retain the entry's
//! exact final executed bytecode and a sidecar binding the complete import program.
use super::*;
use fln::source_check::modules::execution::{
    SourceProgramExecution, SourceProgramLimits, preflight_lean_source_program,
    preflight_source_program, preflight_source_program_headers,
};

const SCHEMA: &str = "fln.source-program/1";
const MAX_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

/// How a source program's outcome is presented: FlN's raw result surface, or
/// the drop-in `lean` door, which prints what the entry file's own commands
/// print and reports a failure in that door's own form.
#[derive(Clone, Copy)]
pub(in crate::source_check) enum Presentation {
    Fln { json: bool },
    Lean,
}

/// The Lean door always uses the checked printers in its actual import world.
/// A missing printer is a refusal, including in an explicit prelude world.
fn evaluation_presentation(presentation: Presentation) -> fln::EvaluationPresentation {
    match presentation {
        Presentation::Fln { .. } => fln::EvaluationPresentation::PreferRaw,
        Presentation::Lean => fln::EvaluationPresentation::Lean,
    }
}

/// A Lake target with observable commands needs the same checked execution as
/// `lean -o`. Declaration records cannot replay guards, VM exits or messages.
pub(in crate::source_check) struct CommandBuild {
    receipt: SourceOleanImport,
    macros: Option<(
        fln::source_check::modules::SourceModuleDeferredMacroInputs,
        usize,
    )>,
    limits: SourceProgramLimits,
}

impl CommandBuild {
    pub(in crate::source_check) fn new(
        base: ModuleBuildBase,
        modules: SourceModuleCheckLimits,
    ) -> (Self, Option<ImportPostureReport>) {
        let (receipt, macros, report) = match base {
            ModuleBuildBase::Ordinary(None) => {
                (SourceOleanImport::empty(&fln::KVMap::new()), None, None)
            }
            ModuleBuildBase::Ordinary(Some(base)) => {
                let (receipt, report) = *base;
                (receipt, None, Some(report))
            }
            ModuleBuildBase::ImportedMacros(base) => {
                let (base, report) = *base;
                (
                    base.receipt,
                    Some((base.input, base.ir_bytes)),
                    Some(report),
                )
            }
        };
        let execution =
            fln::EngineExecutionLimits::for_user_program(modules.source.admission.kernel);
        (
            Self {
                receipt,
                macros,
                limits: SourceProgramLimits { execution, modules },
            },
            report,
        )
    }

    pub(in crate::source_check) fn compile(
        &self,
        modules: &[SourceModuleInput<'_>],
        targets: fln::source_check::modules::execution::SourceArtifactTargets<'_>,
        budget: fln::OleanWriteBudget,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<Outcome<(ModuleProducts, Option<ModuleMacroReport>)>, BuildBaseFailure> {
        use fln::source_check::modules::execution::{
            SourceProgramArtifactError, SourceProgramArtifacts, SourceProgramExecutionError,
        };
        use fln::source_check::modules::persisted::{
            ModuleDecision, ModuleProvenance, ModuleRecordLookup, ModuleRecordWrite,
        };
        let options = fln::KVMap::new();
        let mut messages = Vec::new();
        let mut remaining = MAX_OUTPUT_BYTES;
        let mut validate = |name: &Name, commands: &fln::SourceCommandBatchExecution| {
            // Judge every module before its dependents run. A guard can
            // consume a message or reject a successfully evaluated command.
            validate_module_exits(name, commands)
                .map_err(|error| (error.class, error.detail, error.authority))?;
            let source = modules
                .iter()
                .find(|input| input.name == name)
                .ok_or_else(|| ("internal-fault", "missing command source".to_owned(), false))?
                .source;
            let file = source_import_relative_path(name)
                .map_err(|error| (error.class(), error.to_string(), false))?;
            let output = render_lean_source_commands(
                commands,
                crate::WarningSink::Print {
                    file: &file.to_string_lossy(),
                    source,
                },
            );
            if output.exit_code != 0 || commands.has_command_errors() {
                let class = match output.exit_code {
                    3 => "inconclusive",
                    4 => "internal-fault",
                    CAPABILITY_NOT_IMPLEMENTED_EXIT => "unsupported",
                    _ => "input",
                };
                let detail = format!(
                    "module `{}`: {}{}",
                    name.to_display_string(),
                    output.stdout,
                    output.stderr
                );
                return Err((class, detail, false));
            }
            remaining = remaining.checked_sub(output.stdout.len()).ok_or_else(|| {
                (
                    "resource",
                    "source program output exceeds 16 MiB".to_owned(),
                    false,
                )
            })?;
            if !output.stdout.is_empty() {
                messages.push((name.clone(), output.stdout));
            }
            Ok(())
        };
        let execution_failure = |error| match error {
            SourceProgramExecutionError::Validation { error, .. } => error,
            SourceProgramExecutionError::Source(error) => {
                let (class, authority, _) = error.disposition();
                (class, error.to_string(), authority)
            }
        };
        let encode_failure = |error: fln::source_check::modules::SourceModuleBuildError| {
            let (class, authority, _) = error.disposition();
            (class, error.to_string(), authority)
        };
        let mut report = None;
        let built = if let Some((input, bytes)) = &self.macros {
            let vm_cancel = cancellation.map(|probe| move || probe.is_cancelled());
            let (executed, artifacts) = self
                .receipt
                .execute_lean_source_modules_with_deferred_macro_artifacts(
                    modules,
                    targets,
                    &options,
                    self.limits,
                    input.clone(),
                    vm_cancel.as_ref().map(|poll| poll as &_),
                    fln::EvaluationPresentation::Lean,
                    &mut |_, _| {},
                    &mut validate,
                    budget,
                )
                .map_err(encode_failure)?;
            let attempts = macros::Report::from_attempts(
                *bytes,
                &executed.attempts,
                executed.completed_vm_usage.steps,
                executed.tree_usage.visits,
            )
            .map_err(|error| (error.class, error.detail, error.authority))?;
            report = Some(ModuleMacroReport {
                json: attempts.json(),
                sentence: attempts.sentence(),
            });
            macros::result(executed.outcome)
                .map_err(execution_failure)?
                .map_complete(|execution| SourceProgramArtifacts {
                    execution,
                    artifacts,
                })
        } else {
            self.receipt
                .execute_lean_source_modules_with_artifacts(
                    modules,
                    targets,
                    &options,
                    self.limits,
                    cancellation,
                    fln::EvaluationPresentation::Lean,
                    &mut |_, _| {},
                    &mut validate,
                    budget,
                )
                .map_err(|error| match error {
                    SourceProgramArtifactError::Execution(error) => execution_failure(error),
                    SourceProgramArtifactError::Encode(error) => encode_failure(error),
                })?
        };
        Ok(built.map_complete(|built| {
            let modules: Vec<_> = built
                .execution
                .modules
                .into_iter()
                .map(|module| ModuleProvenance {
                    name: module.module,
                    decision: ModuleDecision::Elaborated,
                    key: None,
                    record: ModuleRecordLookup::NotConsulted,
                    record_write: ModuleRecordWrite::NotAttempted,
                    result_root: module.commands.batch.result_logical_root.get(),
                })
                .collect();
            (
                ModuleProducts {
                    artifacts: built.artifacts,
                    elaborated_modules: modules.len(),
                    modules,
                    reused_modules: 0,
                    persisted_modules: 0,
                    messages,
                },
                report,
            )
        }))
    }
}

fn failure(error: Failure, presentation: Presentation) -> MultiplexerOutput {
    let json = match presentation {
        Presentation::Fln { json } => json,
        Presentation::Lean => {
            return source_failure(
                error.class,
                &error.detail,
                error.authority,
                SourcePresentation::Lean,
                error.exit,
            );
        }
    };
    let detail = BoundedText::new(error.detail);
    let stderr = if json {
        format!(
            "{{\"schema\":{},\"outcome\":\"error\",\"authority\":{},\"class\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
            json_string(SCHEMA),
            error.authority,
            json_string(error.class),
            json_string(detail.text()),
            detail.truncated(),
        )
    } else {
        format!(
            "fln run: {}: {}{}\n",
            error.class,
            detail.text(),
            if detail.truncated() {
                " [detail truncated]"
            } else {
                ""
            },
        )
    };
    MultiplexerOutput::failure(stderr, error.exit)
}

fn internal(detail: &str) -> Failure {
    Failure::new("internal-fault", detail, false, 4)
}

/// Preserve already completed effects in a JSON error without rerunning an
/// action or allowing failed module evidence to reach a dependent module.
fn failure_with_evaluation_output(
    mut error: Failure,
    presentation: Presentation,
    program: &SourceProgramExecution,
) -> MultiplexerOutput {
    let mut human_output = String::new();
    if error.class == "io-exception"
        && let Presentation::Fln { json } = presentation
    {
        'prefix: for module in &program.modules {
            if !json {
                let prefix =
                    source_evaluation::output_before_failure(&module.commands.batch.executions);
                match prefix {
                    Ok(prefix) => {
                        if let Err(limit) = append(&mut human_output, &prefix) {
                            error = limit;
                            break 'prefix;
                        }
                    }
                    Err(failed) => {
                        let (class, authority, exit) = failed.disposition();
                        error = Failure::new(class, &failed.to_string(), authority, exit);
                        break 'prefix;
                    }
                }
                if module
                    .commands
                    .batch
                    .executions
                    .iter()
                    .any(|execution| source_evaluation::check(execution).is_err())
                {
                    break 'prefix;
                }
                continue;
            }
            for execution in &module.commands.batch.executions {
                if let Err(capture) = crate::stdout_capture::evaluation(execution) {
                    let (class, exit) = crate::stdout_capture::error_disposition(capture);
                    error = Failure::new(
                        class,
                        &format!("evaluation stream transfer: {capture:?}"),
                        false,
                        exit,
                    );
                    break 'prefix;
                }
                if source_evaluation::check(execution).is_err() {
                    break 'prefix;
                }
            }
        }
    }
    let mut failed = failure(error, presentation);
    failed.stdout = human_output;
    failed
}

fn render_lean_diagnostic(
    display: &str,
    source: &[u8],
    at: usize,
    fallback: usize,
    tag: &str,
    message: String,
    exit: u8,
) -> Option<MultiplexerOutput> {
    let position = crate::source_position_at(source, at)
        .or_else(|| crate::source_position_at(source, fallback))?;
    let message = BoundedText::new(message);
    Some(MultiplexerOutput {
        stdout: format!(
            "{display}:{}:{}: {tag}: {}{}\n",
            position.line,
            position.column,
            message.text(),
            if message.truncated() {
                " [detail truncated]"
            } else {
                ""
            },
        ),
        stderr: String::new(),
        exit_code: exit,
    })
}

fn failure_in_source(
    error: Failure,
    presentation: Presentation,
    source: &[u8],
    display: &str,
) -> MultiplexerOutput {
    if matches!(presentation, Presentation::Lean)
        && let Some((at, tag, message)) = &error.lean_diagnostic
        && let Some(output) =
            render_lean_diagnostic(display, source, *at, 0, tag, message.clone(), error.exit)
    {
        return output;
    }
    failure(error, presentation)
}

fn module_failure(
    error: fln::source_check::modules::SourceModuleCheckError,
    presentation: Presentation,
    entry: &Name,
    source: &[u8],
    display: &str,
) -> MultiplexerOutput {
    let (class, authority, exit) = error.disposition();
    // Lean logs source diagnostics on stdout, using a one-based line and a
    // zero-based Unicode codepoint column. Preserve the typed frontend until
    // after locating it: flattening it first loses both the diagnostic name
    // and its token position. Errors without a token location use the known
    // command start; unsupported syntax and other nonanswers keep their
    // distinct operational failure presentation.
    if matches!(presentation, Presentation::Lean) {
        match &error {
            fln::source_check::modules::SourceModuleCheckError::Header {
                module,
                error: parse_error,
            } if module == entry && exit == 1 => {
                if let Some((at, tag, message)) = fln::lean_parse_diagnostic(parse_error)
                    && let Some(output) =
                        render_lean_diagnostic(display, source, at.0, 0, tag, message, exit)
                {
                    return output;
                }
            }
            fln::source_check::modules::SourceModuleCheckError::NonModuleImport {
                module,
                at,
                ..
            } if module == entry => {
                if let Some(output) = render_lean_diagnostic(
                    display,
                    source,
                    at.0,
                    0,
                    "error",
                    error.to_string(),
                    exit,
                ) {
                    return output;
                }
            }
            fln::source_check::modules::SourceModuleCheckError::Source {
                module,
                error:
                    fln::SourceCheckError::Scope {
                        offset: command_start,
                        message,
                        ..
                    },
            } if module == entry && exit == 1 => {
                let (at, tag, message) =
                    fln::lean_scope_diagnostic(source, fln_parse::BytePos(*command_start), message);
                if let Some(output) = render_lean_diagnostic(
                    display,
                    source,
                    at.0,
                    *command_start,
                    tag,
                    message,
                    exit,
                ) {
                    return output;
                }
            }
            fln::source_check::modules::SourceModuleCheckError::Source {
                module,
                error:
                    fln::SourceCheckError::Command {
                        offset: command_start,
                        error: cause,
                        ..
                    },
            } if module == entry => {
                if let Some((at, tag, message)) =
                    cause.lean_command_diagnostic(source, fln_parse::BytePos(*command_start))
                    && let Some(output) = render_lean_diagnostic(
                        display,
                        source,
                        at.0,
                        *command_start,
                        tag,
                        message,
                        exit,
                    )
                {
                    return output;
                }
            }
            _ => {}
        }
    }
    failure(
        Failure::new(class, &error.to_string(), authority, exit),
        presentation,
    )
}

fn evaluation_error(error: source_evaluation::Error) -> Failure {
    let (class, authority, exit) = error.disposition();
    Failure::new(class, &error.to_string(), authority, exit)
}

fn append(output: &mut String, text: &str) -> Result<(), Failure> {
    if output
        .len()
        .checked_add(text.len())
        .is_none_or(|len| len > MAX_OUTPUT_BYTES)
    {
        return Err(Failure::resource("source program output exceeds 16 MiB"));
    }
    output
        .try_reserve(text.len())
        .map_err(|_| Failure::resource("could not reserve source program output"))?;
    output.push_str(text);
    Ok(())
}

fn with_observed_prefix(
    mut failed: MultiplexerOutput,
    observed: Option<MultiplexerOutput>,
) -> MultiplexerOutput {
    let Some(mut observed) = observed else {
        return failed;
    };
    if observed.exit_code != 0 && !(observed.exit_code == 1 && observed.stderr.is_empty()) {
        return observed;
    }
    if let Err(error) = append(&mut observed.stdout, &failed.stdout) {
        return failure(error, Presentation::Lean);
    }
    failed.stdout = observed.stdout;
    failed
}

type CachedOleanSlot = std::sync::Arc<std::sync::Mutex<Option<std::sync::Arc<SourceOleanImport>>>>;

/// Process-local cache of council-admitted `.olean` import closures keyed by
/// exact `(olean_roots, artifact bytes)` digest. Only consulted on read-only
/// `lean` captures with no imported user macros; never weakens admission
/// authority.
///
/// The key also says whether the capture reads per-module views: a sealed base image
/// answers one plain file, and has none to give a file with local imports.
#[derive(Default)]
pub struct LeanImportBaseCache {
    slots: std::sync::Mutex<
        std::collections::BTreeMap<(fln_hash::domain::Digest, bool), CachedOleanSlot>,
    >,
}

impl LeanImportBaseCache {
    pub fn new() -> Self {
        Self::default()
    }

    fn slot(&self, key: (fln_hash::domain::Digest, bool)) -> CachedOleanSlot {
        let mut map = self
            .slots
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        std::sync::Arc::clone(
            map.entry(key)
                .or_insert_with(|| std::sync::Arc::new(std::sync::Mutex::new(None))),
        )
    }
}

/// Legacy FlN inputs retain their bounded runner. Every Lean source file uses
/// ordinary module semantics, independently of whether `main` is invoked.
/// Header parsing and admission stay on a worker sized for imported declarations.
#[allow(clippy::too_many_arguments)]
pub(in crate::source_check) fn run(
    paths: &[PathBuf],
    max_bytes: usize,
    presentation: Presentation,
    publication: SourcePublication,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
    main_arguments: Option<Vec<String>>,
) -> Option<MultiplexerOutput> {
    run_with_capture(
        paths,
        max_bytes,
        presentation,
        publication,
        jobs,
        posture,
        vm_limits,
        main_arguments,
        false,
        None,
    )
    .0
}

pub(in crate::source_check) fn capture_lean(
    path: &Path,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
) -> (MultiplexerOutput, Vec<crate::CapturedLeanModule>) {
    let (output, modules) = run_with_capture(
        &[path.to_path_buf()],
        max_bytes,
        Presentation::Lean,
        SourcePublication::None,
        jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
        true,
        base_cache,
    );
    let output = output.unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the Lean source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    });
    (output, modules)
}

#[allow(clippy::too_many_arguments)]
fn run_with_capture(
    paths: &[PathBuf],
    max_bytes: usize,
    presentation: Presentation,
    publication: SourcePublication,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
    main_arguments: Option<Vec<String>>,
    capture_modules: bool,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
) -> (Option<MultiplexerOutput>, Vec<crate::CapturedLeanModule>) {
    let ordinary_lean = matches!(presentation, Presentation::Lean);
    let sources = match read_source_batch(paths, max_bytes) {
        Ok(sources) => sources,
        Err(error) if ordinary_lean => {
            return (
                Some(source_failure(
                    error.class(),
                    &error.to_string(),
                    false,
                    SourcePresentation::Lean,
                    error.exit_code(),
                )),
                Vec::new(),
            );
        }
        Err(_) => return (None, Vec::new()),
    };
    let paths = paths.to_vec();
    run_loaded(
        paths,
        sources,
        EntryOrigin::File,
        None,
        max_bytes,
        presentation,
        publication,
        jobs,
        posture,
        vm_limits,
        main_arguments,
        capture_modules,
        base_cache,
        None,
    )
}

pub(in crate::source_check) fn run_stdin(
    source: Vec<u8>,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> Option<MultiplexerOutput> {
    run_loaded(
        vec![PathBuf::from("_stdin.lean")],
        vec![source],
        EntryOrigin::StandardInput,
        None,
        max_bytes,
        Presentation::Lean,
        SourcePublication::None,
        jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
        false,
        None,
        None,
    )
    .0
}

pub(in crate::source_check) fn run_package(
    program: PackageProgram,
    arguments: Option<Vec<String>>,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    let PackageProgram {
        entry_path,
        root,
        modules,
    } = program;
    let (names, sources) = modules.into_iter().unzip();
    run_loaded(
        vec![entry_path],
        sources,
        EntryOrigin::File,
        Some((root, names)),
        max_bytes,
        Presentation::Lean,
        SourcePublication::None,
        jobs,
        posture,
        vm_limits,
        arguments,
        false,
        None,
        None,
    )
    .0
    .unwrap_or_else(|| {
        failure(
            internal("the package source route lost its import context"),
            Presentation::Lean,
        )
    })
}

/// Check and lower a Lake executable `PackageProgram` through the authoritative
/// K1 + independent-checker source pipeline and return its validated FLBC bytes
/// in memory for `--backend iron` / `--backend c` codegen.
pub(in crate::source_check) fn compile_package_flbc(
    program: PackageProgram,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> Result<Vec<u8>, MultiplexerOutput> {
    let PackageProgram {
        entry_path,
        root,
        modules,
    } = program;
    let (names, sources) = modules.into_iter().unzip();
    let flbc_sink: std::sync::Arc<std::sync::Mutex<Option<Vec<u8>>>> =
        std::sync::Arc::new(std::sync::Mutex::new(None));
    let output = run_loaded(
        vec![entry_path],
        sources,
        EntryOrigin::File,
        Some((root, names)),
        max_bytes,
        Presentation::Fln { json: false },
        SourcePublication::None,
        jobs,
        posture,
        vm_limits,
        None,
        false,
        None,
        Some(std::sync::Arc::clone(&flbc_sink)),
    )
    .0
    .unwrap_or_else(|| {
        failure(
            internal("the package FLBC compile route lost its import context"),
            Presentation::Lean,
        )
    });
    if output.exit_code != 0 {
        return Err(output);
    }
    let bytes = flbc_sink.lock().ok().and_then(|mut guard| guard.take());
    bytes.ok_or_else(|| {
        failure(
            Failure::new(
                "execution",
                "entry module has no executed definition or #eval command to lower to native FLBC",
                true,
                1,
            ),
            Presentation::Lean,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn run_loaded(
    paths: Vec<PathBuf>,
    mut sources: Vec<Vec<u8>>,
    origin: EntryOrigin,
    package: Option<(PathBuf, Vec<Name>)>,
    max_bytes: usize,
    presentation: Presentation,
    publication: SourcePublication,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
    main_arguments: Option<Vec<String>>,
    capture_modules: bool,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
    flbc_sink: Option<std::sync::Arc<std::sync::Mutex<Option<Vec<u8>>>>>,
) -> (Option<MultiplexerOutput>, Vec<crate::CapturedLeanModule>) {
    let ordinary_lean = matches!(presentation, Presentation::Lean);
    let captured_modules: std::sync::Arc<std::sync::Mutex<Vec<crate::CapturedLeanModule>>> =
        std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let captured_for_worker = std::sync::Arc::clone(&captured_modules);
    // Only `lake exe` runs a package's `main`; `lake lean` passes no arguments.
    let build_log = package.is_some() && main_arguments.is_some();
    let cli_overrides = super::reuse::current_cli_import_overrides();
    let worker = std::thread::Builder::new()
        .name("fln-imported-source-run".to_owned())
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || super::reuse::with_cli_import_overrides(cli_overrides, move || fln_parse::extensions::with_file_history(move || {
            let _header_warmup = (jobs.get() >= 2).then(|| crate::source_check::HeaderWarmup::start(jobs.get()));
            let mut main_entered = false;
            let output = crate::stdout_capture::optional_json(
                matches!(presentation, Presentation::Fln { json: true }), SCHEMA, || {
            // The pin names the file as the command line did, and standard input `<stdin>`.
            let display = match origin {
                EntryOrigin::StandardInput => "<stdin>".to_owned(),
                EntryOrigin::File => paths
                    .first()
                    .map(|path| path.display().to_string())
                    .unwrap_or_else(|| "<stdin>".to_owned()),
            };
            let entry_source = if ordinary_lean {
                sources.first().cloned().unwrap_or_default()
            } else {
                Vec::new()
            };
            let headers = match sources
                .iter()
                .map(|source| parse_source_header(source))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(headers) => headers,
                Err(error) if ordinary_lean => {
                    let (class, authority, exit) = fln::source_check::classify_parse_error(&error);
                    if exit == 1
                        && let Some((at, tag, message)) = fln::lean_parse_diagnostic(&error)
                        && let Some(output) = render_lean_diagnostic(
                            &display,
                            &entry_source,
                            at.0,
                            0,
                            tag,
                            message,
                            1,
                        )
                    {
                        return Some(output);
                    }
                    return Some(failure(
                        Failure::new(class, &error.to_string(), authority, exit),
                        presentation,
                    ));
                }
                Err(_) => return None,
            };
            if !ordinary_lean && !headers.iter().any(|header| header.prelude || header.module_system || !header.imports.is_empty()) {
                return None;
            }
            // Explicit source batches keep their existing caller-ordered route.
            // A prelude must never fall through to that route's synthetic seed.
            if paths.len() != 1 {
                return headers.iter().any(|header| header.prelude || header.module_system).then(|| {
                    failure(Failure::input("a prelude or module-system source program requires one entry path"), presentation)
                });
            }
            let macro_config = match macros::Config::from_environment() {
                Ok(config) => config,
                Err(error) => return Some(failure(error, presentation)),
            };
            // The established source-only runner resolves an unambiguous root
            // among bounded ancestors. Preserve that route before the import
            // loader (whose explicit module root is the entry's directory).
            // A transitive `prelude` still requires an empty, isolated world.
            // Imported syntax is parsed only after the captured artifact
            // grammar is installed by the explicit macro session.
            let local = (macro_config.is_none() && !ordinary_lean && !headers[0].prelude && !headers[0].module_system)
                .then(|| discover_source_closure(paths[0].clone(), max_bytes));
            match &local {
                Some(Ok(discovered))
                    if discovered.sources.iter().all(|source| {
                        parse_source_header(source).is_ok_and(|header| {
                            !header.prelude && !header.module_system
                                && fln::partition_source_module(source)
                                    .is_ok_and(|module| module.imports == header.imports)
                        })
                    }) =>
                {
                    return None;
                }
                _ => {}
            }
            let total = sources.iter().map(Vec::len).sum();
            let loaded = match if let Some((root, names)) = package {
                load_package(names, sources, &root, max_bytes)
            } else if matches!(origin, EntryOrigin::StandardInput) {
                load_lean_stdin(sources.remove(0), max_bytes)
            } else if matches!(&publication, SourcePublication::LeanArtifacts { .. }) {
                load_lean_output(&paths, sources, total, max_bytes)
            } else if ordinary_lean {
                load_lean(&paths, sources, total, max_bytes)
            } else {
                load(&paths, sources, total, SourceBudget::with_bytes(max_bytes))
            } {
                Ok(loaded) => loaded,
                Err(error) => {
                    return Some(failure_in_source(
                        error,
                        presentation,
                        &entry_source,
                        &display,
                    ));
                }
            };
            let loaded = crate::output::CliFastExit::new(loaded);
            let Inputs::Modules { names, sources } = &loaded.inputs else {
                return None;
            };
            let explicit_world = ordinary_lean || loaded.has_external_imports()
                || sources.iter().any(|source| {
                    parse_source_header(source).is_ok_and(|header| header.prelude || header.module_system)
                });
            if !explicit_world {
                return None;
            }
            let bind_sidecar = matches!(&publication, SourcePublication::Flbc { sidecar: Some(_), .. });
            let mut limits = SourceProgramLimits::new(fln::EngineExecutionLimits::for_user_program(
                fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES),
            ));
            limits.execution.vm = vm_limits;
            // The command loop's own thread is one of the jobs.
            limits.execution.proof_workers = jobs.get() - 1;
            // `lean` prints values and publishes no program of an evaluation.
            limits.execution.kept_printers = ordinary_lean;
            limits.modules.source.max_bytes = max_bytes;
            if ordinary_lean {
                // The pin's `lean` has no limit on commands. One takes at least a byte, so here
                // the bytes are what is limited.
                limits.modules.source.max_commands = max_bytes;
            }
            // A caller that keeps imports between requests may have this one already, and
            // imported macros read each module's own declarations.
            if macro_config.is_none() && base_cache.is_none() {
                loaded.foresee(jobs, posture, limits.modules);
            }
            let inputs: Vec<_> = names.iter().zip(sources).map(|(name, source)| {
                SourceModuleInput { name, source }
            }).collect();
            let mut preflight_limits = limits.modules;
            preflight_limits.source.worker_threads = jobs.get();
            // Unless the imports bring syntax, the source is checked while they are read. What
            // that finds is looked at in its turn: an import that cannot be read, and all else
            // that comes before, is reported first.
            let mut checked_beside = None;
            if ordinary_lean
                && macro_config.is_none()
                && jobs.get() >= 2
                && loaded.has_external_imports()
                && matches!(macros::roots_may_provide_user_extensions(&loaded.olean_roots), Ok(false))
            {
                checked_beside = Some(std::thread::scope(|scope| {
                    // The outcome is kept, and `resolve_macros` asks for it.
                    let reader = scope.spawn(|| {
                        let _ = loaded.oleans();
                    });
                    let checked = preflight_lean_source_program(&inputs, preflight_limits);
                    let _ = reader.join();
                    checked
                }));
            }
            let macro_inputs = match loaded.resolve_macros(macro_config.as_ref(), bind_sidecar) {
                Ok(prepared) => prepared,
                Err(error) => {
                    return Some(failure_in_source(error, presentation, &sources[0], &display));
                }
            };
            if let Err(error) = preflight_publication(&publication) {
                return Some(failure(error, presentation));
            }
            if let SourcePublication::LeanArtifacts { olean, ilean } = &publication {
                // The entry may be a symlink, and filesystem discovery may
                // have loaded additional local sources. Protect every source
                // actually used to prepare the module, including its real path.
                let mut source_paths = paths.clone();
                for input in &paths {
                    match std::fs::canonicalize(input) {
                        Ok(canonical) => source_paths.push(canonical),
                        Err(error) => return Some(failure(Failure::io(input, error), presentation)),
                    }
                }
                for name in names.iter().skip(1) {
                    match module_path(&loaded.source_root, name) {
                        Ok(input) => source_paths.push(input),
                        Err(error) => return Some(failure(error, presentation)),
                    }
                }
                let imports = match loaded.oleans() {
                    Ok(imports) => imports,
                    Err(error) => {
                        return Some(failure_in_source(error, presentation, &sources[0], &display));
                    }
                };
                let mut imported_paths = Vec::new();
                if let Some(prepared) = &macro_inputs {
                    let policy = &prepared.partition_path;
                    match std::fs::canonicalize(policy) {
                        Ok(canonical) => imported_paths.push(canonical),
                        Err(error) => return Some(failure(Failure::io(policy, error), presentation)),
                    }
                    imported_paths.push(policy.clone());
                }
                for import in imports {
                    let mut family: Vec<_> = import.paths().map(Path::to_path_buf).collect();
                    // The selected provider's code companion must survive
                    // alongside the exact logical parts used by this build.
                    for suffix in ["ir", "ir.sig", "ilean"] {
                        let companion = import.artifact_path().with_extension(suffix);
                        if companion.is_file() {
                            family.push(companion);
                        }
                    }
                    for input in family {
                        match std::fs::canonicalize(&input) {
                            Ok(canonical) => imported_paths.push(canonical),
                            Err(error) => return Some(failure(Failure::io(&input, error), presentation)),
                        }
                        imported_paths.push(input);
                    }
                }
                for output in lean_output_paths(olean.as_deref(), ilean.as_deref()) {
                    if source_paths.iter().any(|input| output_paths_alias(input, &output)) {
                        return Some(failure(Failure::input(
                            "module output must not replace a source input",
                        ), presentation));
                    }
                    if imported_paths.iter().any(|input| output_paths_alias(input, &output)) {
                        return Some(failure(Failure::input(
                            "module output must not replace an imported artifact",
                        ), presentation));
                    }
                }
                if macro_inputs.is_some() && ilean.is_some() {
                    return Some(failure(Failure::new(
                        "capability",
                        ".ilean references for imported macro execution are unavailable",
                        false, CAPABILITY_NOT_IMPLEMENTED_EXIT,
                    ), presentation));
                }
            }
            // Preserve graph/header/byte limits before admission. Imported
            // macro sessions parse bodies after the selected grammar is bound.
            let preflight = if macro_inputs.is_some() {
                preflight_source_program_headers(&inputs, preflight_limits, ordinary_lean)
                    .map(|()| None)
            } else if let Some(checked) = checked_beside {
                checked.map(Some)
            } else if ordinary_lean {
                preflight_lean_source_program(&inputs, preflight_limits).map(Some)
            } else {
                preflight_source_program(&inputs, preflight_limits).map(Some)
            };
            let checked_syntax = match preflight {
                Ok(checked) => checked,
                Err(error)
                    if ordinary_lean
                        && fln::source_check::modules::execution::lean_preflight_allows_command_continuation(
                            &error, &inputs, &names[0],
                        ) =>
                {
                    None
                }
                Err(error) => {
                    return Some(module_failure(
                        error,
                        presentation,
                        &names[0],
                        &sources[0],
                        &display,
                    ));
                }
            };
            if matches!(&publication, SourcePublication::LeanArtifacts { ilean: Some(_), .. })
                && let Err(error) = preflight_ilean(&inputs)
            {
                return Some(failure(error, presentation));
            }
            let cached_receipt: Option<std::sync::Arc<SourceOleanImport>> =
                if macro_inputs.is_none()
                    && ordinary_lean
                    && let Some(cache) = base_cache.as_ref()
                    && let Some(key) = match loaded.closure_cache_key() {
                        Ok(key) => key,
                        Err(error) => {
                            return Some(failure_in_source(
                                error,
                                presentation,
                                &sources[0],
                                &display,
                            ));
                        }
                    }
                {
                    let slot = cache.slot((key, loaded.needs_module_views()));
                    let mut guard = slot
                        .lock()
                        .unwrap_or_else(|poisoned| poisoned.into_inner());
                    if let Some(existing) = guard.as_ref() {
                        Some(std::sync::Arc::clone(existing))
                    } else {
                        let (_, admitted) = match loaded.base_engine(
                            || Ok(fln::Engine::from_environment(fln::Environment::new())),
                            jobs,
                            posture,
                            macro_inputs.as_ref(),
                            // The next file of this cache can ask for other views.
                            None,
                        ) {
                            Ok(base) => base,
                            Err(error) => {
                                return Some(failure_in_source(
                                    error,
                                    presentation,
                                    &sources[0],
                                    &display,
                                ));
                            }
                        };
                        let Some(admitted) = admitted else {
                            return Some(failure(
                                internal("external import closure returned no receipt"),
                                presentation,
                            ));
                        };
                        let arc = std::sync::Arc::new(admitted.receipt);
                        *guard = Some(std::sync::Arc::clone(&arc));
                        Some(arc)
                    }
                } else {
                    None
                };
            let mut base = crate::output::CliFastExit::new(if cached_receipt.is_some() {
                None
            } else {
                match loaded.base_engine(
                    || Ok(fln::Engine::from_environment(fln::Environment::new())),
                    jobs,
                    posture,
                    macro_inputs.as_ref(),
                    Some(limits.modules),
                ) {
                    Ok((_, base)) => base,
                    Err(error) => {
                        return Some(failure_in_source(error, presentation, &sources[0], &display));
                    }
                }
            });
            if matches!(&publication, SourcePublication::LeanArtifacts { ilean: Some(_), .. })
                && let Some(owned) = &mut *base
            {
                owned.receipt.retain_projection_for_session();
            }
            let mut empty;
            let mut macro_artifacts = None;
            let evaluation_presentation = evaluation_presentation(presentation);
            let mut macro_report = None;
            let mut compiled_artifacts = None;
            let write_budget = fln::OleanWriteBudget {
                max_bytes: 64 * 1024 * 1024,
                ..fln::OleanWriteBudget::default()
            };
            let capture_olean = matches!(&publication, SourcePublication::LeanArtifacts { olean: Some(_), .. });
            let sink = crate::WarningSink::Print { file: &display, source: &sources[0] };
            let mut observed_prefix = None;
            let mut observe = |module: &Name, observations: fln::SourceCommandObservation<'_>| {
                if module == &names[0] && !observations.is_complete() {
                    observed_prefix = Some(crate::render_lean_source_observation(observations, sink));
                }
            };
            let execution = if let Some(mut prepared) = macro_inputs {
                macro_artifacts = prepared.sidecar_inputs.take();
                if bind_sidecar && macro_artifacts.is_none() {
                    return Some(failure(internal("missing imported macro sidecar inputs"), presentation));
                }
                let receipt = match &mut *base {
                    Some(base) => &mut base.receipt,
                    None => {
                        empty = SourceOleanImport::empty(&fln::KVMap::new());
                        &mut empty
                    }
                };
                if let Err(error) = prepared.enable_syntax(receipt) {
                    return Some(failure(error, presentation));
                }
                let (macro_inputs, ir_bytes) = match prepared.into_inputs(receipt, Some(vm_limits)) {
                    Ok(inputs) => inputs,
                    Err(error) => return Some(failure(error, presentation)),
                };
                if ordinary_lean {
                    let mut validate = |module: &Name, commands: &fln::SourceCommandBatchExecution| {
                        validate_lean_module(module, commands, (module == &names[0]).then_some(sink))
                    };
                    let executed = if capture_olean {
                        match receipt.execute_lean_source_modules_with_deferred_macro_artifacts(
                            &inputs, &names[0], &fln::KVMap::new(), limits,
                            macro_inputs, None, evaluation_presentation,
                            &mut observe, &mut validate, write_budget,
                        ) {
                            Ok((executed, artifacts)) => {
                                compiled_artifacts = Some(artifacts);
                                executed
                            }
                            Err(error) => {
                                let (class, authority, exit) = error.disposition();
                                let failed = failure(Failure::new(class, &error.to_string(), authority, exit), presentation);
                                return Some(with_observed_prefix(failed, observed_prefix));
                            }
                        }
                    } else {
                        receipt.execute_lean_source_modules_with_deferred_imported_macros_and_observer(
                            &inputs, &names[0], &fln::KVMap::new(), limits,
                            macro_inputs, None, evaluation_presentation,
                            &mut observe, &mut validate,
                        )
                    };
                    macro_report = match macros::Report::from_attempts(
                        ir_bytes, &executed.attempts, executed.completed_vm_usage.steps,
                        executed.tree_usage.visits,
                    ) {
                        Ok(report) => Some(report),
                        Err(error) => return Some(failure(error, presentation)),
                    };
                    macros::result(executed.outcome).map_err(|error| match error {
                        fln::source_check::modules::execution::SourceProgramExecutionError::Source(error) => {
                            module_failure(error, presentation, &names[0], &sources[0], &display)
                        }
                        fln::source_check::modules::execution::SourceProgramExecutionError::Validation { error, .. } => error,
                    })
                } else {
                    let executed = receipt.execute_source_modules_with_deferred_imported_macros(
                        &inputs, &names[0], &fln::KVMap::new(), limits,
                        macro_inputs, None, evaluation_presentation,
                    );
                    macro_report = match macros::Report::from_attempts(
                        ir_bytes, &executed.attempts, executed.completed_vm_usage.steps,
                        executed.tree_usage.visits,
                    ) {
                        Ok(report) => Some(report),
                        Err(error) => return Some(failure(error, presentation)),
                    };
                    macros::result(executed.outcome).map_err(|error| match error {
                        fln::source_check::modules::execution::SourceProgramExecutionError::Source(error) => {
                            module_failure(error, presentation, &names[0], &sources[0], &display)
                        }
                        fln::source_check::modules::execution::SourceProgramExecutionError::Validation { error, .. } => match error {},
                    })
                }
            } else if ordinary_lean {
                let receipt: &SourceOleanImport = match cached_receipt.as_deref() {
                    Some(receipt) => receipt,
                    None => match &*base {
                        Some(base) => &base.receipt,
                        None => {
                            empty = SourceOleanImport::empty(&fln::KVMap::new());
                            &empty
                        }
                    },
                };
                let mut validate = |module: &Name, commands: &fln::SourceCommandBatchExecution| {
                    validate_lean_module(module, commands, (module == &names[0]).then_some(sink))
                };
                let execution_failure = |error| match error {
                    fln::source_check::modules::execution::SourceProgramExecutionError::Source(error) => {
                        module_failure(error, presentation, &names[0], &sources[0], &display)
                    }
                    fln::source_check::modules::execution::SourceProgramExecutionError::Validation { error, .. } => error,
                };
                if capture_olean {
                    receipt.execute_lean_source_modules_with_artifacts(
                        &inputs, &names[0], &fln::KVMap::new(), limits, None, evaluation_presentation,
                        &mut observe, &mut validate, write_budget,
                    )
                    .map(|outcome| outcome.map_complete(|built| {
                        compiled_artifacts = Some(built.artifacts);
                        built.execution
                    }))
                    .map_err(|error| match error {
                        fln::source_check::modules::execution::SourceProgramArtifactError::Execution(error) => execution_failure(error),
                        fln::source_check::modules::execution::SourceProgramArtifactError::Encode(error) => {
                            let (class, authority, exit) = error.disposition();
                            failure(Failure::new(class, &error.to_string(), authority, exit), presentation)
                        }
                    })
                } else {
                    receipt.execute_lean_source_modules_with_observer_and_validation(
                        &inputs, checked_syntax.as_ref(), &names[0], &fln::KVMap::new(), limits, None,
                        evaluation_presentation,
                        &mut observe, &mut validate,
                    ).map_err(execution_failure)
                }
            } else {
                let receipt = match &*base {
                    Some(base) => &base.receipt,
                    None => {
                        empty = SourceOleanImport::empty(&fln::KVMap::new());
                        &empty
                    }
                };
                receipt.execute_source_modules_with_presentation(
                    &inputs, &names[0], &fln::KVMap::new(), limits, None, evaluation_presentation,
                )
                .map_err(|error| module_failure(error, presentation, &names[0], &sources[0], &display))
            };
            let completed = crate::output::CliFastExit::new(match execution {
                Ok(Outcome::Complete(completed)) => completed,
                Ok(Outcome::Inconclusive(reason)) => return Some(with_observed_prefix(failure(Failure::new(
                    "inconclusive", &format!("source program did not finish: {reason:?}"), false, 3,
                ), presentation), observed_prefix)),
                Ok(Outcome::InternalFault(fault)) => return Some(with_observed_prefix(failure(Failure::new(
                    "internal-fault", &format!("source program faulted: {fault:?}"), false, 4,
                ), presentation), observed_prefix)),
                Err(output) => return Some(with_observed_prefix(output, observed_prefix)),
            });
            Some(match presentation {
                Presentation::Lean => match lean_output(
                    &completed,
                    &names[0],
                    headers[0].prelude && !loaded.reaches(&Name::from_components(["Init"])),
                    crate::WarningSink::Print {
                        file: &display,
                        source: &sources[0],
                    },
                ) {
                    Ok(output) => {
                        let mut final_output = match main_arguments.as_ref() {
                            Some(arguments) => {
                                main_entered = true;
                                let frontend = if build_log {
                                    build_log_output(output)
                                } else {
                                    output
                                };
                                main_output(&completed, arguments, limits.execution, frontend)
                            }
                            None => output,
                        };
                        if final_output.exit_code == 0
                            && let SourcePublication::LeanArtifacts { olean, ilean } = &publication
                        {
                            let artifact = compiled_artifacts.take().and_then(|artifacts| {
                                artifacts.into_iter().find(|artifact| artifact.name == names[0])
                            });
                            if olean.is_some() && artifact.is_none() {
                                return Some(failure(internal(
                                    "Lean compilation lost its checked entry artifact",
                                ), presentation));
                            }
                            let metadata = if let Some(path) = ilean {
                                // Artifact invocations own their import receipt; they do
                                // not use the capture API's shared admission cache.
                                // Move that exact receipt into the read-only metadata
                                // session instead of reopening inputs or cloning worlds.
                                if cached_receipt.is_some() {
                                    return Some(failure(internal(
                                        "Lean editor output requires an owned import receipt",
                                    ), presentation));
                                }
                                let receipt = base.take().map_or_else(
                                    || SourceOleanImport::empty(&fln::KVMap::new()),
                                    |base| base.receipt,
                                );
                                match prepare_ilean(receipt, &inputs, &names[0], limits.modules) {
                                    Ok(bytes) => Some((path.as_path(), bytes)),
                                    Err(error) => {
                                        let mut failed = failure(error, presentation);
                                        failed.stdout.insert_str(0, &final_output.stdout);
                                        failed.stderr.insert_str(0, &final_output.stderr);
                                        return Some(failed);
                                    }
                                }
                            } else {
                                None
                            };
                            if let Err(mut failed) = crate::lake_build::publish_lean_artifacts(
                                artifact, olean.as_deref(), metadata,
                            ) {
                                failed.stdout.insert_str(0, &final_output.stdout);
                                failed.stderr.insert_str(0, &final_output.stderr);
                                final_output = failed;
                            }
                        }
                        if capture_modules && final_output.exit_code == 0 {
                            let captured: Vec<crate::CapturedLeanModule> = completed
                                .modules
                                .iter()
                                .map(|module| crate::CapturedLeanModule {
                                    module: module.module.clone(),
                                    constants: module.commands.newly_admitted_constants(),
                                    attributes: module.commands.newly_admitted_attributes(),
                                })
                                .collect();
                            if let Ok(mut guard) = captured_for_worker.lock() {
                                *guard = captured;
                            }
                        }
                        final_output
                    }
                    Err(error) => failure(error, presentation),
                },
                Presentation::Fln { json } => {
                    let prepared = match prepare_publication(&publication, &completed, &inputs, &loaded, macro_artifacts.as_ref()) {
                        Ok(prepared) => prepared,
                        Err(error) => return Some(failure_with_evaluation_output(error, presentation, &completed)),
                    };
                    if let Some(sink) = &flbc_sink {
                        if let Err(error) = validate_exits(&completed) {
                            return Some(failure_with_evaluation_output(error, presentation, &completed));
                        }
                        if let Some(bytes) = completed
                            .modules
                            .last()
                            .and_then(|entry| entry.commands.batch.executions.last())
                            .map(|exec| exec.flbc_artifact.clone())
                            && let Ok(mut guard) = sink.lock()
                        {
                            *guard = Some(bytes);
                        }
                    }
                    // Validate and bound the complete report before linking
                    // either artifact. No recompile or second execution occurs.
                    match render(&completed, &names[0], loaded.total_bytes, base.as_ref(), json, prepared.as_ref(), macro_report.as_ref()) {
                        Ok(stdout) => match prepared.as_ref().map(|prepared| prepared.publish(fln::publish_file_atomic_new)).transpose() {
                            Ok(_) => MultiplexerOutput::success(stdout),
                            Err(error) => failure(error, presentation),
                        },
                        Err(error) => failure_with_evaluation_output(error, presentation, &completed),
                    }
                }
            })
            });
            match output {
                Some(output) if build_log && !main_entered => Some(build_log_output(output)),
                output => output,
            }
        })));
    let output = match worker {
        Err(error) => Some(failure(
            Failure::resource(format!("could not start imported source worker: {error}")),
            presentation,
        )),
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => Some(failure(
                internal("imported source worker panicked"),
                presentation,
            )),
        },
    };
    let modules = captured_modules
        .lock()
        .map(|mut guard| std::mem::take(&mut *guard))
        .unwrap_or_default();
    (output, modules)
}

/// Conservative output preflight includes the possible logical companions so
/// caller-selected metadata can never overwrite another requested family part.
fn lean_output_paths(olean: Option<&Path>, ilean: Option<&Path>) -> Vec<PathBuf> {
    let mut paths = Vec::new();
    if let Some(path) = olean {
        paths.push(path.to_path_buf());
        paths.push(path.with_extension("ir"));
        paths.push(path.with_extension("ir.sig"));
        for suffix in [".server", ".private"] {
            let mut name = path.as_os_str().to_os_string();
            name.push(suffix);
            paths.push(PathBuf::from(name));
        }
    }
    paths.extend(ilean.map(Path::to_path_buf));
    paths
}

/// The current metadata resolver observes named declarations and lexical scopes.
/// Refuse every other command before the ordinary execution door can perform
/// effects. Unsupported term/reference forms remain explicit metadata failures.
fn preflight_ilean(inputs: &[SourceModuleInput<'_>]) -> Result<(), Failure> {
    use fln_parse::command_scope::ScopeCommand;
    let unsupported = || {
        Failure::new(
            "capability",
            ".ilean output requires supported named declarations and lexical scopes; mixed command execution is unavailable",
            false,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    };
    let declaration = Name::from_components(["Lean", "Parser", "Command", "declaration"]);
    for input in inputs {
        let header = parse_source_header(input.source).map_err(|_| unsupported())?;
        let commands = fln_parse::command_scope::partition(&input.source[header.body_start.0..])
            .map_err(|_| unsupported())?;
        for (_, command) in commands {
            if let Some(scope) =
                fln_parse::command_scope::parse(command).map_err(|_| unsupported())?
            {
                if matches!(
                    scope,
                    ScopeCommand::Namespace(_)
                        | ScopeCommand::Section(_)
                        | ScopeCommand::SectionWithModifiers { .. }
                        | ScopeCommand::End(_)
                        | ScopeCommand::Open(_)
                        | ScopeCommand::OpenScoped(_)
                        | ScopeCommand::Universe(_)
                        | ScopeCommand::Trivia
                ) {
                    continue;
                }
                return Err(unsupported());
            }
            let parsed = fln_parse::parse_source_command(command).map_err(|_| unsupported())?;
            if parsed.kind() != fln::SourceCommandKind::Definition
                || parsed.syntax().kind() != Some(&declaration)
            {
                return Err(unsupported());
            }
        }
    }
    Ok(())
}

fn prepare_ilean(
    imported: SourceOleanImport,
    inputs: &[SourceModuleInput<'_>],
    entry: &Name,
    checking: SourceModuleCheckLimits,
) -> Result<Vec<u8>, Failure> {
    use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};
    let mut session = SourceModuleSession::from_lean_imports(
        imported,
        fln::KVMap::new(),
        checking,
        SourceModuleCacheLimits::default(),
    );
    let mut limits = fln::source_check::inspect::SourceIleanLimits::default();
    limits.source.max_source_bytes = checking.source.max_bytes;
    limits.source.max_modules = checking.max_modules;
    limits.source.max_commands = checking.source.max_commands;
    let metadata = session.ilean(inputs, entry, limits).map_err(|error| {
        let (class, authority, exit) = error.disposition();
        Failure::new(class, &error.to_string(), authority, exit)
    })?;
    let metadata = match metadata {
        Outcome::Complete(metadata) => metadata,
        Outcome::Inconclusive(reason) => {
            return Err(Failure::new(
                "inconclusive",
                &format!("module .ilean generation did not complete: {reason:?}"),
                false,
                3,
            ));
        }
        Outcome::InternalFault(fault) => {
            return Err(internal(&format!(
                "module .ilean generation faulted: {fault:?}"
            )));
        }
    };
    fln::encode_ilean(
        &metadata,
        fln::IleanBudget {
            max_bytes: 64 * 1024 * 1024,
            ..fln::IleanBudget::default()
        },
    )
    .map_err(|error| {
        if matches!(error, fln::IleanError::Budget { .. }) {
            Failure::resource(error.to_string())
        } else {
            internal(&error.to_string())
        }
    })
}

fn preflight_publication(publication: &SourcePublication) -> Result<(), Failure> {
    let (product, sidecar) = match publication {
        SourcePublication::None => return Ok(()),
        SourcePublication::LeanArtifacts { olean, ilean } => {
            let outputs = lean_output_paths(olean.as_deref(), ilean.as_deref());
            if outputs.is_empty() {
                return Err(internal("Lean artifact output has no destination"));
            }
            for (index, output) in outputs.iter().enumerate() {
                if output
                    .file_name()
                    .is_some_and(|name| name == ".fln-olean-build.lock")
                {
                    return Err(Failure::input(
                        "module output conflicts with a publisher lock",
                    ));
                }
                if outputs[..index]
                    .iter()
                    .any(|other| output_paths_alias(other, output))
                {
                    return Err(Failure::input(
                        "Lean artifact output paths must be distinct",
                    ));
                }
            }
            return Ok(());
        }
        SourcePublication::OleanSnapshot { .. } => {
            return Err(Failure::new(
                "capability",
                "standalone .olean snapshot publication is not implemented for explicit import source programs; imported module metadata and private artifact parts require their own export contract",
                false,
                CAPABILITY_NOT_IMPLEMENTED_EXIT,
            ));
        }
        SourcePublication::Flbc { path, sidecar } => (path.as_path(), sidecar.as_ref()),
    };
    if sidecar.is_some_and(|sidecar| output_paths_alias(product, &sidecar.path)) {
        return Err(Failure::new(
            "output",
            "the FLBC product and its sidecar must name different paths",
            true,
            1,
        ));
    }
    for path in std::iter::once(product).chain(sidecar.map(|sidecar| sidecar.path.as_path())) {
        match std::fs::symlink_metadata(path) {
            Ok(_) => {
                return Err(Failure::new(
                    "output",
                    &format!(
                        "output path {} already exists; no artifact was published",
                        path.display()
                    ),
                    true,
                    1,
                ));
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                let (class, authority, exit) = publication_failure_disposition(&error);
                return Err(Failure::new(
                    class,
                    &format!("could not inspect output {}: {error}", path.display()),
                    authority,
                    exit,
                ));
            }
        }
        let parent = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        match std::fs::metadata(parent) {
            Ok(metadata) if metadata.is_dir() => {}
            Ok(_) => {
                return Err(Failure::new(
                    "output",
                    &format!("output parent {} is not a directory", parent.display()),
                    true,
                    1,
                ));
            }
            Err(error) => {
                let (class, authority, exit) = publication_failure_disposition(&error);
                return Err(Failure::new(
                    class,
                    &format!(
                        "could not inspect output parent {}: {error}",
                        parent.display()
                    ),
                    authority,
                    exit,
                ));
            }
        }
    }
    Ok(())
}

struct PreparedSidecar<'a> {
    path: &'a Path,
    bytes: Vec<u8>,
    mode: fln::Mode,
    closure_root: fln::ContentRoot,
    product_root: fln::ContentRoot,
}

struct PreparedPublication<'a> {
    module: &'a Name,
    command: usize,
    product_path: &'a Path,
    product: &'a [u8],
    sidecar: Option<PreparedSidecar<'a>>,
}

fn prepare_publication<'a>(
    publication: &'a SourcePublication,
    program: &'a SourceProgramExecution,
    sources: &[SourceModuleInput<'_>],
    loaded: &Loaded,
    macros: Option<&fln::SourceMacroInputs>,
) -> Result<Option<PreparedPublication<'a>>, Failure> {
    let SourcePublication::Flbc { path, sidecar } = publication else {
        return Ok(None);
    };
    validate_exits(program)?;
    for module in &program.modules {
        if !module.commands.guards.is_empty() {
            let judged = render_lean_source_commands(&module.commands, crate::WarningSink::Discard);
            if judged.exit_code != 0 {
                let (class, authority) = match judged.exit_code {
                    3 => ("resource", false),
                    4 => ("internal-fault", false),
                    5 => ("capability", false),
                    _ => ("guard-msgs", true),
                };
                return Err(Failure::new(
                    class,
                    &format!(
                        "module `{}`: {}",
                        module.module.to_display_string(),
                        judged.stderr.trim_end()
                    ),
                    authority,
                    judged.exit_code,
                ));
            }
        }
    }
    let entry = program
        .modules
        .last()
        .ok_or_else(|| internal("source program has no entry for FLBC publication"))?;
    let final_execution = entry.commands.batch.executions.last().ok_or_else(|| {
        Failure::new(
            "execution",
            "entry module has no executed definition or #eval command to publish as FLBC",
            true,
            1,
        )
    })?;
    let command = entry
        .commands
        .execution_command_indices
        .last()
        .copied()
        .ok_or_else(|| internal("entry's final execution has no source command index"))?;
    let sidecar = if let Some(request) = sidecar {
        let current_image;
        let image = match request.toolchain_image.as_deref() {
            Some(image) => image,
            None => {
                current_image =
                    read_current_toolchain_image().map_err(|error| internal(&error.to_string()))?;
                &current_image
            }
        };
        let imports = oleans::inputs(loaded.oleans()?)?;
        let sidecar = fln::build_source_program_flbc_sidecar(
            sources,
            &imports,
            macros,
            &fln::KVMap::new(),
            image,
            program,
        )
        .map_err(|error| Failure::new("sidecar", &error.to_string(), false, 1))?;
        Some(PreparedSidecar {
            path: &request.path,
            bytes: fln::encode_flbc_product_sidecar(&sidecar),
            mode: sidecar.mode(),
            closure_root: sidecar.closure_root(),
            product_root: sidecar.product_root(),
        })
    } else {
        None
    };
    Ok(Some(PreparedPublication {
        module: &entry.module,
        command,
        product_path: path,
        // These bytes were already canonically decoded and validated before
        // Golem executed them. They contain the complete reachable functions
        // and intrinsics, including compiled imported definitions.
        product: &final_execution.flbc_artifact,
        sidecar,
    }))
}

impl PreparedPublication<'_> {
    fn publish<P, E>(&self, mut publish: P) -> Result<(), Failure>
    where
        P: FnMut(&[u8], &Path) -> Result<(), E>,
        E: SourcePublicationFailure,
    {
        // As on the import-free path, each artifact is atomically created,
        // never overwritten. A failed product link may leave its complete
        // sidecar; it never exposes a partial bytecode file.
        if let Some(sidecar) = &self.sidecar {
            publish(&sidecar.bytes, sidecar.path).map_err(|error| {
                let (class, authority, exit) = publication_failure_disposition(&error);
                Failure::new(class, &format!("could not complete durable FLBC sidecar publication to {}: {error}; {}; the FLBC product was not published", sidecar.path.display(), publication_state(&error)), authority, exit)
            })?;
        }
        publish(self.product, self.product_path).map_err(|error| {
            let (class, authority, exit) = publication_failure_disposition(&error);
            let retained = self.sidecar.as_ref().map_or_else(String::new, |sidecar| format!("; the complete sidecar is retained at {}", sidecar.path.display()));
            Failure::new(class, &format!("could not complete durable FLBC artifact publication to {}: {error}; {}{retained}", self.product_path.display(), publication_state(&error)), authority, exit)
        })
    }

    fn report(&self, output: &mut String, json: bool) -> Result<(), Failure> {
        if json {
            append(
                output,
                &format!(
                    ",\"emittedFlbc\":{{\"path\":{},\"bytes\":{},\"module\":{},\"command\":{}}},\"emittedSidecar\":",
                    json_string(&self.product_path.to_string_lossy()),
                    self.product.len(),
                    json_string(&self.module.to_display_string()),
                    self.command
                ),
            )?;
            if let Some(sidecar) = &self.sidecar {
                append(
                    output,
                    &format!(
                        "{{\"path\":{},\"bytes\":{},\"mode\":{},\"profile\":\"standard\",\"closureRoot\":{},\"productRoot\":{}}}",
                        json_string(&sidecar.path.to_string_lossy()),
                        sidecar.bytes.len(),
                        json_string(mode_name(sidecar.mode)),
                        json_string(&root_hex(sidecar.closure_root)),
                        json_string(&root_hex(sidecar.product_root))
                    ),
                )?;
            } else {
                append(output, "null")?;
            }
        } else {
            append(
                output,
                &format!(
                    "Emitted FLBC: {} bytes to {} (module `{}`, command {}).\n",
                    self.product.len(),
                    self.product_path.display(),
                    self.module.to_display_string(),
                    self.command
                ),
            )?;
            if let Some(sidecar) = &self.sidecar {
                append(
                    output,
                    &format!(
                        "Emitted sidecar: {} bytes to {}.\nClosure root: {}\nProduct root: {}\n",
                        sidecar.bytes.len(),
                        sidecar.path.display(),
                        root_hex(sidecar.closure_root),
                        root_hex(sidecar.product_root)
                    ),
                )?;
            }
        }
        Ok(())
    }
}

/// Definitions that produce no output still execute. A later successful `#eval`
/// cannot hide a dependency panic or refusal; inspect the complete table first.
fn validate_exits(program: &SourceProgramExecution) -> Result<(), Failure> {
    for module in &program.modules {
        validate_module_exits(&module.module, &module.commands)?;
    }
    Ok(())
}

fn validate_module_exits(
    module: &Name,
    commands: &fln::SourceCommandBatchExecution,
) -> Result<(), Failure> {
    if commands.execution_command_indices.len() != commands.batch.executions.len()
        || commands.execution_command_indices != commands.batch.source_execution_command_indices
    {
        return Err(internal(
            "source program execution indices do not cover every execution",
        ));
    }
    let mut previous = None;
    for (&command, execution) in commands
        .execution_command_indices
        .iter()
        .zip(&commands.batch.executions)
    {
        if command >= commands.command_count || previous.is_some_and(|last| last >= command) {
            return Err(internal(
                "source program execution indices are not increasing in range",
            ));
        }
        previous = Some(command);
        let (class, detail, usage) = match &execution.exit {
            // An exception logged at its own command is an error of the source, reported with
            // the file's other messages; it does not make the run malformed.
            fln::VmExit::Returned(_)
                if source_evaluation::exception_is_logged(
                    command,
                    execution,
                    &commands.warnings,
                ) =>
            {
                continue;
            }
            fln::VmExit::Returned(_) => {
                source_evaluation::check(execution).map_err(|error| {
                    let (class, authority, exit) = error.disposition();
                    Failure::new(
                        class,
                        &format!(
                            "module `{}`, command {command}: {error}",
                            module.to_display_string()
                        ),
                        authority,
                        exit,
                    )
                })?;
                continue;
            }
            fln::VmExit::Panicked { message, usage } => {
                ("program-panic", message.to_string(), usage)
            }
            fln::VmExit::Refused { refusal, usage } => ("vm-refusal", refusal.to_string(), usage),
        };
        return Err(Failure::new(
            class,
            &format!(
                "module `{}`, command {command}: {detail}; execution used {} steps, {} system polls, peak stack {}",
                module.to_display_string(),
                usage.steps,
                usage.system_polls,
                usage.peak_stack_depth,
            ),
            true,
            1,
        ));
    }
    Ok(())
}

/// Validate retained module evidence before its declarations are exported or
/// any dependent source module starts. In particular, a failing dependency
/// guard or VM exit cannot be followed by an entry's IO effects.
/// An entry's failure keeps what its actions printed before it: the pin logs an action's output
/// ahead of its exception. A dependency's output is not the entry's, so it is not printed.
fn validate_lean_module(
    module: &Name,
    commands: &fln::SourceCommandBatchExecution,
    entry: Option<crate::WarningSink<'_>>,
) -> Result<(), MultiplexerOutput> {
    if let Err(error) = validate_module_exits(module, commands) {
        if let Some(sink) = entry {
            let presented = render_lean_source_commands(commands, sink);
            if presented.exit_code != 0 {
                return Err(presented);
            }
        }
        return Err(failure(error, Presentation::Lean));
    }
    if commands.has_command_errors() {
        let mut presented =
            render_lean_source_commands(commands, entry.unwrap_or(crate::WarningSink::Discard));
        if entry.is_none() {
            presented.stdout.clear();
        }
        return Err(presented);
    }
    if !commands.guards.is_empty() {
        let mut presented =
            render_lean_source_commands(commands, entry.unwrap_or(crate::WarningSink::Discard));
        if presented.exit_code != 0 {
            if entry.is_none() {
                presented.stdout.clear();
            }
            return Err(presented);
        }
    }
    Ok(())
}

/// What the drop-in `lean` prints for a program that ran: the output of the
/// entry file's own commands. The modules it imports ran too, and what they
/// print is not the entry's.
/// `without_init`: the entry is a `prelude` file whose imports never reach `Init`. The pin
/// prints an `#eval` through a `Repr` or `ToString` instance and refuses it without one, which
/// such a world may lack (`Init.Prelude` declares neither). Only an execution retaining
/// checked pure/IO printer intent or validated silent IO Unit intent bypasses this guard. A non-`prelude`
/// file imports `Init` implicitly at the pin, so its instances exist whatever this closure holds.
fn lean_output(
    program: &SourceProgramExecution,
    entry: &Name,
    without_init: bool,
    sink: crate::WarningSink<'_>,
) -> Result<MultiplexerOutput, Failure> {
    // `validate_lean_module` already refused each module as it finished; this keeps a failed
    // exit a typed failure for any other caller, never presented output.
    validate_exits(program)?;
    let (module, dependencies) = program
        .modules
        .split_last()
        .filter(|(module, _)| &module.module == entry)
        .ok_or_else(|| internal("source program did not retain its entry as the final module"))?;
    // Guards belong to the complete source front end, whether or not main is
    // requested. Judge each dependency's retained batch without rerunning it
    // or publishing its output; a failed closure publishes no entry output.
    for dependency in dependencies {
        if dependency.commands.guards.is_empty() {
            continue;
        }
        let mut presented =
            render_lean_source_commands(&dependency.commands, crate::WarningSink::Discard);
        if presented.exit_code != 0 {
            presented.stdout.clear();
            return Ok(presented);
        }
    }
    if without_init
        && module.commands.outputs.iter().any(|output| match output {
            fln::SourceCommandOutput::Evaluation {
                execution_index, ..
            } => module
                .commands
                .batch
                .executions
                .get(*execution_index)
                .is_none_or(|execution| !source_evaluation::has_checked_presentation(execution)),
            _ => false,
        })
    {
        return Err(Failure::new(
            "capability",
            "this prelude file's imports do not reach `Init`; the pin prints an #eval through \
             the Repr or ToString instance its world declares and refuses it without one, and \
             no checked printer or silent IO Unit presentation was selected for this evaluation",
            false,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        ));
    }
    Ok(render_lean_source_commands(&module.commands, sink))
}

/// `lake exe` builds the executable before it runs `main`, and the pin's Lake
/// logs that build on stderr: the frontend's messages, its `#eval` output and
/// a refusal of the entry module all go there, so that stdout carries only
/// main's output. Logged text keeps its order ahead of what stderr held.
fn build_log_output(mut output: MultiplexerOutput) -> MultiplexerOutput {
    if !output.stdout.is_empty() {
        let mut log = std::mem::take(&mut output.stdout);
        log.push_str(&output.stderr);
        output.stderr = log;
    }
    output
}

/// Invoke main only after the complete source front end, including dependency
/// guards, has succeeded. A main failure preserves successful frontend output.
fn main_output(
    program: &SourceProgramExecution,
    arguments: &[String],
    limits: fln::EngineExecutionLimits,
    frontend: MultiplexerOutput,
) -> MultiplexerOutput {
    if frontend.exit_code != 0 {
        return frontend;
    }
    let Some(entry) = program.modules.last() else {
        let mut failed = failure(
            internal("source program did not retain its entry before main"),
            Presentation::Lean,
        );
        failed.stdout = frontend.stdout;
        failed.stderr.insert_str(0, &frontend.stderr);
        return failed;
    };
    crate::source_main::execute(&entry.commands, arguments, limits, frontend)
}

fn render(
    program: &SourceProgramExecution,
    entry: &Name,
    source_bytes: usize,
    base: Option<&OleanBase>,
    json: bool,
    publication: Option<&PreparedPublication<'_>>,
    macro_report: Option<&macros::Report>,
) -> Result<String, Failure> {
    validate_exits(program)?;
    if program
        .modules
        .last()
        .is_none_or(|module| &module.module != entry)
    {
        return Err(internal(
            "source program did not retain its entry as the final module",
        ));
    }
    let mut output = String::new();
    if json {
        append(
            &mut output,
            &format!(
                "{{\"schema\":{},\"outcome\":\"complete\",\"authority\":true,\"entry\":{},\"files\":{},\"sourceBytes\":{}{},\"modules\":[",
                json_string(SCHEMA),
                json_string(&entry.to_display_string()),
                program.modules.len(),
                source_bytes,
                base.map_or_else(|| ",\"oleanImports\":null".to_owned(), OleanBase::json),
            ),
        )?;
    } else {
        append(
            &mut output,
            &format!(
                "Executed {} source modules ({} source bytes).\n",
                program.modules.len(),
                source_bytes
            ),
        )?;
        if let Some(base) = base {
            append(
                &mut output,
                &format!(
                    "Imports: {} .olean modules, {} declarations; {}.\n",
                    base.modules,
                    base.declarations,
                    posture_sentence(&base.report)
                ),
            )?;
        }
    }
    for (index, module) in program.modules.iter().enumerate() {
        let commands = &module.commands;
        let name = module.module.to_display_string();
        if json {
            if index != 0 {
                append(&mut output, ",")?;
            }
            append(
                &mut output,
                &format!(
                    "{{\"module\":{},\"commands\":{},\"executions\":{},\"evaluations\":{},\"checks\":{},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"outputs\":[",
                    json_string(&name),
                    commands.command_count,
                    commands.batch.executions.len(),
                    commands.batch.source_evaluation_indices.len(),
                    commands.checks.len(),
                    json_string(&commands.batch.base_logical_root.get().to_string()),
                    json_string(&commands.batch.result_logical_root.get().to_string()),
                ),
            )?;
        } else {
            append(
                &mut output,
                &format!(
                    "Module {name}: {} commands, {} executions.\n",
                    commands.command_count,
                    commands.batch.executions.len()
                ),
            )?;
        }
        render_commands(commands, &name, json, &mut output)?;
        if json {
            append(&mut output, "],\"traces\":[")?;
        }
        for (index, trace) in commands.traces.iter().enumerate() {
            if json {
                if index != 0 {
                    append(&mut output, ",")?;
                }
                append(
                    &mut output,
                    &format!(
                        "{{\"command\":{},\"byteOffset\":{},\"message\":{}}}",
                        trace.command_index,
                        trace.at.0,
                        json_string(&trace.message),
                    ),
                )?;
            } else {
                append(
                    &mut output,
                    &format!(
                        "Trace {name}, command {}, byte {}:\n{}\n",
                        trace.command_index, trace.at.0, trace.message
                    ),
                )?;
            }
        }
        if json {
            append(&mut output, "]}")?;
        }
    }
    if json {
        append(&mut output, "]")?;
    }
    if let Some(report) = macro_report {
        if json {
            append(&mut output, &report.json())?;
        } else {
            append(&mut output, &format!("{}\n", report.sentence()))?;
        }
    }
    if let Some(publication) = publication {
        publication.report(&mut output, json)?;
    }
    if json {
        append(&mut output, "}\n")?;
    }
    Ok(output)
}

fn render_commands(
    commands: &fln::SourceCommandBatchExecution,
    module: &str,
    json: bool,
    output: &mut String,
) -> Result<(), Failure> {
    let mut previous = None;
    let mut evaluations = 0;
    let mut checks = 0;
    for (position, event) in commands.outputs.iter().enumerate() {
        let command = match event {
            fln::SourceCommandOutput::Evaluation { command_index, .. }
            | fln::SourceCommandOutput::Check { command_index, .. }
            | fln::SourceCommandOutput::Example { command_index, .. } => *command_index,
        };
        if command >= commands.command_count || previous.is_some_and(|last| last >= command) {
            return Err(internal(
                "source program output indices are not increasing in range",
            ));
        }
        previous = Some(command);
        if json && position != 0 {
            append(output, ",")?;
        }
        match event {
            fln::SourceCommandOutput::Evaluation {
                execution_index, ..
            } => {
                if commands.execution_command_indices.get(*execution_index) != Some(&command)
                    || commands.batch.source_evaluation_indices.get(evaluations)
                        != Some(execution_index)
                {
                    return Err(internal(
                        "source program evaluation disagrees with its execution index",
                    ));
                }
                let execution =
                    commands
                        .batch
                        .executions
                        .get(*execution_index)
                        .ok_or_else(|| {
                            internal("source program evaluation escaped the execution table")
                        })?;
                if json {
                    crate::stdout_capture::evaluation(execution).map_err(|error| {
                        let (class, exit) = crate::stdout_capture::error_disposition(error);
                        Failure::new(
                            class,
                            &format!("evaluation stream transfer: {error:?}"),
                            false,
                            exit,
                        )
                    })?;
                } else if let Some(text) = execution
                    .evaluation_output()
                    .filter(|text| !text.is_empty())
                {
                    append(output, text)?;
                    if !text.ends_with('\n') {
                        append(output, "\n")?;
                    }
                }
                // The printer was checked and executed with the source term.
                // Reading its Format never re-executes a value or IO action.
                let (kind, value, human) = match source_evaluation::formatted(execution)
                    .map_err(evaluation_error)?
                {
                    Some(source_evaluation::PresentedEvaluation::Text(text)) => {
                        ("format", json_string(&text), text)
                    }
                    Some(source_evaluation::PresentedEvaluation::IoUnit) => {
                        ("unit", "null".to_owned(), "()".to_owned())
                    }
                    None => {
                        let value = source_evaluation::value(execution)
                            .map_err(evaluation_error)?
                            .ok_or_else(|| Failure::new("capability", &format!(
                                "module `{module}`, command {command}: result has neither a supported raw projection nor a checked printer",
                            ), false, CAPABILITY_NOT_IMPLEMENTED_EXIT))?;
                        (value.kind(), value.json(), value.to_string())
                    }
                };
                let fln::VmExit::Returned(returned) = &execution.exit else {
                    return Err(internal(
                        "non-returning source execution escaped terminal validation",
                    ));
                };
                if json {
                    append(
                        output,
                        &format!(
                            "{{\"command\":{command},\"event\":\"evaluation\",\"kind\":{},\"value\":{},\"steps\":{},\"systemPolls\":{},\"peakStackDepth\":{}}}",
                            json_string(kind),
                            value,
                            returned.usage.steps,
                            returned.usage.system_polls,
                            returned.usage.peak_stack_depth,
                        ),
                    )?;
                } else {
                    append(output, &format!("  command {command}, #eval: {human}\n"))?;
                }
                evaluations += 1;
            }
            fln::SourceCommandOutput::Check { check_index, .. }
            | fln::SourceCommandOutput::Example { check_index, .. } => {
                if *check_index != checks {
                    return Err(internal(
                        "source program check outputs do not cover their table in order",
                    ));
                }
                let check = commands
                    .checks
                    .get(*check_index)
                    .ok_or_else(|| internal("source program check escaped its table"))?;
                let example = matches!(event, fln::SourceCommandOutput::Example { .. });
                if example != (check.parsed.kind() == fln::SourceCommandKind::Example) {
                    return Err(internal(
                        "source program check event disagrees with its command kind",
                    ));
                }
                checks += 1;
                let fields = if example {
                    String::new()
                } else {
                    // The type is printed with the section variables the candidate is closed
                    // over free, as the pin prints it.
                    let mut printer = fln::pretty::Printer::in_scope(
                        commands.batch.engine.environment(),
                        &check.scope,
                    )
                    .with_notations(&check.notations);
                    let unsupported = |fln::pretty::Unsupported(what)| {
                        Failure::new(
                            "capability",
                            &format!(
                                "module `{module}`, command {command}: cannot print checked query {what}"
                            ),
                            false,
                            CAPABILITY_NOT_IMPLEMENTED_EXIT,
                        )
                    };
                    let opened = match &check.declaration {
                        fln::Declaration::Defn(definition) => Some(
                            printer
                                .open_query_variables(
                                    check.scope.variables.declared(),
                                    &check.section_variables,
                                    check.query_metavariables,
                                    &definition.value,
                                    &check.checked_type,
                                )
                                .map_err(unsupported)?,
                        ),
                        _ => None,
                    };
                    // Keep the user's spelling for ordinary queries. Generated
                    // terms have no source slice, so print the checked value in
                    // the same section context as its type.
                    let generated;
                    let term = if let Some(term) = check.parsed.query_term_normalized() {
                        term.trim_ascii()
                    } else if let Some((value, _)) = &opened {
                        generated = printer.expr(value, 0).map_err(unsupported)?;
                        &generated
                    } else {
                        return Err(internal("source program check has no value or query term"));
                    };
                    let type_ = opened.as_ref().map_or(&check.checked_type, |(_, ty)| ty);
                    let type_ = printer.expr(type_, 0).map_err(unsupported)?;
                    if json {
                        format!(
                            ",\"term\":{},\"type\":{}",
                            json_string(term),
                            json_string(&type_)
                        )
                    } else {
                        append(
                            output,
                            &format!("  command {command}, #check: {term} : {type_}\n"),
                        )?;
                        String::new()
                    }
                };
                if json {
                    append(
                        output,
                        &format!(
                            "{{\"command\":{command},\"event\":{},\"environmentLogicalRoot\":{},\"checker\":{{\"schema\":{},\"ground\":{}}}{fields}}}",
                            json_string(if example { "example" } else { "check" }),
                            json_string(&check.environment_root.get().to_string()),
                            json_string(check.checker.schema),
                            json_string(checker_ground_name(check.checker.ground)),
                        ),
                    )?;
                }
            }
        }
    }
    if evaluations != commands.batch.source_evaluation_indices.len()
        || checks != commands.checks.len()
    {
        return Err(internal(
            "source program output omitted an evaluation or check",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln::source_check::modules::execution::SourceModuleExecution;

    #[test]
    fn imported_publication_reports_resource_failure_and_retained_sidecar_truthfully() {
        let module = Name::from_components(["Main"]);
        let prepared = PreparedPublication {
            module: &module,
            command: 0,
            product_path: Path::new("program.flbc"),
            product: b"complete product",
            sidecar: Some(PreparedSidecar {
                path: Path::new("program.sidecar"),
                bytes: b"complete sidecar".to_vec(),
                mode: fln::Mode::Sound,
                closure_root: fln::ContentRoot::new([0; 32]),
                product_root: fln::ContentRoot::new([0; 32]),
            }),
        };
        for failed_call in 0..2 {
            for target_created in [false, true] {
                let mut calls = Vec::new();
                let failed = prepared
                    .publish(|bytes, path| {
                        let call = calls.len();
                        calls.push((path.to_path_buf(), bytes.to_vec()));
                        if call != failed_call {
                            return Ok(());
                        }
                        Err(fln::AtomicCreateError::<std::convert::Infallible>::Io {
                            step: if target_created {
                                fln::AtomicCreateStep::SyncDirectoryAfterLink
                            } else {
                                fln::AtomicCreateStep::WriteChunk {
                                    offset: 0,
                                    chunk_len: 1,
                                    total_len: bytes.len() as u64,
                                }
                            },
                            target_created,
                            source: std::io::Error::from(std::io::ErrorKind::StorageFull),
                        })
                    })
                    .unwrap_err();
                assert_eq!(
                    (failed.class, failed.authority, failed.exit),
                    ("resource", false, 3)
                );
                assert_eq!(calls.len(), failed_call + 1);
                assert_eq!(
                    calls[0],
                    (
                        PathBuf::from("program.sidecar"),
                        b"complete sidecar".to_vec()
                    )
                );
                if failed_call == 0 {
                    assert!(failed.detail.contains("the FLBC product was not published"));
                } else {
                    assert_eq!(
                        calls[1],
                        (PathBuf::from("program.flbc"), b"complete product".to_vec())
                    );
                    assert!(
                        failed
                            .detail
                            .contains("the complete sidecar is retained at program.sidecar")
                    );
                }
                assert!(failed.detail.contains(if target_created {
                    "the complete target already exists"
                } else {
                    "the target was not created"
                }));
                let report = failure(failed, Presentation::Fln { json: true });
                assert!(report.stdout.is_empty());
                assert!(report.stderr.contains("\"authority\":false"));
            }
        }
    }

    #[test]
    fn lean_presentation_always_requires_its_checked_printer() {
        use fln::EvaluationPresentation::{Lean, PreferRaw};
        assert_eq!(evaluation_presentation(Presentation::Lean), Lean);
        for json in [false, true] {
            assert_eq!(
                evaluation_presentation(Presentation::Fln { json }),
                PreferRaw
            );
        }
    }

    #[test]
    fn a_result_projection_limit_is_not_a_program_rejection_or_internal_fault() {
        let error = evaluation_error(source_evaluation::Error::Value(
            SourceValueProjectionError::Shaped(fln::ClosedShapedValueError::TooLarge { limit: 17 }),
        ));
        assert_eq!(
            (error.class, error.authority, error.exit),
            ("resource", false, 3)
        );
        let mismatch = evaluation_error(source_evaluation::Error::Value(
            SourceValueProjectionError::Shaped(fln::ClosedShapedValueError::Representation {
                expected: "List",
            }),
        ));
        assert_eq!(
            (mismatch.class, mismatch.authority, mismatch.exit),
            ("internal-fault", false, 4)
        );
        for (error, expected) in [
            (
                fln::source_format::Error::Limit {
                    resource: "text bytes",
                    limit: 8,
                    observed: 9,
                },
                ("resource", false, 3),
            ),
            (
                fln::source_format::Error::UnsupportedContract {
                    family: "Std.Format",
                },
                ("capability", false, 5),
            ),
            (
                fln::source_format::Error::Representation {
                    expected: "Std.Format",
                },
                ("internal-fault", false, 4),
            ),
        ] {
            let failed = evaluation_error(source_evaluation::Error::Format(error));
            assert_eq!((failed.class, failed.authority, failed.exit), expected);
            let output = failure(failed, Presentation::Lean);
            assert!(output.stdout.is_empty());
            assert_eq!(output.exit_code, expected.2);
            assert!(
                output
                    .stderr
                    .starts_with(&format!("lean: {}: ", expected.0))
            );
        }
    }

    #[test]
    fn dependency_guards_are_judged_before_entry_output_or_main() {
        std::thread::Builder::new()
            .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
            .spawn(|| {
                let limits = fln::EngineExecutionLimits::new(fln::Budget::for_stack_bytes(
                    SOURCE_RUN_KERNEL_STACK_BYTES,
                ));
                let engine = fln::Engine::with_source_seed(limits.admission())
                    .unwrap()
                    .into_complete()
                    .unwrap();
                for expected in [2, 999] {
                    let dependency = engine
                        .execute_source_commands_with_checks(
                            format!("#eval 11\n/-- info: {expected} -/\n#guard_msgs in\n#eval 2\n")
                                .as_bytes(),
                            &fln::KVMap::new(),
                            limits,
                        )
                        .unwrap()
                        .into_complete()
                        .unwrap();
                    assert_eq!(dependency.guards.len(), 1);
                    let judged =
                        render_lean_source_commands(&dependency, crate::WarningSink::Discard);
                    if expected == 2 {
                        assert_eq!(judged.exit_code, 0, "{}", judged.stderr);
                        assert_eq!(judged.stdout, "11\n");
                    } else {
                        assert_eq!(judged.exit_code, 1);
                        assert!(judged.stderr.starts_with("lean: guard-msgs:"));
                    }
                    // This genuinely checked declaration deliberately has an
                    // invalid executable signature. Its distinct selection
                    // error proves whether the saved dependency guard allowed
                    // the main path to proceed; no synthetic VM result is used.
                    // It is `noncomputable`: compiled, a root `main` of this type
                    // is already the pin's compile error at the declaration.
                    let commands = engine
                        .execute_source_commands_with_checks(
                            b"noncomputable def main : Nat := 7\n#eval 42\n",
                            &fln::KVMap::new(),
                            limits,
                        )
                        .unwrap()
                        .into_complete()
                        .unwrap();
                    let program = SourceProgramExecution {
                        modules: vec![
                            SourceModuleExecution {
                                module: Name::from_components(["Dependency"]),
                                commands: dependency,
                            },
                            SourceModuleExecution {
                                module: Name::from_components(["Main"]),
                                commands,
                            },
                        ],
                    };
                    let frontend = match lean_output(
                        &program,
                        &Name::from_components(["Main"]),
                        false,
                        crate::WarningSink::Unreachable,
                    ) {
                        Ok(frontend) => frontend,
                        Err(error) => {
                            panic!("retained source commands must finish: {}", error.detail)
                        }
                    };
                    assert_eq!(frontend.exit_code, if expected == 2 { 0 } else { 1 });
                    assert_eq!(frontend.stdout, if expected == 2 { "42\n" } else { "" });
                    let result = main_output(&program, &[], limits, frontend);
                    assert_eq!(result.exit_code, 1);
                    assert_eq!(result.stdout, if expected == 2 { "42\n" } else { "" });
                    if expected == 2 {
                        assert!(result.stderr.contains("`main` function must have type"));
                        assert!(!result.stderr.contains("guard-msgs"));
                    } else {
                        assert!(result.stderr.starts_with("lean: guard-msgs:"));
                        assert!(!result.stderr.contains("`main` function must have type"));
                    }
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn a_non_output_dependency_panic_cannot_be_hidden_by_a_successful_entry() {
        std::thread::Builder::new()
            .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
            .spawn(|| {
                let limits = fln::EngineExecutionLimits::new(fln::Budget::for_stack_bytes(
                    SOURCE_RUN_KERNEL_STACK_BYTES,
                ));
                let engine = fln::Engine::with_source_seed(limits.admission())
                    .unwrap()
                    .into_complete()
                    .unwrap();
                let mut modules = Vec::new();
                for name in ["Dependency", "Main"] {
                    let commands = engine
                        .execute_source_commands_with_checks(
                            b"def answer : Nat := 42\n#eval answer\n",
                            &fln::KVMap::new(),
                            limits,
                        )
                        .unwrap()
                        .into_complete()
                        .unwrap();
                    modules.push(SourceModuleExecution {
                        module: Name::from_components([name]),
                        commands,
                    });
                }
                let mut program = SourceProgramExecution { modules };
                let entry = Name::from_components(["Main"]);
                assert!(render(&program, &entry, 0, None, true, None, None).is_ok());
                // The `lean` presentation prints the entry's own output only: one
                // `42`, though the dependency evaluated the same term.
                match lean_output(&program, &entry, false, crate::WarningSink::Unreachable) {
                    Ok(presented) => assert_eq!(
                        (presented.exit_code, presented.stdout.as_str()),
                        (0, "42\n")
                    ),
                    Err(error) => panic!("a complete program must present: {}", error.detail),
                }
                // A `prelude` entry whose world lacks `Init` never prints an `#eval`.
                match lean_output(&program, &entry, true, crate::WarningSink::Unreachable) {
                    Err(error) => assert_eq!((error.class, error.exit), ("capability", 5)),
                    Ok(_) => panic!("an #eval without Init's instances must not print"),
                }
                // The VM terminal seam is public typed data. Plant a completed
                // panic in a dependency definition that has no output event,
                // keeping every later evaluation successful and unchanged.
                let execution = &mut program.modules[0].commands.batch.executions[0];
                let fln::VmExit::Returned(returned) = &execution.exit else {
                    panic!("the native definition must return");
                };
                execution.exit = fln::VmExit::Panicked {
                    message: "dependency initialization failed".to_owned(),
                    usage: returned.usage,
                };
                match lean_output(&program, &entry, false, crate::WarningSink::Unreachable) {
                    Err(error) => assert_eq!((error.class, error.exit), ("program-panic", 1)),
                    Ok(_) => panic!("the lean presentation must not hide a dependency panic"),
                }
                for json in [false, true] {
                    let error = match render(&program, &entry, 0, None, json, None, None) {
                        Err(error) => error,
                        Ok(_) => panic!("a successful entry must not hide a dependency panic"),
                    };
                    assert_eq!(
                        (error.class, error.authority, error.exit),
                        ("program-panic", true, 1)
                    );
                    assert!(
                        error.detail.contains("Dependency") && error.detail.contains("command 0")
                    );
                    let failed = failure(error, Presentation::Fln { json });
                    assert!(failed.stdout.is_empty());
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
