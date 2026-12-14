//! Source proof checking and explicit import resolution for source front doors.
use super::*;
use fln::source_check::modules::imported::SourceOleanImport;
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
pub(crate) mod checked_module;
mod imports;
pub(super) mod lsp;
pub use imports::execution::LeanImportBaseCache;
pub(super) use imports::macros::Config as ImportedMacroConfig;

/// An admitted or reused external import closure, with the posture report that says which.
pub(super) type BuildBase = Option<(SourceOleanImport, ImportPostureReport)>;
/// A refused build base: failure class, detail, and whether the refusal is authoritative.
pub(super) type BuildBaseFailure = (&'static str, String, bool);

pub(super) fn load_build_base(
    roots: &[fln::Name],
    source_root: &Path,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<BuildBase, BuildBaseFailure> {
    imports::load_build_base(roots, source_root, jobs, posture)
        .map_err(|error| (error.class, error.detail, error.authority))
}

pub(crate) use imports::{external_inputs, module_records, posture_json, posture_sentence};

pub(super) fn build_macro_config() -> Result<Option<ImportedMacroConfig>, BuildBaseFailure> {
    ImportedMacroConfig::from_environment()
        .map_err(|error| (error.class, error.detail, error.authority))
}

/// A single external world retained across requested Lake targets. Ordinary
/// builds keep their checked source cache; macro builds retain only the admitted
/// import receipt and captured executable inputs, never source cache authority.
pub(super) struct ModuleBuildContext {
    kind: ModuleBuildKind,
}

enum ModuleBuildKind {
    Ordinary(Box<fln::source_check::modules::SourceModuleSession>),
    ImportedMacros(Box<ImportedMacroBuildContext>),
}

// Keep the captured inputs and large admission limits in one allocation. The
// ordinary build variant must not carry the macro-only payload inline.
struct ImportedMacroBuildContext {
    base: imports::MacroBuildBase,
    limits: fln::source_check::modules::SourceModuleCheckLimits,
}

pub(super) struct ModuleMacroReport {
    pub(super) json: String,
    pub(super) sentence: String,
}

impl ModuleBuildContext {
    pub(super) fn load(
        roots: &[fln::Name],
        source_root: &Path,
        jobs: std::num::NonZeroUsize,
        posture: ImportPosture,
        limits: fln::source_check::modules::SourceModuleCheckLimits,
        macros: Option<&ImportedMacroConfig>,
        modules: &[fln::SourceModuleInput<'_>],
    ) -> Result<(Self, Option<ImportPostureReport>), BuildBaseFailure> {
        let base =
            imports::load_module_build_base(roots, source_root, jobs, posture, macros, || {
                // Parse in dependency order. A prelude module can declare
                // syntax that the implicit Init grammar already contains,
                // and later modules can use their predecessors' notation.
                fln::source_check::modules::execution::preflight_source_library(modules, limits)
                    .map_err(|error| {
                        let (class, authority, exit) = error.disposition();
                        imports::Failure::new(class, &error.to_string(), authority, exit)
                    })
            })
            .map_err(|error| (error.class, error.detail, error.authority))?;
        let base = match base {
            imports::ModuleBuildBase::Ordinary(base) => base.map(|base| *base),
            imports::ModuleBuildBase::ImportedMacros(base) => {
                let (base, report) = *base;
                return Ok((
                    Self {
                        kind: ModuleBuildKind::ImportedMacros(Box::new(
                            ImportedMacroBuildContext { base, limits },
                        )),
                    },
                    Some(report),
                ));
            }
        };
        use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};
        let (session, report) = match base {
            Some((receipt, report)) => (
                SourceModuleSession::from_lean_imports(
                    receipt,
                    fln::KVMap::new(),
                    limits,
                    SourceModuleCacheLimits::default(),
                ),
                Some(report),
            ),
            None => (
                SourceModuleSession::from_lean_imports(
                    SourceOleanImport::empty(&fln::KVMap::new()),
                    fln::KVMap::new(),
                    limits,
                    SourceModuleCacheLimits::default(),
                ),
                None,
            ),
        };
        Ok((
            Self {
                kind: ModuleBuildKind::Ordinary(Box::new(session)),
            },
            report,
        ))
    }

    /// Derive editor metadata from the same admitted imports and captured source
    /// bytes as the artifact build. Unsupported syntax must not become an empty
    /// successful reference index.
    pub(super) fn ilean(
        &mut self,
        modules: &[fln::SourceModuleInput<'_>],
        entry: &fln::Name,
        max_bytes: usize,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<fln::Outcome<Vec<u8>>, BuildBaseFailure> {
        let cancelled =
            || fln::Outcome::Inconclusive(fln::Inconclusive::cancelled("lake-build/ilean"));
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Ok(cancelled());
        }
        let ModuleBuildKind::Ordinary(session) = &mut self.kind else {
            return Err((
                "unsupported",
                ".ilean references for imported macro execution are unavailable".to_owned(),
                false,
            ));
        };
        let metadata = session
            .ilean(
                modules,
                entry,
                fln::source_check::inspect::SourceIleanLimits::default(),
            )
            .map_err(|error| {
                let (class, authority, _) = error.disposition();
                (class, error.to_string(), authority)
            })?;
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Ok(cancelled());
        }
        match metadata {
            fln::Outcome::Complete(metadata) => {
                let bytes = fln::encode_ilean(
                    &metadata,
                    fln::IleanBudget {
                        max_bytes,
                        ..Default::default()
                    },
                )
                .map_err(|error| {
                    let class = if matches!(error, fln::IleanError::Budget { .. }) {
                        "resource"
                    } else {
                        "internal-fault"
                    };
                    (class, error.to_string(), false)
                })?;
                Ok(fln::Outcome::Complete(bytes))
            }
            fln::Outcome::Inconclusive(reason) => Ok(fln::Outcome::Inconclusive(reason)),
            fln::Outcome::InternalFault(fault) => Ok(fln::Outcome::InternalFault(fault)),
        }
    }

    pub(super) fn compile_with_cancel(
        &mut self,
        modules: &[fln::SourceModuleInput<'_>],
        entry: &fln::Name,
        write_budget: fln::OleanWriteBudget,
        records: Option<fln::source_check::modules::persisted::PersistedModules<'_>>,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<
        fln::Outcome<(
            fln::source_check::modules::SourceModuleBuild,
            Option<ModuleMacroReport>,
        )>,
        BuildBaseFailure,
    > {
        let failure = |error: fln::source_check::modules::SourceModuleBuildError| {
            let (class, authority, _) = error.disposition();
            (class, error.to_string(), authority)
        };
        match &mut self.kind {
            ModuleBuildKind::Ordinary(session) => session
                .compile_with_records(modules, entry, write_budget, records, cancellation)
                .map(|outcome| outcome.map_complete(|built| (built, None)))
                .map_err(failure),
            ModuleBuildKind::ImportedMacros(context) => {
                if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                    return Ok(fln::Outcome::Inconclusive(fln::Inconclusive::cancelled(
                        "lake-build/imported-macros",
                    )));
                }
                let ImportedMacroBuildContext { base, limits } = context.as_mut();
                let result = base
                    .receipt
                    .compile_source_modules_with_deferred_imported_macros(
                        modules,
                        entry,
                        &fln::KVMap::new(),
                        *limits,
                        base.input.clone(),
                        write_budget,
                        None,
                    );
                let report = imports::macros::Report::from_attempts(
                    base.ir_bytes,
                    &result.attempts,
                    result.completed_vm_usage.steps,
                    result.tree_usage.visits,
                )
                .map_err(|error| (error.class, error.detail, error.authority))?;
                imports::macros::result(result.outcome)
                    .map(|outcome| {
                        outcome.map_complete(|built| {
                            (
                                built,
                                Some(ModuleMacroReport {
                                    json: report.json(),
                                    sentence: report.sentence(),
                                }),
                            )
                        })
                    })
                    .map_err(failure)
            }
        }
    }
}

/// Explicit import programs use their admitted module worlds. `None` keeps the
/// existing headerless and ordinary local-source `fln run` contract.
pub(super) fn run_imported(
    paths: &[PathBuf],
    max_bytes: usize,
    json: bool,
    publication: SourcePublication,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> Option<MultiplexerOutput> {
    imports::execution::run(
        paths,
        max_bytes,
        imports::execution::Presentation::Fln { json },
        publication,
        jobs,
        posture,
        vm_limits,
        None,
    )
}

/// The drop-in `lean` gives every source module its ordinary implicit Init
/// import unless that module declares `prelude`. Imports resolve from
/// `LEAN_PATH`, else the pinned library, under the interactive reuse posture.
/// A missing import never falls back to a synthetic source environment.
pub(super) fn run_imported_lean(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::None,
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the Lean source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Capture the exact `lean` front-door output and newly-admitted checked module
/// declarations/attributes without bypassing or duplicating the production
/// pipeline (bead `fln-file-scale-t2-differential-5f1b`).
pub(super) fn capture_imported_lean(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
) -> (MultiplexerOutput, Vec<crate::CapturedLeanModule>) {
    imports::execution::capture_lean(path, max_bytes, import_jobs, vm_limits, base_cache)
}

/// Emit the checked module family from the same execution as ordinary `lean`.
pub(super) fn compile_imported_lean(
    path: &Path,
    olean: Option<PathBuf>,
    ilean: Option<PathBuf>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::LeanArtifacts { olean, ilean },
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the Lean compiler did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Execute a script in its ordinary Lean import world, then invoke its main.
/// This route never falls back to the import-free synthetic source seed.
pub(super) fn run_imported_lean_main(
    path: &Path,
    arguments: Vec<String>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::None,
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        Some(arguments),
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the executable source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// A package's captured source closure, with its configured module identities.
/// The entry module is first. Paths are used for diagnostics and external-import
/// lookup only; execution never changes the process directory or rereads sources.
pub(super) struct PackageProgram {
    pub(super) entry_path: PathBuf,
    pub(super) root: PathBuf,
    pub(super) modules: Vec<(fln::Name, Vec<u8>)>,
}

/// Check a captured Lake source closure through the ordinary Lean pipeline.
/// Supplying arguments also runs `main`, as for `lean --run`; ordinary
/// `lake lean` checks and evaluates source commands without invoking `main`.
pub(super) fn run_package(
    program: PackageProgram,
    arguments: Option<Vec<String>>,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run_package(program, arguments, max_bytes, jobs, posture, vm_limits)
}

/// Standard input has the same import and admission semantics as a Lean file.
pub(super) fn run_imported_lean_stdin(
    source: Vec<u8>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run_stdin(source, max_bytes, import_jobs, vm_limits).unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the standard input source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Remove `--import-posture P` / `--import-posture=P` from an interactive front
/// door's arguments, which otherwise keep their order. Options end at `--`. The
/// interactive doors default to `reuse-verified` (bead `fln-uyuz`); `check-olean`
/// accepts no posture at all, so G1 evidence is always `recheck`.
pub(super) fn take_import_posture_option(
    arguments: Vec<OsString>,
) -> Result<(Vec<OsString>, ImportPosture), UsageError> {
    let mut posture = None;
    let mut kept = Vec::with_capacity(arguments.len());
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            kept.push(argument);
            continue;
        }
        let value = if options && argument == "--import-posture" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--import-posture requires `recheck` or `reuse-verified`".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--import-posture="))
                .map(OsString::from)
        } else {
            None
        };
        let Some(value) = value else {
            kept.push(argument);
            continue;
        };
        if posture.is_some() {
            return Err(UsageError(
                "--import-posture may be supplied at most once".to_owned(),
            ));
        }
        let text = value
            .to_str()
            .ok_or_else(|| UsageError("--import-posture is not UTF-8".to_owned()))?;
        posture = Some(ImportPosture::parse(text).map_err(UsageError)?);
    }
    Ok((kept, posture.unwrap_or(ImportPosture::ReuseVerified)))
}

pub(super) fn parse(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let (arguments, jobs) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let (arguments, imported_macros) = ImportedMacroConfig::take(arguments)?;
    // Unlike the legacy path parser, this new surface refuses conflicting repeats.
    let mut json = false;
    let mut bytes = false;
    let mut options = true;
    let mut skip_value = false;
    for arg in &arguments {
        if skip_value {
            skip_value = false;
            continue;
        }
        if arg == "--" {
            options = false;
            continue;
        }
        if !options {
            continue;
        }
        if arg == "--json" {
            if json {
                return Err(UsageError("duplicate --json".to_owned()));
            }
            json = true;
        }
        if arg == "--max-bytes" || arg.to_str().is_some_and(|s| s.starts_with("--max-bytes=")) {
            if bytes {
                return Err(UsageError("duplicate --max-bytes".to_owned()));
            }
            bytes = true;
            skip_value = arg == "--max-bytes";
        }
    }
    let Some((paths, max_bytes, json)) =
        parse_path_options(arguments, "check-source", SOURCE_RUN_DEFAULT_MAX_BYTES)?
    else {
        return Ok(MultiplexerCommand::Help);
    };
    if imported_macros.is_some() && paths.len() != 1 {
        return Err(UsageError(
            "--imported-macros requires exactly one source entry".to_owned(),
        ));
    }
    Ok(MultiplexerCommand::SourceCheck {
        paths,
        max_bytes,
        json,
        jobs,
        import_posture,
        imported_macros,
    })
}

/// A nonanswer's cause in the words of the structured projection the editor door
/// shows (`ProjectionSnapshot`, rendered there as `inconclusive (<class>): <detail>`):
/// the cause class, its detail (the stopped resource with its allowance and
/// observation, a cancellation point, a missing dependency), any typed cause, then
/// where the work had got to.
fn inconclusive_detail(reason: fln::Inconclusive) -> String {
    use fln_core::diag::{DiagnosticOrderPolicy, DiagnosticReport, ProjectionSnapshot};
    let stopped: fln::Outcome<Vec<DiagnosticReport>> = fln::Outcome::Inconclusive(reason);
    let cause =
        match ProjectionSnapshot::from_outcome(&stopped, DiagnosticOrderPolicy::SourcePositionV1) {
            ProjectionSnapshot::Inconclusive(cause) => cause,
            // `from_outcome` maps an inconclusive outcome to an inconclusive snapshot.
            other => return format!("{other:?}"),
        };
    let mut detail = format!("({}) {}", cause.cause_class, cause.detail.text());
    if let Some(typed) = &cause.diagnostic {
        detail.push_str(&format!(
            "; typed cause {}: {}",
            typed.class_name,
            typed.body.text()
        ));
    }
    if let Some(at) = &cause.progress {
        detail.push_str(&format!(" (at {})", at.text()));
    }
    detail
}

/// An internal fault's broken invariant, detail and evidence, as the structured
/// projection carries them.
fn fault_detail(fault: fln::InternalFault) -> String {
    match &fault.evidence {
        Some(evidence) => format!(
            "{}: {} (evidence: {})",
            fault.invariant,
            fault.detail.text(),
            evidence.text()
        ),
        None => format!("{}: {}", fault.invariant, fault.detail.text()),
    }
}

fn failed(class: &str, detail: &str, authority: bool, json: bool, exit: u8) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        format!(
            "{{\"schema\":\"fln.source-check/1\",\"outcome\":{},\"authority\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
            json_string(class),
            authority,
            json_string(detail.text()),
            detail.truncated()
        )
    } else {
        format!(
            "fln check-source: {class}: {}{}\n",
            detail.text(),
            if detail.truncated() {
                " [detail truncated]"
            } else {
                ""
            }
        )
    };
    MultiplexerOutput::failure(stderr, exit)
}

pub(super) fn run(
    paths: Vec<PathBuf>,
    max_bytes: usize,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    imported_macros: Option<ImportedMacroConfig>,
) -> MultiplexerOutput {
    if paths.len() > 4096 {
        return failed("resource", "source file count exceeds 4096", false, json, 3);
    }
    let mut sources = Vec::new();
    let mut total = 0;
    for path in &paths {
        let bytes = match read_bounded(path, max_bytes - total, "Lean source") {
            Ok(bytes) => bytes,
            Err(error) => {
                return failed(
                    error.class(),
                    &error.to_string(),
                    false,
                    json,
                    error.exit_code(),
                );
            }
        };
        total += bytes.len();
        sources.push(bytes);
    }
    // Header parsing, elaboration and both checkers use the calibrated worker.
    // Imports read bounded local snapshots; no global streams or cwd are changed.
    let worker = std::thread::Builder::new()
        .name("fln-source-check".to_owned())
        // Imports are admitted on this thread under the `.olean` depth budget.
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || {
            let loaded = crate::output::CliFastExit::new(match imports::load(&paths, sources, total, max_bytes) {
                Ok(loaded) => loaded,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            });
            let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES));
            let seed = || match fln::Engine::with_coercion_seed(admission) {
                Ok(fln::Outcome::Complete(engine)) => Ok(engine),
                Ok(fln::Outcome::Inconclusive(reason)) => Err(imports::Failure::new("inconclusive", &format!("source prelude could not complete: {}", inconclusive_detail(reason)), false, 3)),
                Ok(fln::Outcome::InternalFault(fault)) => Err(imports::Failure::new("internal-fault", &format!("source prelude faulted: {}", fault_detail(fault)), false, 4)),
                Err(error) => {
                    let (class, authority, exit) = admission_error_disposition(&error);
                    Err(imports::Failure::new(class, &error.to_string(), authority, exit))
                }
            };
            let mut limits = fln::SourceCheckLimits::new(admission);
            limits.max_bytes = max_bytes;
            limits.worker_threads = jobs.get();
            // Headers and bytes were checked by the loader. User syntax needs
            // its receipt-bound grammar before parsing bodies. Ordinary imports
            // retain their native preflight and do not open executable inputs.
            let macro_inputs = match loaded.resolve_macros(imported_macros.as_ref()) {
                Ok(inputs) => inputs,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            if macro_inputs.is_none()
                && let Err(error) = loaded.preflight(limits)
            {
                return failed(error.class, &error.detail, error.authority, json, error.exit);
            }
            let (engine, olean_base) = match loaded.base_engine(seed, jobs, posture) {
                Ok(base) => base,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            let engine = crate::output::CliFastExit::new(engine);
            let mut olean_base = crate::output::CliFastExit::new(olean_base);
            let checked = if let Some(inputs) = macro_inputs {
                inputs.check(&loaded, olean_base.as_mut(), limits)
                    .map(|outcome| outcome.map_complete(|(checked, report)| (checked, Some(report))))
            } else {
                loaded.check(&engine, olean_base.as_ref(), limits)
                    .map(|outcome| outcome.map_complete(|checked| (checked, None)))
            };
            let (result, macro_report) = match checked {
                Ok(fln::Outcome::Complete(result)) => result,
                Ok(fln::Outcome::Inconclusive(reason)) => return failed("inconclusive", &format!("source check did not finish: {}", inconclusive_detail(reason)), false, json, 3),
                Ok(fln::Outcome::InternalFault(fault)) => return failed("internal-fault", &format!("source check encountered an internal fault: {}", fault_detail(fault)), false, json, 4),
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            let result = crate::output::CliFastExit::new(result);
            let olean_json = olean_base.as_ref().map_or_else(String::new, |base| base.json());
            let executed = macro_report.as_ref().is_some_and(|report| report.vm_steps != 0);
            let macro_json = macro_report.as_ref().map_or_else(String::new, |report| report.json());
            // The sources' own `axiom`s: admitted without proof, so every theorem that uses
            // one trusts it. The pin admits them silently; the report names how many.
            let axioms = result
                .engine
                .environment()
                .constants()
                .filter(|(name, info)| {
                    matches!(info, fln::ConstantInfo::Axiom(_)) && !engine.environment().contains(name)
                })
                .count();
            // The sources' declarations that use `sorry` (`sorryAx`): the pin admits each with
            // the warning "declaration uses `sorry`"; this report, which prints no warnings,
            // counts them.
            let sorries = result
                .engine
                .environment()
                .constants()
                .filter(|(name, info)| {
                    !engine.environment().contains(name) && fln::constant_uses_sorry(info)
                })
                .count();
            let stdout = if json {
                format!("{{\"schema\":\"fln.source-check/1\",\"outcome\":\"complete\",\"authority\":true,\"files\":{},\"commands\":{},\"theorems\":{},\"axioms\":{axioms},\"sorryDeclarations\":{sorries},\"sourceBytes\":{},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"executed\":{executed}{macro_json}{}}}\n",
                    result.files, result.commands, result.theorems, loaded.total_bytes,
                    json_string(&result.base_logical_root.to_string()), json_string(&result.result_logical_root.to_string()), olean_json)
            } else {
                let base = olean_base.as_ref().map_or(String::new(), |base| {
                    format!(" against {} imported .olean modules ({} declarations, {})", base.modules, base.declarations, posture_sentence(&base.report))
                });
                let axioms = if axioms == 0 {
                    String::new()
                } else {
                    format!(", {axioms} axioms asserted without proof")
                };
                let sorries = if sorries == 0 {
                    String::new()
                } else {
                    format!(", {sorries} declarations use `sorry`")
                };
                let execution = macro_report.as_ref().map_or_else(
                    || "No code executed.".to_owned(),
                    |report| format!(
                        "Imported macros: {} attempts, {} VM steps. Source evaluation commands were not executed.",
                        report.attempts, report.vm_steps,
                    ),
                );
                format!("Checked {} source commands ({} theorems{axioms}{sorries}) in {} files{base}; K1 and independent checker agreed. {execution}\n", result.commands, result.theorems, result.files)
            };
            // When invoked through the one-shot CLI entry point (`fln`), the
            // `CliFastExit` guards around `engine`, `olean_base`, `result`, and
            // `loaded` skip node-by-node teardown at process exit while library
            // and test callers drop them normally.
            MultiplexerOutput::success(stdout)
        });
    match worker {
        Err(error) => failed(
            "resource",
            &format!("could not start source-check worker: {error}"),
            false,
            json,
            3,
        ),
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => failed(
                "internal-fault",
                "source-check worker panicked",
                false,
                json,
                4,
            ),
        },
    }
}

fn failed_goals(class: &str, detail: &str, json: bool, exit: u8) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        format!(
            "{{\"schema\":\"fln.goals/1\",\"outcome\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
            json_string(class),
            json_string(detail.text()),
            detail.truncated()
        )
    } else {
        format!(
            "fln goals: {class}: {}{}\n",
            detail.text(),
            if detail.truncated() {
                " [detail truncated]"
            } else {
                ""
            }
        )
    };
    MultiplexerOutput::failure(stderr, exit)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GoalsOutputMode {
    Plain,
    Json,
    Tui {
        mode: fln_tui::RenderMode,
        cols: u16,
        rows: u16,
    },
    RobotNdjson,
}

fn parse_lean_goal_block(index: u32, raw: &str) -> fln_tui::GoalView {
    let mut tag: Option<String> = None;
    let mut hypotheses: Vec<fln_tui::HypothesisView> = Vec::new();
    let mut target_lines: Vec<&str> = Vec::new();
    let mut in_target = false;

    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !in_target {
            if let Some(rest) = trimmed.strip_prefix("case ") {
                tag = Some(rest.trim().to_owned());
                continue;
            }
            if let Some(rest) = trimmed
                .strip_prefix('⊢')
                .or_else(|| trimmed.strip_prefix("|-"))
            {
                in_target = true;
                target_lines.push(rest.trim());
                continue;
            }
            if let Some((lhs, rhs)) = trimmed.split_once(':') {
                let lhs_trim = lhs.trim();
                let (ty_part, value_part) = match rhs.split_once(":=") {
                    Some((t, v)) => (t.trim().to_owned(), Some(v.trim().to_owned())),
                    None => (rhs.trim().to_owned(), None),
                };
                for ident in lhs_trim.split_whitespace() {
                    let inaccessible = ident.ends_with('✝');
                    let clean = ident.trim_end_matches('✝');
                    if clean.is_empty() {
                        continue;
                    }
                    hypotheses.push(fln_tui::HypothesisView {
                        name: fln_core::name::Name::from_components([clean]),
                        ty_text: ty_part.clone(),
                        value_text: value_part.clone(),
                        inaccessible,
                    });
                }
                continue;
            }
        }
        target_lines.push(trimmed);
    }

    let target_text = if target_lines.is_empty() {
        raw.trim().to_owned()
    } else {
        target_lines.join(" ")
    };
    fln_tui::GoalView {
        index,
        tag,
        target_text,
        target: fln_core::expr::Expr::sort(fln_core::level::Level::zero()),
        hypotheses,
    }
}

fn render_goals_via_tui(
    uri: &str,
    path: &Path,
    goals: &[String],
    output_mode: GoalsOutputMode,
) -> String {
    let cursor_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .map(|s| fln_core::name::Name::from_components([s]));
    let panel = fln_tui::GoalsPanel {
        cursor_name,
        goals: goals
            .iter()
            .enumerate()
            .map(|(i, g)| parse_lean_goal_block(i as u32, g))
            .collect(),
        provisional: true,
        remaining: 0,
    };
    let binding = fln_tui::SnapshotBinding {
        session_id: "fln-goals-cli".to_owned(),
        document_uri: uri.to_owned(),
        document_version: 1,
        publication_generation: 1,
        request_id: 1,
        snapshot_id: 1,
        epoch: 1,
        logical_root: [0u8; 32],
        receipt_digest: None,
    };
    let limits = fln_tui::TuiLimits::default();
    match output_mode {
        GoalsOutputMode::Tui { mode, cols, rows } => {
            let size = fln_tui::TerminalSize { cols, rows };
            let budget = fln_tui::PanelBudget {
                goals_lines: rows,
                ..fln_tui::PanelBudget::default()
            };
            let frame =
                fln_tui::render_goals_panel(&panel, &binding, &[], &[], size, budget, limits, mode);
            if frame.lines.is_empty() {
                String::new()
            } else {
                format!("{}\n", frame.lines.join("\n"))
            }
        }
        GoalsOutputMode::RobotNdjson => {
            format!(
                "{}\n",
                fln_tui::render_goals_robot_ndjson(&panel, &binding, &[], &[], limits)
            )
        }
        GoalsOutputMode::Plain | GoalsOutputMode::Json => unreachable!(),
    }
}

pub(super) fn run_goals(
    path: PathBuf,
    line: Option<usize>,
    col: Option<usize>,
    offset: Option<usize>,
    max_bytes: usize,
    output_mode: GoalsOutputMode,
) -> MultiplexerOutput {
    let json = matches!(
        output_mode,
        GoalsOutputMode::Json | GoalsOutputMode::RobotNdjson
    );
    let bytes = match read_bounded(&path, max_bytes, "Lean source") {
        Ok(bytes) => bytes,
        Err(error) => {
            return failed_goals(error.class(), &error.to_string(), json, error.exit_code());
        }
    };
    let text = match std::str::from_utf8(&bytes) {
        Ok(text) => text.to_owned(),
        Err(_) => {
            return failed_goals("input", "source is not valid UTF-8", json, 2);
        }
    };
    let worker = std::thread::Builder::new()
        .name("fln-goals".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || {
            let mut target_offset = if let Some(off) = offset {
                off.min(text.len())
            } else if let Some(target_line) = line {
                let target_col = col.unwrap_or(1);
                let mut cur_line = 1;
                let mut cur_col = 1;
                let mut computed_offset = 0;
                for (idx, ch) in text.char_indices() {
                    if cur_line == target_line && cur_col >= target_col {
                        computed_offset = idx;
                        break;
                    }
                    if ch == '\n' {
                        if cur_line == target_line {
                            computed_offset = idx;
                            break;
                        }
                        cur_line += 1;
                        cur_col = 1;
                    } else {
                        cur_col += 1;
                    }
                    computed_offset = idx + ch.len_utf8();
                }
                computed_offset
            } else {
                text.trim_end().len()
            };
            while target_offset > 0 && !text.is_char_boundary(target_offset) {
                target_offset -= 1;
            }

            let canonical = match path.canonicalize() {
                Ok(p) => p,
                Err(e) => {
                    return failed_goals("io", &format!("cannot canonicalize path: {e}"), json, 2);
                }
            };
            let uri = match imports::editor::file_uri(&canonical) {
                Ok(u) => u,
                Err(e) => return failed_goals("input", &e.detail, json, 2),
            };

            use fln_server::dispatch::WorkspaceChecker;
            let mut checker = lsp::Checker::new();
            let _ = checker.check(&uri, &text, &[]);
            let answer = checker.query(
                fln_server::dispatch::semantic::Query {
                    kind: fln_server::dispatch::semantic::QueryKind::Goals,
                    uri: &uri,
                    version: 1,
                    text: &text,
                    offset: target_offset,
                },
                &[],
            );

            match answer {
                Ok(Some(fln_server::dispatch::semantic::Answer::Goals { goals })) => {
                    let stdout = match output_mode {
                        GoalsOutputMode::Tui { .. } | GoalsOutputMode::RobotNdjson => {
                            render_goals_via_tui(&uri, &path, &goals, output_mode)
                        }
                        GoalsOutputMode::Json => {
                            let rendered = if goals.is_empty() {
                                "no goals".to_owned()
                            } else {
                                goals.join("\n\n")
                            };
                            let items = goals
                                .iter()
                                .map(|g| json_string(g))
                                .collect::<Vec<_>>()
                                .join(",");
                            format!(
                                "{{\"schema\":\"fln.goals/1\",\"outcome\":\"complete\",\"authority\":true,\"file\":{},\"offset\":{},\"rendered\":{},\"goals\":[{}]}}\n",
                                json_string(&path.to_string_lossy()),
                                target_offset,
                                json_string(&rendered),
                                items
                            )
                        }
                        GoalsOutputMode::Plain => {
                            let rendered = if goals.is_empty() {
                                "no goals".to_owned()
                            } else {
                                goals.join("\n\n")
                            };
                            format!("{rendered}\n")
                        }
                    };
                    MultiplexerOutput::success(stdout)
                }
                Ok(Some(_)) | Ok(None) => {
                    let stdout = match output_mode {
                        GoalsOutputMode::Tui { .. } | GoalsOutputMode::RobotNdjson => {
                            render_goals_via_tui(&uri, &path, &[], output_mode)
                        }
                        GoalsOutputMode::Json => {
                            format!(
                                "{{\"schema\":\"fln.goals/1\",\"outcome\":\"complete\",\"authority\":true,\"file\":{},\"offset\":{},\"rendered\":\"no goals\",\"goals\":[]}}\n",
                                json_string(&path.to_string_lossy()),
                                target_offset
                            )
                        }
                        GoalsOutputMode::Plain => "no goals\n".to_owned(),
                    };
                    MultiplexerOutput::success(stdout)
                }
                Err(err) => failed_goals("engine-error", &err, json, 2),
            }
        });
    match worker {
        Err(error) => failed_goals(
            "resource",
            &format!("could not start goals worker: {error}"),
            json,
            3,
        ),
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => failed_goals("internal-fault", "goals worker panicked", json, 4),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{fault_detail, inconclusive_detail};
    use fln_core::diag::{ErrorValue, ResourceReason};
    use fln_core::outcome::ResourceUsage;

    #[test]
    fn a_stopped_check_names_its_cause_as_the_editor_door_does() {
        assert_eq!(
            inconclusive_detail(fln::Inconclusive::cancelled("elaborating `answer`")),
            "(cancelled) elaborating `answer`"
        );
        let exhausted = fln::Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::ExecutionSteps,
            allowed: 10,
            observed: 11,
        })
        .with_progress("file 0, command 2");
        assert_eq!(
            inconclusive_detail(exhausted),
            "(execution_steps) execution_steps exhausted: allowed 10, observed 11 (at file 0, command 2)"
        );
        let missing = fln::Inconclusive::dependency_unavailable("module `Foo` has no verdict")
            .with_diagnostic(ErrorValue::ElaborationFailure {
                message: "unknown import".to_owned(),
            });
        assert_eq!(
            inconclusive_detail(missing),
            "(dependency_unavailable) module `Foo` has no verdict; typed cause ElaborationFailure: unknown import"
        );
    }

    #[test]
    fn a_faulted_check_names_the_broken_invariant_and_its_evidence() {
        let fault = fln::InternalFault::new("FL-INV-07", "verdict table disagrees");
        assert_eq!(
            fault_detail(fault.clone()),
            "FL-INV-07: verdict table disagrees"
        );
        assert_eq!(
            fault_detail(fault.with_evidence("run 7")),
            "FL-INV-07: verdict table disagrees (evidence: run 7)"
        );
    }
}
