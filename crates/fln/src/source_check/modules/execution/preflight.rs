//! Parse native source imports under their exact preceding grammar exports.
//! This is a syntax pass only: quotation references are checked later in each
//! module's admitted declaration world, and no preflight result is published.
use super::*;
use crate::imported_parsers::SourceParserProjection;
use crate::source_check::grammar::{PreludeWorld, SourceGrammar, may_declare};
use fln_parse::command_scope::ScopeCommand;
use fln_parse::extensions::{ActiveGrammar, FileHistory, NativeSyntaxModule};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Headers,
    Program,
    Library,
}

// Limit both the header projection and the native replay to at most one
// import per command in the smallest worker chunk, even with custom limits.
const MIN_CHUNK: usize = 128;

/// Check the declaration grammar of a Lake source closure before loading
/// external artifacts. Imported native notation is available in dependency
/// order. No declaration is admitted and no command is executed here.
pub fn preflight_source_library(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
) -> Result<(), SourceModuleCheckError> {
    check_mode(modules, limits, false, Mode::Library, None, |_| {
        Ok(SourceParserProjection::default())
    })
}

pub(super) fn check<'a>(
    modules: &[SourceModuleInput<'a>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
) -> Result<CheckedSyntax<'a>, SourceModuleCheckError> {
    check_mode(modules, limits, implicit_init, Mode::Program, None, |_| {
        Ok(SourceParserProjection::default())
    })?;
    Ok(CheckedSyntax {
        modules: modules.to_vec(),
        bounds: bounds(&limits),
        implicit_init,
    })
}

/// Sources in which the syntax preflight found nothing to refuse. They stay borrowed, so nothing
/// has changed them since, and the same check of the same sources need not run again.
#[derive(Debug, Clone)]
pub struct CheckedSyntax<'a> {
    modules: Vec<SourceModuleInput<'a>>,
    bounds: [usize; 7],
    implicit_init: bool,
}

/// The limits that the preflight of a program holds its sources to.
fn bounds(limits: &SourceModuleCheckLimits) -> [usize; 7] {
    [
        limits.source.max_bytes,
        limits.source.max_commands,
        limits.max_modules,
        limits.max_imports,
        limits.max_name_depth,
        limits.max_work,
        limits.max_extension_bytes,
    ]
}

impl CheckedSyntax<'_> {
    /// Whether [`check`] would look at exactly what it has accepted here.
    pub(super) fn covers(
        &self,
        modules: &[SourceModuleInput<'_>],
        limits: &SourceModuleCheckLimits,
        implicit_init: bool,
    ) -> bool {
        self.implicit_init == implicit_init
            && self.bounds == bounds(limits)
            && self.modules.len() == modules.len()
            && self.modules.iter().zip(modules).all(|(checked, module)| {
                checked.name == module.name && std::ptr::eq(checked.source, module.source)
            })
    }
}

/// Install each module's checked artifact grammar before the syntax-only pass.
/// The caller supplies the exact external import order; native source grammar
/// exports still replay through the same bounded pass as ordinary programs.
pub(super) fn check_with_parsers(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
    environment: &Environment,
    project: impl FnMut(&Name) -> Result<SourceParserProjection, SourceModuleCheckError>,
) -> Result<(), SourceModuleCheckError> {
    check_mode(
        modules,
        limits,
        implicit_init,
        Mode::Program,
        Some(environment),
        project,
    )
}

/// Artifact syntax cannot parse until its checked import receipt exists. Keep
/// all header and graph checks available before that potentially costly import.
pub(super) fn check_headers(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
) -> Result<(), SourceModuleCheckError> {
    check_mode(modules, limits, implicit_init, Mode::Headers, None, |_| {
        Ok(SourceParserProjection::default())
    })
}

fn check_mode(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
    mode: Mode,
    environment: Option<&Environment>,
    mut project: impl FnMut(&Name) -> Result<SourceParserProjection, SourceModuleCheckError>,
) -> Result<(), SourceModuleCheckError> {
    if modules.len() > limits.max_modules {
        return Err(SourceModuleCheckError::Limit {
            resource: "modules",
            limit: limits.max_modules,
        });
    }
    let mut meter = Meter {
        work: 0,
        bytes: 0,
        limits,
    };
    let mut by_name = BTreeMap::new();
    let mut bytes = 0usize;
    let mut imports = 0usize;
    let mut headers = Vec::new();
    for (index, module) in modules.iter().enumerate() {
        graph::validate_name(module.name, &mut meter)?;
        if by_name.insert(module.name.clone(), index).is_some() {
            return Err(SourceModuleCheckError::DuplicateModule(module.name.clone()));
        }
        bytes = bytes
            .checked_add(module.source.len())
            .filter(|bytes| *bytes <= limits.source.max_bytes)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "source bytes",
                limit: limits.source.max_bytes,
            })?;
        let mut header =
            parse_source_header(module.source).map_err(|error| SourceModuleCheckError::Header {
                module: module.name.clone(),
                error,
            })?;
        validate_source_header(module.name, &header)?;
        if (implicit_init || header.module_system) && !header.prelude {
            header.imports.insert(0, Name::from_components(["Init"]));
        }
        imports = imports
            .checked_add(header.imports.len())
            .filter(|imports| *imports <= limits.max_imports)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "imports",
                limit: limits.max_imports,
            })?;
        for import in &header.imports {
            graph::validate_name(import, &mut meter)?;
        }
        headers.push(header);
    }
    // Artifact imports do not supply native quoted templates. Their existence
    // and receipt authority are validated by the real execution graph.
    let dependencies: Vec<Vec<usize>> = headers
        .iter()
        .map(|header| {
            header
                .imports
                .iter()
                .filter_map(|name| by_name.get(name).copied())
                .collect()
        })
        .collect();
    if mode == Mode::Headers {
        for root in 0..modules.len() {
            graph::postorder(root, &dependencies, modules, &mut meter)?;
        }
        return Ok(());
    }
    let mut completed = BTreeMap::<usize, NativeSyntaxModule>::new();
    let mut count = 0usize;
    for root in 0..modules.len() {
        let order = graph::postorder(root, &dependencies, modules, &mut meter)?;
        for index in order {
            if completed.contains_key(&index) {
                continue;
            }
            let module = modules[index];
            let header = &headers[index];
            // The checked library path applies the restricted import grammar
            // only to module-system files (check_source_files_recording).
            let use_header = mode != Mode::Library || header.module_system;
            let prelude_world = if implicit_init {
                PreludeWorld::EmptyClosure
            } else {
                PreludeWorld::SeedFallback
            };
            let mut header_imports = header.imports.clone();
            let mut seen_imports = BTreeSet::new();
            for &dependency in &dependencies[index] {
                for predecessor in graph::postorder(dependency, &dependencies, modules, &mut meter)?
                {
                    if seen_imports.insert(predecessor) {
                        for import in &headers[predecessor].imports {
                            if !header_imports.contains(import) {
                                header_imports.push(import.clone());
                            }
                        }
                    }
                }
            }
            let fresh_grammar = || {
                SourceGrammar::for_header_in_world(
                    Some(module.name),
                    header.module_system,
                    use_header && header.prelude,
                    &header_imports,
                    prelude_world,
                )
            };
            let mut grammar = fresh_grammar();
            let parsers = project(module.name)?;
            if let Some(environment) = environment {
                grammar
                    .import_artifact_dependencies(environment, &parsers)
                    .map_err(|error| source_error(module.name, error))?;
            }
            // Record the caller's actual replay order without allocating a
            // second graph or repeating any metered DFS on a worker. A hole
            // means a predecessor exported syntax and requires serial work.
            let mut replay = [None; MIN_CHUNK];
            let mut seen = BTreeSet::new();
            for &dependency in &dependencies[index] {
                for predecessor in graph::postorder(dependency, &dependencies, modules, &mut meter)?
                {
                    if seen.insert(predecessor) {
                        let native = &completed[&predecessor];
                        let module_system = headers[predecessor].module_system;
                        grammar
                            .import_native(native, module_system)
                            .map_err(|error| source_error(module.name, error))?;
                        if let Some(slot) = replay.get_mut(seen.len() - 1)
                            && native.is_empty()
                        {
                            *slot = Some((native, module_system));
                        }
                    }
                }
            }
            let syntax = parsers.syntax();
            grammar
                .import_artifact(syntax)
                .map_err(|error| source_error(module.name, error))?;
            let available = limits
                .source
                .max_commands
                .saturating_sub(count)
                .min(limits.max_work.saturating_sub(meter.work));
            let replay = replay.get(..seen.len()).filter(|replay| {
                mode == Mode::Library
                    && limits.source.worker_threads >= 2
                    && available >= 2 * MIN_CHUNK
                    && environment.is_none()
                    && syntax.is_empty()
                    && parsers.aliases().is_empty()
                    && parsers.rule_keys().is_empty()
                    && header_imports.len() <= MIN_CHUNK
                    // External-only headers retain their serial command history.
                    && (header_imports.is_empty() || !seen.is_empty())
                    && replay.iter().all(Option::is_some)
            });
            let (commands, stable) = grammar.enter(|| {
                let partition = || {
                    let commands = super::commands(module.name, module.source, header)?;
                    let stable = if replay.is_some() && commands.len() >= 2 * MIN_CHUNK {
                        commands
                            .iter()
                            .take(available)
                            .take_while(|(_, source)| {
                                !may_declare(source)
                                    && matches!(fln_parse::command_scope::parse(source), Ok(None))
                            })
                            .count()
                    } else {
                        0
                    };
                    Ok::<_, SourceModuleCheckError>((commands, stable))
                };
                // Use one of the remaining jobs only during partition and
                // prefix discovery. Small bodies have little work to hide.
                if replay.is_some() && module.source.len() - header.body_start.0 >= 4096 {
                    fln_parse::extensions::with_own_syntax_warmup(partition)
                } else {
                    partition()
                }
            })?;
            let mut checked = 0;
            if let Some(replay) = replay {
                let worker_grammar = || {
                    let mut worker = fresh_grammar();
                    // Even an empty import advances the generation and clears
                    // the grammar cache, disabling census-only command reuse.
                    for &entry in replay {
                        let (native, module_system) = entry?;
                        worker.import_native(native, module_system).ok()?;
                    }
                    worker.import_artifact(syntax).ok()?;
                    Some(worker)
                };
                checked = check_library_prefix(
                    module.name,
                    &commands[..stable],
                    &mut grammar,
                    &worker_grammar,
                    &mut meter,
                )?;
                count += checked;
            }
            #[cfg(test)]
            tests::LAST_PREFIX.set(checked);
            let mut ahead = ParsedAhead::default();
            for (command, &(at, source)) in commands.iter().enumerate().skip(checked) {
                count = count
                    .checked_add(1)
                    .filter(|count| *count <= limits.source.max_commands)
                    .ok_or(SourceModuleCheckError::Limit {
                        resource: "source commands",
                        limit: limits.source.max_commands,
                    })?;
                if mode == Mode::Program
                    && ahead.passes(command, &commands, &grammar, limits.source.worker_threads)
                {
                    #[cfg(test)]
                    tests::PASSED_AHEAD.set(tests::PASSED_AHEAD.get() + 1);
                    meter.work(1)?;
                    continue;
                }
                check_command(
                    module.name,
                    command,
                    at,
                    source,
                    &mut grammar,
                    &mut meter,
                    mode,
                )?;
            }
            completed.insert(
                index,
                grammar
                    .export_native()
                    .map_err(|error| source_error(module.name, error))?,
            );
        }
    }
    Ok(())
}

/// Commands of a program parsed ahead of their turn, on several threads. Most commands neither
/// change the grammar nor the scope, and need only be parsed; what they do in the grammar in
/// effect then does not depend on the others. Every other command, and every one that cannot be
/// parsed, is left to its turn, so errors come in source order as if there had been one thread.
#[derive(Default)]
struct ParsedAhead {
    /// What they were parsed with.
    grammar: Option<Arc<ActiveGrammar>>,
    /// The first of them.
    first: usize,
    /// Whether each needs nothing more.
    passes: Vec<bool>,
}

impl ParsedAhead {
    /// How many to begin with in a new grammar. It may not stay for long.
    const LEAST: usize = 256;

    /// Whether `commands[command]` has no error, changes nothing and has its turn in `grammar`.
    fn passes(
        &mut self,
        command: usize,
        commands: &[(fln_parse::BytePos, &[u8])],
        grammar: &SourceGrammar,
        threads: usize,
    ) -> bool {
        if threads < 2 {
            return false;
        }
        let active = grammar.active();
        let unchanged = self
            .grammar
            .as_ref()
            .is_some_and(|before| Arc::ptr_eq(before, &active));
        if !unchanged || command >= self.first + self.passes.len() {
            // As long as the grammar stays, ever more: at most a few for each that is used.
            let most = if unchanged {
                4 * self.passes.len()
            } else {
                Self::LEAST
            };
            let mut next =
                commands[command..commands.len().min(command + most.max(Self::LEAST))].to_vec();
            self.first = command;
            self.passes.clear();
            if next.len() < Self::LEAST / 4 {
                // The rest of the file is soon done.
                self.passes.resize(next.len(), false);
            } else {
                let last = grammar.last_macro_scope();
                // Who elaborates the commands need not parse them again.
                let history = FileHistory::of_this_thread();
                let passes = crate::shares::in_shares(&mut next, threads - 1, 8, |share| {
                    let passes = |(_, source): &(fln_parse::BytePos, &[u8])| {
                        active.rehearse(last, || parses(source)) == (true, last)
                    };
                    history.enter(|| share.iter().map(passes).collect::<Vec<_>>())
                });
                self.passes.extend(passes.into_iter().flatten());
            }
            self.grammar = Some(active);
        }
        self.passes[command - self.first]
    }
}

/// Whether [`check_command`] would only parse `source`, and find no error in it.
fn parses(source: &[u8]) -> bool {
    !may_declare(source)
        && matches!(fln_parse::command_scope::parse(source), Ok(None))
        && match fln_parse::command_scope::mutual::parse(source) {
            Ok(None) => fln_parse::parse_source_command(source).is_ok(),
            Ok(Some(_)) => true,
            Err(_) => false,
        }
}

/// The caller has selected the stable prefix within both command and work limits.
/// With no control command or possible syntax declaration, each command costs
/// exactly one step. Keep both checks in the ordinary parser even on workers.
fn check_library_prefix(
    module: &Name,
    commands: &[(fln_parse::BytePos, &[u8])],
    grammar: &mut SourceGrammar,
    worker_grammar: &(impl Fn() -> Option<SourceGrammar> + Sync),
    meter: &mut Meter,
) -> Result<usize, SourceModuleCheckError> {
    // Lake has already reserved slots for any concurrent startup tasks.
    // Bound the remaining width, including the caller, by grammar cost.
    let limits = meter.limits;
    let stable = commands.len();
    let width = limits.source.worker_threads.min(8).min(stable / MIN_CHUNK);
    if width < 2 {
        return Ok(0);
    }
    let chunk = stable.div_ceil(width);
    let check = |index: usize, grammar: &mut SourceGrammar, meter: &mut Meter| {
        let (at, source) = commands[index];
        check_command(module, index, at, source, grammar, meter, Mode::Library)
    };
    // Initialize the parser on the original stack, then retain the first
    // contiguous chunk in the caller's command history for cold elaboration.
    check(0, grammar, meter)?;
    if grammar.has_allocated_macro_scopes() {
        return Ok(1);
    }
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for start in (chunk..stable).step_by(chunk) {
            let len = chunk.min(stable - start);
            let worker = std::thread::Builder::new()
                .name("fln-preflight".to_owned())
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(scope, move || {
                    let Some(mut grammar) = worker_grammar() else {
                        // Replay refused. Resume this entire chunk serially.
                        return 0;
                    };
                    let mut local = Meter {
                        work: 0,
                        bytes: 0,
                        limits,
                    };
                    for offset in 0..len {
                        if check(start + offset, &mut grammar, &mut local).is_err()
                            || grammar.has_allocated_macro_scopes()
                        {
                            return offset;
                        }
                    }
                    len
                });
            let Ok(worker) = worker else {
                // Leave this chunk and the remaining suffix to the caller.
                break;
            };
            workers.push((len, worker));
        }
        let caller = (1..chunk).try_for_each(|index| check(index, grammar, meter));
        let results = workers
            .into_iter()
            .map(|(len, worker)| (len, worker.join()))
            .collect::<Vec<_>>();
        caller?;
        if grammar.has_allocated_macro_scopes() {
            return Ok(chunk);
        }
        // Commit only consecutive successes in source order. An error or
        // scope-allocating expansion starts the ordinary serial suffix at
        // that exact command, with the original coordinates and scope seed.
        let mut checked = chunk;
        for (len, result) in results {
            let parsed = result.map_err(|_| {
                source_error(
                    module,
                    EngineExecutionError::UnexpectedPublication {
                        detail: "library preflight worker panicked",
                    },
                )
            })?;
            meter.work(parsed)?;
            checked += parsed;
            if parsed < len {
                break;
            }
        }
        Ok(checked)
    })
}

fn check_command(
    module: &Name,
    index: usize,
    at: fln_parse::BytePos,
    source: &[u8],
    grammar: &mut SourceGrammar,
    meter: &mut Meter,
    mode: Mode,
) -> Result<(), SourceModuleCheckError> {
    use crate::source_check::{SourceStep, in_steps};
    let mut queue = std::collections::VecDeque::from([SourceStep::Command((at, source), true)]);
    while let Some(step) = queue.pop_front() {
        meter.work(1)?;
        let (at, source) = match step {
            SourceStep::Scope(_, scope) => {
                grammar.observe(&scope);
                continue;
            }
            SourceStep::Command(command, _) => command,
        };
        let control = grammar
            .enter(|| fln_parse::command_scope::parse(source))
            .map_err(|error| parse_error(module, index, at, error))?;
        let temporary = match control {
            Some(ScopeCommand::OpenIn {
                names,
                scoped,
                body,
            }) => Some((
                if scoped {
                    ScopeCommand::OpenScoped(names)
                } else {
                    ScopeCommand::Open(names)
                },
                body,
            )),
            Some(ScopeCommand::SetOptionIn { name, value, body }) => {
                Some((ScopeCommand::SetOption { name, value }, body))
            }
            Some(ScopeCommand::GuardMsgs { body, .. }) => {
                // The scope parser locates a balanced specification but does not
                // validate its contents. Do that before admitting any external
                // imports, in the same grammar and original coordinate system.
                // This is syntax only: capture capabilities and message matching
                // remain decisions of execution and the presentation's judge.
                grammar
                    .enter(|| fln_parse::command_scope::guard_spec::parse(source, body))
                    .map_err(|error| parse_error(module, index, at, error))?;
                queue.push_front(SourceStep::Command(
                    (fln_parse::BytePos(at.0 + body), &source[body..]),
                    false,
                ));
                continue;
            }
            Some(ScopeCommand::In { head, body }) => {
                for step in crate::source_check::in_command_steps(at, source, head, body)
                    .into_iter()
                    .rev()
                {
                    queue.push_front(step);
                }
                continue;
            }
            Some(scope) => {
                grammar.observe(&scope);
                continue;
            }
            None => None,
        };
        if let Some((scope, body)) = temporary {
            for step in in_steps(at, source, scope, body).into_iter().rev() {
                queue.push_front(step);
            }
            continue;
        }
        if grammar.preflight_declaration(source).map_err(|error| {
            source_error(
                module,
                EngineExecutionError::BatchCommand {
                    index,
                    at: Some(at),
                    error: Box::new(error),
                },
            )
        })? {
            continue;
        }
        if mode == Mode::Library {
            // Keep Lake's declaration-only parser, native expansion and
            // first-invalid-token offset. A program may also contain #eval.
            grammar
                .enter(|| crate::source_records::parse_scoped_command(source))
                .map_err(|error| SourceModuleCheckError::Source {
                    module: module.clone(),
                    error: crate::source_check::command_error(0, index, at, error),
                })?;
        } else {
            grammar
                .enter(|| {
                    if fln_parse::command_scope::mutual::parse(source)?.is_none() {
                        fln_parse::parse_source_command(source)?;
                    }
                    Ok(())
                })
                .map_err(|error| parse_error(module, index, at, error))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    std::thread_local! {
        pub(super) static LAST_PREFIX: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        pub(super) static PASSED_AHEAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    fn library_limits(jobs: usize) -> SourceModuleCheckLimits {
        let admission =
            crate::EngineAdmissionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024));
        SourceModuleCheckLimits::new(SourceCheckLimits::new(admission).with_worker_threads(jobs))
    }

    #[test]
    fn a_program_parsed_ahead_is_judged_as_if_each_command_had_its_turn() {
        let name = Name::from_components(["Main"]);
        let plain = |count: usize| "theorem t (p : Prop) (h : p) : p := h\n".repeat(count);
        let notation =
            "notation \"both(\" p \", \" q \")\" => forall (r : Prop), (p -> q -> r) -> r\n";
        let using = "theorem u (p q : Prop) (h : both(p, q)) : both(p, q) := h\n";
        let wrong = "theorem t (p : Prop : p := h\n";
        let run = |source: &str, threads, commands: usize, work: usize| {
            let mut limits = library_limits(threads);
            limits.source.max_commands = commands;
            limits.max_work = work;
            PASSED_AHEAD.set(0);
            let module = SourceModuleInput {
                name: &name,
                source: source.as_bytes(),
            };
            let judged = check(&[module], limits, true)
                .map(|_| ())
                .map_err(|error| (error.to_string(), error.disposition()));
            (judged, PASSED_AHEAD.get())
        };
        const NO_LIMIT: usize = 1 << 20;
        // A file, whether it is accepted, and how many of its commands at least are passed ahead.
        for (label, file, accepted, ahead) in [
            ("one grammar", plain(700), true, 700),
            ("a few commands", plain(20), true, 0),
            (
                "an error among them",
                format!("{}{wrong}{}{wrong}", plain(500), plain(200)),
                false,
                500,
            ),
            (
                "an error at the end",
                format!("{}{wrong}", plain(300)),
                false,
                256,
            ),
            (
                "a notation is declared",
                format!(
                    "{}{notation}{}{}",
                    plain(300),
                    using.repeat(300),
                    plain(300)
                ),
                true,
                900,
            ),
            (
                "a notation is used too early",
                format!("{}{using}{notation}{}", plain(300), plain(300)),
                false,
                300,
            ),
            (
                "a notation is used after its section",
                format!(
                    "{}section\nlocal {notation}{}end\n{}{using}",
                    plain(100),
                    using.repeat(300),
                    plain(300)
                ),
                false,
                600,
            ),
            (
                "scopes and other commands among them",
                format!(
                    "{}namespace N\n{}open N in\ntheorem v (p : Prop) (h : p) : p := h\n\
                     mutual\ntheorem a : True := b\ntheorem b : True := a\nend\n\
                     #check t\nset_option autoImplicit true\n{}end N\n{}",
                    plain(100),
                    plain(300),
                    plain(300),
                    plain(300)
                ),
                true,
                800,
            ),
        ] {
            let source = format!("prelude\n{file}");
            let (in_turn, none) = run(&source, 1, NO_LIMIT, NO_LIMIT);
            assert_eq!(in_turn.is_ok(), accepted, "{label}: {in_turn:?}");
            assert_eq!(none, 0, "{label}");
            for threads in [2, 40] {
                let (judged, passed) = run(&source, threads, NO_LIMIT, NO_LIMIT);
                assert_eq!(judged, in_turn, "{label} on {threads} threads");
                assert!(
                    passed >= ahead && (ahead > 0 || passed == 0),
                    "{label}: {passed} passed ahead"
                );
            }
            // A limit ends it at the same command, unless an error comes before that.
            for limit in [300, 301] {
                for (commands, work) in [(limit, NO_LIMIT), (NO_LIMIT, limit)] {
                    assert_eq!(
                        run(&source, 8, commands, work).0,
                        run(&source, 1, commands, work).0,
                        "{label} within {commands} commands and {work} steps"
                    );
                }
            }
        }
    }

    #[test]
    fn library_prefix_handles_an_interpreter_request_during_partition() {
        fln_parse::builtin_interpreter::reference_builtin_interpreter();
        let name = Name::from_components(["Main"]);
        // Filtering trivia invokes the interpreter for recommended_spelling.
        // The stable prefix must stop there even with a later invalid query.
        let source = format!(
            "module\r\nprelude\r\n{}recommended_spelling \"plus\" for \"+++\" in [x]\r\n\
             -- λ\r\n#eval 1\r\n#check 2\r\n",
            "public def x := 1\r\n".repeat(256)
        );
        let input = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        let run = |jobs| preflight_source_library(&[input], library_limits(jobs)).unwrap_err();
        let parallel = run(2);
        assert_eq!(LAST_PREFIX.get(), 256);
        assert!(matches!(
            &parallel,
            SourceModuleCheckError::Source {
                error: SourceCheckError::Command { command: 257, offset, .. },
                ..
            } if *offset == source.find("#eval").unwrap()
        ));
        let serial = run(1);
        assert_eq!(LAST_PREFIX.get(), 0);
        assert_eq!(parallel.to_string(), serial.to_string());
        assert_eq!(parallel.disposition(), serial.disposition());
    }

    #[test]
    fn library_prefix_keeps_macro_scope_effects_on_the_caller() {
        let name = Name::from_components(["Main"]);
        let fresh = || SourceGrammar::for_header(Some(&name), true, true, &[]);
        // Three chunks. A builtin interpolation in the middle one leaves
        // that command and all later work for serial replay. An expansion
        // already performed by the caller must not be consumed twice.
        for (index, expected) in [(192, 192), (32, 128)] {
            let mut grammar = fresh();
            let mut meter = Meter {
                work: 0,
                bytes: 0,
                limits: library_limits(5),
            };
            let mut commands = vec![(fln_parse::BytePos(0), &b"def x := 1"[..]); 384];
            commands[index].1 = br#"def text := s!"value {1}""#;
            let checked = check_library_prefix(
                &name,
                &commands,
                &mut grammar,
                &|| Some(fresh()),
                &mut meter,
            )
            .unwrap();
            assert_eq!(checked, expected);
            assert_eq!(meter.work, checked);
            assert_eq!(grammar.has_allocated_macro_scopes(), index < checked);
            if index == checked {
                let (at, source) = commands[index];
                check_command(
                    &name,
                    index,
                    at,
                    source,
                    &mut grammar,
                    &mut meter,
                    Mode::Library,
                )
                .unwrap();
                assert!(grammar.has_allocated_macro_scopes());
            }
        }
    }

    #[test]
    fn library_prefix_uses_the_available_width_including_the_caller() {
        let name = Name::from_components(["Main"]);
        let commands = vec![(fln_parse::BytePos(0), &b"def x := 1"[..]); 1024];
        // Refuse every worker grammar. Only the caller's contiguous chunk
        // can commit, exposing the actual partition and the eight-job cap.
        for (jobs, expected) in [(1, 0), (2, 512), (3, 342), (4, 256), (32, 128)] {
            let mut grammar = SourceGrammar::for_header(Some(&name), true, true, &[]);
            let mut meter = Meter {
                work: 0,
                bytes: 0,
                limits: library_limits(jobs),
            };
            let checked =
                check_library_prefix(&name, &commands, &mut grammar, &|| None, &mut meter).unwrap();
            assert_eq!(checked, expected, "{jobs} parser jobs");
            assert_eq!(meter.work, checked);
        }
    }

    #[test]
    fn library_prefix_setup_refusal_leaves_worker_chunks_uncharged() {
        let name = Name::from_components(["Main"]);
        let mut grammar = SourceGrammar::for_header(Some(&name), true, true, &[]);
        let mut meter = Meter {
            work: 0,
            bytes: 0,
            limits: library_limits(5),
        };
        let commands = vec![(fln_parse::BytePos(0), &b"def x := 1"[..]); 384];
        let checked =
            check_library_prefix(&name, &commands, &mut grammar, &|| None, &mut meter).unwrap();
        assert_eq!(checked, 128);
        assert_eq!(meter.work, checked);
    }

    #[test]
    fn imported_library_prefix_replays_the_first_failure_at_its_original_budget() {
        let base = Name::from_components(["Base"]);
        let user = Name::from_components(["User"]);
        let prefix = "public def x := 1\r\n".repeat(260);
        let suffix = "public def y := 2\r\n".repeat(122);
        let source = format!(
            "module\r\nprelude\r\npublic import Base\r\n{prefix}-- λ\r\n#eval 1\r\n{suffix}#check 2\r\n"
        );
        let inputs = [
            SourceModuleInput {
                name: &base,
                source: b"module\nprelude\npublic def anchor := 1\n",
            },
            SourceModuleInput {
                name: &user,
                source: source.as_bytes(),
            },
        ];
        let run = |jobs, commands: usize, work: usize| {
            let mut limits = library_limits(jobs);
            limits.source.max_commands = 1 + commands;
            // Three names, two root walks (3 + 5), two dependency walks
            // (3 + 3) and Base's one command precede User's first command.
            limits.max_work = 18 + work;
            preflight_source_library(&inputs, limits).unwrap_err()
        };
        let first = run(1, 384, 384);
        assert!(matches!(
            &first,
            SourceModuleCheckError::Source {
                error: SourceCheckError::Command { command: 260, offset, .. },
                ..
            } if *offset == source.find("#eval").unwrap()
        ));
        for jobs in [2, 3, 4, 8, 32] {
            for (commands, work) in [(384, 384), (261, 261), (260, 260), (261, 260)] {
                let serial = run(1, commands, work);
                assert_eq!(LAST_PREFIX.get(), 0);
                let parallel = run(jobs, commands, work);
                assert_eq!(LAST_PREFIX.get(), 260);
                assert_eq!(parallel.to_string(), serial.to_string());
                assert_eq!(parallel.disposition(), serial.disposition());
            }
        }
    }

    #[test]
    fn imported_library_prefix_requires_empty_transitive_exports() {
        let names = ["Base", "Middle", "User"].map(|name| Name::from_components([name]));
        let prefix = "def x := 1\n".repeat(256);
        let run = |base: &[u8], tail: &str| {
            let user = format!("prelude\nimport Middle\n{prefix}{tail}");
            let sources = [base, b"prelude\nimport Base\n", user.as_bytes()];
            let inputs = std::array::from_fn::<_, 3, _>(|index| SourceModuleInput {
                name: &names[index],
                source: sources[index],
            });
            preflight_source_library(&inputs, library_limits(4)).unwrap();
            LAST_PREFIX.get()
        };
        assert_eq!(run(b"prelude\ndef anchor := 1\n", ""), 256);
        assert_eq!(
            run(
                "prelude\nnotation \"⟪\" p \"⟫\" => p\n".as_bytes(),
                "def wrap (P : Prop) (h : P) : P := ⟪h⟫\n"
            ),
            0
        );
    }

    #[test]
    fn library_prefix_preserves_source_order_and_limit_precedence() {
        let name = Name::from_components(["Main"]);
        let prefix = "def x := 1\r\n".repeat(256);
        let source = format!("prelude\r\n{prefix}-- invalid λ\r\n#eval 1\r\n{prefix}#check 2\r\n");
        let input = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        // A single-component name, the graph color and the root visit each
        // cost one step before command processing begins.
        let run = |jobs, max_commands, work: usize| {
            let mut limits = library_limits(jobs);
            limits.source.max_commands = max_commands;
            limits.max_work = 3 + work;
            preflight_source_library(&[input], limits).unwrap_err()
        };
        let first = run(1, 514, 514);
        assert!(matches!(
            &first,
            SourceModuleCheckError::Source {
                error: SourceCheckError::Command { command: 256, offset, .. },
                ..
            } if *offset == source.find("#eval").unwrap()
        ));
        for jobs in [4, 8, 32] {
            for (commands, work) in [(514, 514), (257, 257)] {
                let error = run(jobs, commands, work);
                assert_eq!(error.to_string(), first.to_string());
                assert_eq!(error.disposition(), first.disposition());
            }
            assert!(matches!(
                run(jobs, 256, 256),
                SourceModuleCheckError::Limit {
                    resource: "source commands",
                    ..
                }
            ));
            assert!(matches!(
                run(jobs, 257, 256),
                SourceModuleCheckError::Limit {
                    resource: "module work",
                    ..
                }
            ));
        }
    }

    #[test]
    fn library_prefix_stops_before_notation_and_temporary_scopes() {
        let name = Name::from_components(["Main"]);
        let prefix = "def x := 1\n".repeat(256);
        let source = format!(
            "prelude\n{prefix}notation \"⟪\" p \"⟫\" => p\n\
             set_option pp.universes true in\n\
             def viaNotation (P : Prop) : Prop := ⟪P⟫\n"
        );
        let input = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        for jobs in [1, 4] {
            let mut limits = library_limits(jobs);
            limits.source.max_commands = 258;
            // Graph, prefix, notation, wrapper and four in_steps.
            limits.max_work = 3 + 256 + 1 + 1 + 4;
            preflight_source_library(&[input], limits).unwrap();
            limits.max_work -= 1;
            assert!(matches!(
                preflight_source_library(&[input], limits),
                Err(SourceModuleCheckError::Limit {
                    resource: "module work",
                    ..
                })
            ));
        }
    }

    fn preflight(source: &str, implicit_init: bool) -> Result<(), SourceModuleCheckError> {
        let name = Name::from_components(["Main"]);
        let input = SourceModuleInput {
            name: &name,
            source: source.as_bytes(),
        };
        let admission =
            crate::EngineAdmissionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024));
        check(
            &[input],
            SourceModuleCheckLimits::new(SourceCheckLimits::new(admission)),
            implicit_init,
        )
        .map(|_| ())
    }

    #[test]
    fn consecutive_module_macros_survive_program_and_library_preflight() {
        let source = r#"module
prelude
public import Init.Coe
macro "max" : prec => `(prec| 1024)
macro "arg" : prec => `(prec| 1023)
macro "lead" : prec => `(prec| 1022)
def tail (P : Prop) : Prop := P
"#;
        for implicit_init in [false, true] {
            preflight(source, implicit_init).unwrap();
            let malformed = format!("{source}def broken (P : Prop) := (\n");
            let error = preflight(&malformed, implicit_init).unwrap_err();
            assert!(matches!(
                error,
                SourceModuleCheckError::Source {
                    error: SourceCheckError::Command { command: 4, .. },
                    ..
                }
            ));
        }
        let name = Name::from_components(["Main"]);
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            crate::EngineAdmissionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        preflight_source_library(
            &[SourceModuleInput {
                name: &name,
                source: source.as_bytes(),
            }],
            limits,
        )
        .unwrap();
    }

    #[test]
    fn library_preflight_uses_only_reachable_notation_in_dependency_order() {
        let base = Name::from_components(["Base"]);
        let user = Name::from_components(["User"]);
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            crate::EngineAdmissionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let declaration = "prelude\nnotation \"⟪\" p \"⟫\" => p\n";
        let consumer = "def wrap (P : Prop) (h : P) : P := ⟪h⟫\n";
        let inputs = |source: &str| {
            preflight_source_library(
                &[
                    SourceModuleInput {
                        name: &user,
                        source: source.as_bytes(),
                    },
                    SourceModuleInput {
                        name: &base,
                        source: declaration.as_bytes(),
                    },
                ],
                limits,
            )
        };
        inputs(&format!("prelude\nimport Base\n{consumer}")).unwrap();
        assert!(inputs(&format!("prelude\n{consumer}")).is_err());
        assert!(inputs("prelude\nimport Base\n#eval 1\n").is_err());
    }

    #[test]
    fn guard_preflight_rejects_malformed_policies_before_import_admission() {
        for implicit_init in [false, true] {
            for spec in [
                "whitespace := invalidGuardMode",
                "ordering := invalidGuardMode",
                "substring := invalidGuardMode",
                "positions := invalidGuardMode",
                "drop invalidGuardMode",
                "unknownGuardOption := true",
                "whitespace := exact, whitespace := invalidGuardMode",
                "info,",
            ] {
                let source = format!(
                    "import UnavailableGuardDependency\n#guard_msgs ({spec}) in\n#check 1\n"
                );
                let error = preflight(&source, implicit_init).unwrap_err();
                assert!(matches!(
                    error,
                    SourceModuleCheckError::Source {
                        error: SourceCheckError::Command { .. },
                        ..
                    }
                ));
            }
        }
    }

    #[test]
    fn guard_preflight_is_syntax_only_not_a_message_judge() {
        for spec in [
            "",
            "info",
            "drop info",
            "pass error, drop all",
            "positions := true",
            "drop error",
            "ordering := sorted, substring := true, whitespace := lax",
        ] {
            let source = format!(
                "prelude\n/-- intentionally not the generated message -/\n\
                 #guard_msgs ({spec}) in\n#check 1\n"
            );
            preflight(&source, false).unwrap();
        }
        preflight("prelude\n#guard_msgs in\n#check 1\n", false).unwrap();
    }

    #[test]
    fn guard_preflight_retains_original_offsets_inside_temporary_wrappers() {
        let source = concat!(
            "prelude\r\n",
            "set_option pp.universes true in\r\n",
            "/-- Unicode λ before the error -/\r\n",
            "#guard_msgs (whitespace := invalidGuardMode) in\r\n",
            "#check 1\r\n",
        );
        let error = preflight(source, false).unwrap_err();
        let SourceModuleCheckError::Source {
            error: SourceCheckError::Command { error, .. },
            ..
        } = error
        else {
            panic!("expected a positioned command parse error: {error:?}");
        };
        assert_eq!(
            error.primary_source_offset(),
            Some(fln_parse::BytePos(source.find("invalidGuardMode").unwrap()))
        );
    }

    #[test]
    fn guard_preflight_validates_nested_headers_and_still_checks_the_body() {
        let source = concat!(
            "prelude\n#guard_msgs in\n",
            "#guard_msgs (positions := invalidGuardMode) in\n#check 1\n",
        );
        assert!(preflight(source, false).is_err());
        assert!(preflight("prelude\n#guard_msgs (drop info) in\n#check (\n", false).is_err());
        // Nested guards may be refused by execution, but well-formed syntax is
        // not an execution-capability failure in this pre-import pass.
        preflight(
            "prelude\n#guard_msgs in\n#guard_msgs (drop info) in\n#check 1\n",
            false,
        )
        .unwrap();
    }
}
