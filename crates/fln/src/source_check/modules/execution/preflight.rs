//! Parse native source imports under their exact preceding grammar exports.
//! This is a syntax pass only: quotation references are checked later in each
//! module's admitted declaration world, and no preflight result is published.
use super::*;
use crate::imported_parsers::SourceParserProjection;
use crate::source_check::grammar::{PreludeWorld, SourceGrammar};
use fln_parse::command_scope::ScopeCommand;
use fln_parse::extensions::NativeSyntaxModule;
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Headers,
    Program,
    Library,
}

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

pub(super) fn check(
    modules: &[SourceModuleInput<'_>],
    limits: SourceModuleCheckLimits,
    implicit_init: bool,
) -> Result<(), SourceModuleCheckError> {
    check_mode(modules, limits, implicit_init, Mode::Program, None, |_| {
        Ok(SourceParserProjection::default())
    })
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
            let mut grammar = SourceGrammar::for_header_in_world(
                Some(module.name),
                header.module_system,
                use_header && header.prelude,
                &header_imports,
                prelude_world,
            );
            let parsers = project(module.name)?;
            if let Some(environment) = environment {
                grammar
                    .import_artifact_dependencies(environment, &parsers)
                    .map_err(|error| source_error(module.name, error))?;
            }
            let mut seen = BTreeSet::new();
            for &dependency in &dependencies[index] {
                for predecessor in graph::postorder(dependency, &dependencies, modules, &mut meter)?
                {
                    if seen.insert(predecessor) {
                        grammar
                            .import_native(
                                &completed[&predecessor],
                                headers[predecessor].module_system,
                            )
                            .map_err(|error| source_error(module.name, error))?;
                    }
                }
            }
            grammar
                .import_artifact(parsers.syntax())
                .map_err(|error| source_error(module.name, error))?;
            let commands = grammar.enter(|| super::commands(module.name, module.source, header))?;
            for (command, (at, source)) in commands.into_iter().enumerate() {
                count = count
                    .checked_add(1)
                    .filter(|count| *count <= limits.source.max_commands)
                    .ok_or(SourceModuleCheckError::Limit {
                        resource: "source commands",
                        limit: limits.source.max_commands,
                    })?;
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
