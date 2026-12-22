//! Document outlines join explicit parser names to the checked source snapshot.
//! Generated helpers and anonymous instances have no invented source name.
use super::super::grammar::{self, SourceGrammar};
use super::*;
use fln_elab::records::imported::ImportedStructures;
use fln_env::constants::ConstantInfo;
use fln_parse::command_scope::ScopeCommand;
use fln_syntax::tree::Syntax;
use std::ops::Range;

/// Bounds for enumerating an outline, in addition to ordinary module checking.
#[derive(Debug, Clone, Copy)]
pub struct DocumentSymbolLimits {
    pub max_source_bytes: usize,
    pub max_modules: usize,
    pub max_commands: usize,
    pub max_syntax_nodes: usize,
}
impl Default for DocumentSymbolLimits {
    fn default() -> Self {
        Self {
            max_source_bytes: 1024 * 1024,
            max_modules: 256,
            max_commands: 4096,
            max_syntax_nodes: 100_000,
        }
    }
}

/// An explicitly named, admitted declaration in the requested source module.
/// Both ranges use the original UTF-8 bytes. The name is qualified for a flat
/// outline, with module-private implementation prefixes removed for display.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceDocumentSymbol {
    pub name: Name,
    pub range: Range<usize>,
    pub selection_range: Range<usize>,
}

/// An explicitly named, admitted declaration in the requested source module,
/// retaining its admitted constant identity, display name, original UTF-8 byte
/// spans, optional Lean doc comment, and module-local privacy flag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceCheckedDeclarationOrigin {
    pub admitted_name: Name,
    pub display_name: Name,
    pub range: Range<usize>,
    pub selection_range: Range<usize>,
    pub docstring: Option<String>,
    pub is_private: bool,
}

/// The admitted identity is separate from the user-facing outline name: private
/// declarations must still join the elaborator's exact constant, not its label.
pub(super) struct SourceDeclarationOrigin {
    pub name: Name,
    pub symbol: SourceDocumentSymbol,
    pub docstring: Option<String>,
    pub is_private: bool,
}

/// A projection of one unexpanded declaration in a checked module's
/// immutable source. No resolved name, environment or reference is retained.
pub(in crate::source_check) struct OriginSyntax {
    pub written: Name,
    // In an unscoped module the only way to set this is an explicit public modifier.
    public: bool,
    command: Range<usize>,
    range: Range<usize>,
    selection: Range<usize>,
    nodes: usize,
}

pub(super) enum OriginObservations<'a> {
    None,
    Entry(&'a mut modules::OriginPrefix, &'a [Option<OriginSyntax>]),
    Dependency,
}

fn original_range(
    view: &fln_syntax::view::SourceView,
    base: usize,
    range: Range<usize>,
) -> Range<usize> {
    // A half-open endpoint follows the last included byte. Mapping a
    // normalized LF directly lands inside CRLF.
    base + view.to_original(fln_parse::BytePos(range.start)).0
        ..base + view.to_original(fln_parse::BytePos(range.end - 1)).0 + 1
}

impl OriginSyntax {
    // Check both the first observed prefix and the separately checked header.
    // check_for_ilean supplies neither a MacroM session nor artifact parsers.
    pub fn eligible(header: &modules::SourceHeader, engine: &Engine) -> bool {
        if !header.module_system || !header.prelude || !engine.imported_modules().is_empty() {
            return false;
        }
        let env = engine.environment();
        if header.imports.is_empty() {
            // check_source_files_recording uses SeedFallback for this prelude.
            return env.is_empty() && env.extensions().next().is_none();
        }
        // With only unknown imports, for_header_in_world's strict closure
        // fails and new_with_census_imports(false, ...) filters every name.
        // This selects exactly the same Init grammar as for_engine(false, []).
        // Even one census import can change that table. Exclude both journals
        // read by the grammar constructor. Other extensions (e.g. original
        // constant kinds) affect checked worlds, never the unexpanded parse.
        let census = fln_parse::reference_tokens::reference_census();
        header
            .imports
            .iter()
            .all(|name| !census.contains_module(name))
            && env.extension(&grammar::journal_name()).is_none()
            && env
                .extension(&fln_elab::deprecations::syntax_descriptor().name)
                .is_none()
    }

    pub fn unchanged(grammar: &SourceGrammar) -> bool {
        !grammar.has_declared_syntax() && !grammar.has_allocated_macro_scopes()
    }

    pub fn capture(
        entry: &Name,
        base: usize,
        command: &[u8],
        parsed: &fln_parse::ParsedSourceCommand,
    ) -> Option<Self> {
        let syntax = parsed.syntax();
        let (written, selection) = explicit_name(syntax)?;
        let body = node_args(syntax, "declaration")?.get(1)?;
        if node_args(body, "inductive").is_some()
            || node_args(body, "structure").is_some()
            || extract_declaration_doc_text(syntax).is_some()
        {
            return None;
        }
        // The origin walk starts with the module's own visibility defaults.
        // No scope command precedes this declaration in the captured prefix.
        let scope = SourceScope {
            source_module: Some(entry.clone()),
            private_module: Some(entry.clone()),
            ..Default::default()
        }
        .for_declaration(syntax)
        .ok()?;
        // supported_syntax already bounded this tree. Record the origin
        // traversal's own charge for the later, independently metered walk.
        let mut left = usize::MAX;
        let range = syntax_range(syntax, &mut left, usize::MAX).ok()??;
        let range = original_range(parsed.source_view(), base, range);
        let selection = original_range(parsed.source_view(), base, selection);
        let command = base..base.checked_add(command.len())?;
        if range.end > command.end
            || selection.start < range.start
            || selection.end > range.end
            || selection.is_empty()
        {
            return None;
        }
        Some(Self {
            written: written.clone(),
            public: scope.public_declarations,
            command,
            range,
            selection,
            nodes: usize::MAX - left,
        })
    }
}

pub(super) struct SourceOriginBudget {
    limits: DocumentSymbolLimits,
    commands_left: usize,
    syntax_left: usize,
}

impl SourceOriginBudget {
    pub fn new(limits: DocumentSymbolLimits) -> Self {
        Self {
            limits,
            commands_left: limits.max_commands,
            syntax_left: limits.max_syntax_nodes,
        }
    }
}

impl SourceModuleSession {
    /// List explicit declarations from the current checked document, excluding
    /// imports, local binders and generated helpers. Failure never returns a
    /// partial outline or an outline cached for different source bytes.
    pub fn document_symbols(
        &mut self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
    ) -> Result<Outcome<Vec<SourceDocumentSymbol>>, SourceModuleCheckError> {
        self.document_symbols_with_limits(inputs, entry, DocumentSymbolLimits::default())
    }

    pub fn document_symbols_with_limits(
        &mut self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        limits: DocumentSymbolLimits,
    ) -> Result<Outcome<Vec<SourceDocumentSymbol>>, SourceModuleCheckError> {
        if inputs.len() > limits.max_modules {
            return Err(limit("document symbol modules", limits.max_modules));
        }
        let mut bytes = 0usize;
        for input in inputs {
            bytes = bytes
                .checked_add(input.source.len())
                .filter(|n| *n <= limits.max_source_bytes)
                .ok_or_else(|| limit("document symbol source bytes", limits.max_source_bytes))?;
        }
        let checked = match self.check(inputs, entry)? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let source = inputs
            .iter()
            .find(|input| input.name == entry)
            .ok_or_else(|| SourceModuleCheckError::MissingModule {
                importer: entry.clone(),
                module: entry.clone(),
            })?
            .source;
        self.declaration_origins(
            inputs,
            entry,
            source,
            checked.checked.checked.engine.environment(),
            &mut SourceOriginBudget::new(limits),
        )
        .map(|outcome| {
            outcome
                .map_complete(|origins| origins.into_iter().map(|origin| origin.symbol).collect())
        })
    }

    /// Enumerate explicit declaration origins, docstrings, and local visibility
    /// for an already checked entry module without re-checking the entry body.
    pub fn checked_declaration_origins_with_limits(
        &mut self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        checked: &modules::SourceModuleCheck,
        limits: DocumentSymbolLimits,
    ) -> Result<Outcome<Vec<SourceCheckedDeclarationOrigin>>, SourceModuleCheckError> {
        if inputs.len() > limits.max_modules {
            return Err(limit("document symbol modules", limits.max_modules));
        }
        let mut bytes = 0usize;
        for input in inputs {
            bytes = bytes
                .checked_add(input.source.len())
                .filter(|n| *n <= limits.max_source_bytes)
                .ok_or_else(|| limit("document symbol source bytes", limits.max_source_bytes))?;
        }
        let source = inputs
            .iter()
            .find(|input| input.name == entry)
            .ok_or_else(|| SourceModuleCheckError::MissingModule {
                importer: entry.clone(),
                module: entry.clone(),
            })?
            .source;
        let exported: Option<std::collections::BTreeSet<&Name>> = checked
            .entry_exported_declarations
            .as_ref()
            .map(|names| names.iter().collect());
        self.declaration_origins(
            inputs,
            entry,
            source,
            checked.checked.engine.environment(),
            &mut SourceOriginBudget::new(limits),
        )
        .map(|outcome| {
            outcome.map_complete(|origins| {
                origins
                    .into_iter()
                    .map(|origin| {
                        let is_private = origin.is_private
                            || exported
                                .as_ref()
                                .is_some_and(|set| !set.contains(&origin.name));
                        SourceCheckedDeclarationOrigin {
                            admitted_name: origin.name,
                            display_name: origin.symbol.name,
                            range: origin.symbol.range,
                            selection_range: origin.symbol.selection_range,
                            docstring: origin.docstring,
                            is_private,
                        }
                    })
                    .collect()
            })
        })
    }

    /// Enumerate only bytes already admitted in `environment`. Navigation passes
    /// its checked command prefix; outlines pass the fully checked document.
    /// Shared counters bound the entire import closure and nested `in` commands.
    pub(super) fn declaration_origins(
        &self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        source: &[u8],
        environment: &Environment,
        budget: &mut SourceOriginBudget,
    ) -> Result<Outcome<Vec<SourceDeclarationOrigin>>, SourceModuleCheckError> {
        self.declaration_origins_with_prefix(
            inputs,
            entry,
            source,
            environment,
            budget,
            OriginObservations::None,
        )
    }

    pub(super) fn declaration_origins_with_prefix(
        &self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        source: &[u8],
        environment: &Environment,
        budget: &mut SourceOriginBudget,
        observed: OriginObservations<'_>,
    ) -> Result<Outcome<Vec<SourceDeclarationOrigin>>, SourceModuleCheckError> {
        let mut prefix_inputs = source_closure(inputs, entry, self.uses_implicit_init())?;
        let input_index = prefix_inputs
            .iter()
            .position(|input| input.name == entry)
            .ok_or_else(|| SourceModuleCheckError::MissingModule {
                importer: entry.clone(),
                module: entry.clone(),
            })?;
        let header = modules::parse_source_header(source).map_err(|error| {
            SourceModuleCheckError::Header {
                module: entry.clone(),
                error,
            }
        })?;
        // Start from the checked import world, not the final file's journal:
        // local syntax can expire and later syntax must not change an earlier
        // declaration's parse. The caller already checked these exact bytes.
        prefix_inputs[input_index].source = &source[..header.body_start.0];
        let (imports, mut observed) = match observed {
            OriginObservations::Entry(imports, rows) => (Some(imports), rows),
            OriginObservations::Dependency if header.imports.is_empty() => {
                (None, self.dependency_origins(entry, source))
            }
            _ => (None, &[][..]),
        };
        let prefix = match self.check_import_prefix(&prefix_inputs, entry, imports)? {
            Outcome::Complete(prefix) => prefix,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if !observed.is_empty() && !OriginSyntax::eligible(&header, &prefix) {
            observed = &[];
        }
        let mut grammar = SourceGrammar::for_engine(&prefix, Some(entry), header.module_system)
            .map_err(|error| source_error(entry, 0, 0, error.to_string()))?;
        let commands = grammar
            .enter(|| fln_parse::command_scope::partition(&source[header.body_start.0..]))
            .map_err(|error| SourceModuleCheckError::Header {
                module: entry.clone(),
                error: error.with_original_offset(header.body_start),
            })?;
        if commands.len() > budget.commands_left {
            return Err(limit(
                "document symbol commands",
                budget.limits.max_commands,
            ));
        }
        let structures = ImportedStructures::read(environment).map_err(|error| {
            if error == fln_elab::records::RecordError::ResourceLimit {
                // Preserve the registry's typed resource stop. Its independent
                // bounds are not the caller's syntax-node budget, and exhausting
                // them is no evidence that the checked source is invalid.
                SourceModuleCheckError::Source {
                    module: entry.clone(),
                    error: SourceCheckError::Command {
                        file: 0,
                        command: 0,
                        offset: 0,
                        error: Box::new(EngineExecutionError::Frontend(
                            DefinitionFrontendError::Elaborate(
                                fln_elab::NatDefinitionElabError::Inference(
                                    fln_elab::source::SourceInferenceError::Record(error),
                                ),
                            ),
                        )),
                    },
                }
            } else {
                SourceModuleCheckError::Extension {
                    module: entry.clone(),
                    extension: fln_elab::records::imported::export::journal_name(),
                    reason: "invalid checked structure metadata while locating declarations",
                }
            }
        })?;
        let mut scopes = super::super::scopes::Scopes::default();
        scopes.current.source_module = Some(entry.clone());
        scopes.current.private_module = header.module_system.then(|| entry.clone());
        let mut symbols: Vec<SourceDeclarationOrigin> = Vec::new();
        let mut queue: std::collections::VecDeque<_> = commands
            .into_iter()
            .map(|(start, command)| {
                SourceStep::Command(
                    (fln_parse::BytePos(header.body_start.0 + start.0), command),
                    true,
                )
            })
            .collect();
        let mut index = 0;
        while let Some(step) = queue.pop_front() {
            let (start, command) = match step {
                SourceStep::Command(command, _) => {
                    budget.commands_left =
                        budget.commands_left.checked_sub(1).ok_or_else(|| {
                            limit("document symbol commands", budget.limits.max_commands)
                        })?;
                    command
                }
                SourceStep::Scope(start, control) => {
                    observe_scope(&mut scopes, &mut grammar, control, entry, index, start.0)?;
                    continue;
                }
            };
            let base = start.0;
            let control = grammar
                .enter(|| fln_parse::command_scope::parse(command))
                .map_err(|error| SourceModuleCheckError::Header {
                    module: entry.clone(),
                    error: error.with_original_offset(start),
                })?;
            if let Some(control) = control {
                observed = &[];
                let steps = match control {
                    ScopeCommand::OpenIn {
                        names,
                        scoped,
                        body,
                    } => Some(in_steps(
                        start,
                        command,
                        if scoped {
                            ScopeCommand::OpenScoped(names)
                        } else {
                            ScopeCommand::Open(names)
                        },
                        body,
                    )),
                    ScopeCommand::SetOptionIn { name, value, body } => Some(in_steps(
                        start,
                        command,
                        ScopeCommand::SetOption { name, value },
                        body,
                    )),
                    ScopeCommand::In { head, body } => {
                        Some(in_command_steps(start, command, head, body))
                    }
                    ScopeCommand::AddDeclDoc(requested) => {
                        if let Ok(Some(resolved)) = fln_elab::source::scope::executable::resolve(
                            environment,
                            &scopes.current,
                            &requested,
                        ) && let Some(doc) = extract_add_decl_doc_text(&mut grammar, command)
                            && let Some(target) = symbols
                                .iter_mut()
                                .rev()
                                .find(|origin| origin.name == resolved)
                        {
                            target.docstring = Some(doc);
                        }
                        None
                    }
                    ScopeCommand::RecommendedSpelling(_) => None,
                    control => {
                        observe_scope(&mut scopes, &mut grammar, control, entry, index, base)?;
                        None
                    }
                };
                if let Some(steps) = steps {
                    for step in steps.into_iter().rev() {
                        queue.push_front(step);
                    }
                }
                index += 1;
                continue;
            }
            // Parsing needs the same lexical grammar, but no expansion or
            // admission is performed here. The checked pass already resolved
            // and validated these templates in their exact definition worlds.
            if grammar
                .preflight_declaration(command)
                .map_err(|error| source_error(entry, index, base, error.to_string()))?
            {
                observed = &[];
                index += 1;
                continue;
            }
            let parse_error =
                |error: fln_parse::DefinitionParseError| SourceModuleCheckError::Header {
                    module: entry.clone(),
                    error: error.with_original_offset(fln_parse::BytePos(base)),
                };
            let mut add_symbol = |syntax: &Syntax, view: &fln_syntax::view::SourceView| {
                let Some((name, selection)) = explicit_name(syntax) else {
                    return Ok(());
                };
                let scope = scopes
                    .current
                    .for_declaration(syntax)
                    .map_err(|error| source_error(entry, index, base, error.to_string()))?;
                let absolute = scope
                    .declaration_name(name)
                    .map_err(|error| source_error(entry, index, base, error.to_string()))?;
                if !environment.contains(&absolute) {
                    return Ok(());
                }
                let decl_is_private =
                    fln_elab::source::scope::SourceScope::is_private_name(&absolute)
                        || (header.module_system && !scope.exports_declaration());
                let mut origins = vec![(
                    absolute.clone(),
                    syntax,
                    selection,
                    extract_declaration_doc_text(syntax),
                    decl_is_private,
                )];
                origins.extend(
                    explicit_children(syntax, &absolute, environment, &structures, budget)?
                        .into_iter()
                        .map(|(child_name, child_syntax, child_selection)| {
                            let child_private =
                                fln_elab::source::scope::SourceScope::is_private_name(&child_name)
                                    || decl_is_private;
                            let child_doc = extract_child_doc_text(child_syntax);
                            (
                                child_name,
                                child_syntax,
                                child_selection,
                                child_doc,
                                child_private,
                            )
                        }),
                );
                for (name, syntax, selection, docstring, is_private) in origins {
                    let Some(range) = syntax_range(
                        syntax,
                        &mut budget.syntax_left,
                        budget.limits.max_syntax_nodes,
                    )?
                    else {
                        continue;
                    };
                    let range = original_range(view, base, range);
                    let selection_range = original_range(view, base, selection);
                    if range.end > source.len()
                        || selection_range.start < range.start
                        || selection_range.end > range.end
                        || selection_range.is_empty()
                    {
                        return Err(source_error(
                            entry,
                            index,
                            base,
                            "declaration origin is outside its source range".into(),
                        ));
                    }
                    symbols.push(SourceDeclarationOrigin {
                        symbol: SourceDocumentSymbol {
                            name: scope.user_name(&name),
                            range,
                            selection_range,
                        },
                        name,
                        docstring,
                        is_private,
                    });
                }
                Ok::<(), SourceModuleCheckError>(())
            };
            if let Some(members) = grammar
                .enter(|| fln_parse::command_scope::mutual::parse(command))
                .map_err(parse_error)?
            {
                // The ordinary mutual parser preserves each member's positions
                // in the normalized group's coordinate system.
                let original = fln_syntax::source::SourceText::from_utf8(command)
                    .map_err(|error| source_error(entry, index, base, error.to_string()))?;
                let view = fln_syntax::view::SourceView::of(&original);
                for member in &members {
                    add_symbol(member, &view)?;
                }
            } else if let Some(Some(row)) = observed.get(index)
                && row.command == (base..base + command.len())
                && OriginSyntax::unchanged(&grammar)
            {
                // The same immutable module and exact command span bind the
                // original bytes (including CRLF). Qualify and check visibility
                // here, in the same order as for a freshly parsed declaration.
                let mut scope = scopes.current.clone();
                scope.public_declarations = row.public;
                let name = scope
                    .declaration_name(&row.written)
                    .map_err(|error| source_error(entry, index, base, error.to_string()))?;
                if environment.contains(&name) {
                    budget.syntax_left =
                        budget.syntax_left.checked_sub(row.nodes).ok_or_else(|| {
                            limit("document symbol syntax", budget.limits.max_syntax_nodes)
                        })?;
                    #[cfg(test)]
                    tests::PROJECTED.set(tests::PROJECTED.get() + 1);
                    symbols.push(SourceDeclarationOrigin {
                        symbol: SourceDocumentSymbol {
                            name: scope.user_name(&name),
                            range: row.range.clone(),
                            selection_range: row.selection.clone(),
                        },
                        is_private: SourceScope::is_private_name(&name)
                            || !scope.exports_declaration(),
                        name,
                        docstring: None,
                    });
                }
            } else {
                let parsed = grammar
                    .enter(|| fln_parse::parse_source_command(command))
                    .map_err(parse_error)?;
                add_symbol(parsed.syntax(), parsed.source_view())?;
            }
            index += 1;
        }
        Ok(Outcome::Complete(symbols))
    }
}

/// A location pass may inspect a dependency of the requested document. Its
/// grammar must be checked against that dependency's own import closure, not
/// the document and its unrelated sibling imports. The outer admission already
/// validated this finite source graph; this walk only selects its exact subset.
pub(super) fn source_closure<'a>(
    inputs: &[SourceModuleInput<'a>],
    entry: &Name,
    implicit_init: bool,
) -> Result<Vec<SourceModuleInput<'a>>, SourceModuleCheckError> {
    let by_name: std::collections::BTreeMap<_, _> = inputs
        .iter()
        .map(|input| (input.name.clone(), *input))
        .collect();
    let mut visited = std::collections::BTreeSet::new();
    let mut pending = vec![entry.clone()];
    while let Some(module) = pending.pop() {
        if !visited.insert(module.clone()) {
            continue;
        }
        let input = by_name
            .get(&module)
            .ok_or_else(|| SourceModuleCheckError::MissingModule {
                importer: entry.clone(),
                module: module.clone(),
            })?;
        let mut header = modules::parse_source_header(input.source).map_err(|error| {
            SourceModuleCheckError::Header {
                module: module.clone(),
                error,
            }
        })?;
        if (header.module_system || implicit_init) && !header.prelude {
            header.imports.push(Name::from_components(["Init"]));
        }
        // An absent source edge can be supplied by a checked .olean context.
        // The ordinary checker below remains responsible for validating it.
        pending.extend(
            header
                .imports
                .into_iter()
                .filter(|import| by_name.contains_key(import)),
        );
    }
    Ok(inputs
        .iter()
        .filter(|input| visited.contains(input.name))
        .copied()
        .collect())
}

pub(super) fn observe_scope(
    scopes: &mut super::super::scopes::Scopes,
    grammar: &mut SourceGrammar,
    control: ScopeCommand,
    module: &Name,
    command: usize,
    offset: usize,
) -> Result<(), SourceModuleCheckError> {
    grammar.observe(&control);
    if matches!(
        control,
        ScopeCommand::Namespace(_)
            | ScopeCommand::Section(_)
            | ScopeCommand::SectionWithModifiers { .. }
            | ScopeCommand::End(_)
    ) {
        scopes
            .check_limits(&control)
            .map_err(|(resource, bound)| limit(resource, bound))?;
        scopes
            .apply(control)
            .map_err(|message| source_error(module, command, offset, message))?;
    }
    Ok(())
}

fn limit(resource: &'static str, limit: usize) -> SourceModuleCheckError {
    SourceModuleCheckError::Limit { resource, limit }
}

pub(super) fn source_error(
    module: &Name,
    command: usize,
    offset: usize,
    message: String,
) -> SourceModuleCheckError {
    SourceModuleCheckError::Source {
        module: module.clone(),
        error: SourceCheckError::Scope {
            file: 0,
            command,
            offset,
            message,
        },
    }
}

fn explicit_name(syntax: &Syntax) -> Option<(&Name, Range<usize>)> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if kind != &Name::from_components(["Lean", "Parser", "Command", "declaration"]) {
        return None;
    }
    let Syntax::Node { kind, args, .. } = args.get(1)? else {
        return None;
    };
    if ![
        "definition",
        "theorem",
        "abbrev",
        "opaque",
        "axiom",
        "inductive",
        "structure",
        "instance",
    ]
    .iter()
    .any(|leaf| kind == &Name::from_components(["Lean", "Parser", "Command", leaf]))
    {
        return None;
    }
    let id = if kind == &Name::from_components(["Lean", "Parser", "Command", "instance"]) {
        let Syntax::Node { args, .. } = args.get(3)? else {
            return None;
        };
        args.first()?
    } else {
        args.get(1)?
    };
    let Syntax::Node { kind, args, .. } = id else {
        return None;
    };
    if kind != &Name::from_components(["Lean", "Parser", "Command", "declId"]) {
        return None;
    }
    identifier(args.first()?)
}

fn identifier(syntax: &Syntax) -> Option<(&Name, Range<usize>)> {
    let Syntax::Ident { val, info, .. } = syntax else {
        return None;
    };
    let range = info.pos(true)?.0..info.end_pos(true)?.0;
    (!range.is_empty()).then_some((val, range))
}

pub(super) fn node_args<'a>(syntax: &'a Syntax, leaf: &str) -> Option<&'a [Syntax]> {
    match syntax {
        Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["Lean", "Parser", "Command", leaf]) =>
        {
            Some(args)
        }
        _ => None,
    }
}

pub(super) fn null_args(syntax: &Syntax) -> Option<&[Syntax]> {
    match syntax {
        Syntax::Node { kind, args, .. } if kind == &Name::from_components(["null"]) => Some(args),
        _ => None,
    }
}

/// Constructor and projection names are admitted children of the exact owner.
/// Only their authored identifiers receive origins: generated recursors, the
/// default `mk`, inherited projections and default overrides do not.
type ExplicitChildOrigin<'a> = (Name, &'a Syntax, Range<usize>);

fn explicit_children<'a>(
    syntax: &'a Syntax,
    owner: &Name,
    environment: &Environment,
    structures: &ImportedStructures,
    budget: &mut SourceOriginBudget,
) -> Result<Vec<ExplicitChildOrigin<'a>>, SourceModuleCheckError> {
    let mut origins = Vec::new();
    let Some(command) = node_args(syntax, "declaration").and_then(|args| args.get(1)) else {
        return Ok(origins);
    };
    let constructor = |ident: &Syntax| {
        let (name, selection) = identifier(ident)?;
        let name = owner.append_core(name);
        matches!(environment.find(&name), Some(ConstantInfo::Ctor(ctor)) if &ctor.induct == owner)
            .then_some((name, selection))
    };
    if let Some(constructors) = node_args(command, "inductive")
        .and_then(|args| args.get(4))
        .and_then(null_args)
    {
        for syntax in constructors {
            if let Some((name, selection)) = node_args(syntax, "ctor")
                .and_then(|args| args.get(3))
                .and_then(constructor)
            {
                origins.push((name, syntax, selection));
            }
        }
        return Ok(origins);
    }
    let Some(body) = node_args(command, "structure")
        .and_then(|args| args.get(4))
        .and_then(null_args)
    else {
        return Ok(origins);
    };
    let Some(structure) = structures.get(owner) else {
        return Ok(origins);
    };
    if let Some(syntax) = body
        .get(1)
        .and_then(null_args)
        .and_then(|args| args.first())
        && let Some((name, selection)) = node_args(syntax, "structCtor")
            .and_then(|args| args.get(1))
            .and_then(constructor)
    {
        origins.push((name, syntax, selection));
    }
    let Some(fields) = body
        .get(2)
        .and_then(|syntax| node_args(syntax, "structFields"))
        .and_then(|args| args.first())
        .and_then(null_args)
    else {
        return Ok(origins);
    };
    // An inherited field can be mentioned again to override its default. That
    // does not redeclare its projection, even when a copied parent gives the
    // child a physical field with the same name.
    let mut inherited = std::collections::BTreeSet::new();
    let mut visited = std::collections::BTreeSet::new();
    let mut parents: Vec<_> = structure
        .parents
        .iter()
        .map(|parent| &parent.name)
        .collect();
    while let Some(parent) = parents.pop() {
        budget.syntax_left = budget
            .syntax_left
            .checked_sub(1)
            .ok_or_else(|| limit("document symbol syntax", budget.limits.max_syntax_nodes))?;
        if !visited.insert(parent) {
            continue;
        }
        if let Some(parent) = structures.get(parent) {
            inherited.extend(parent.fields.iter().map(|field| &field.name));
            parents.extend(parent.parents.iter().map(|parent| &parent.name));
        }
    }
    for syntax in fields {
        let names = if let Some(args) = node_args(syntax, "structSimpleBinder") {
            args.get(1).map(std::slice::from_ref)
        } else {
            [
                "structExplicitBinder",
                "structImplicitBinder",
                "structInstBinder",
            ]
            .iter()
            .find_map(|leaf| node_args(syntax, leaf))
            .and_then(|args| args.get(2))
            .and_then(null_args)
        };
        for ident in names.unwrap_or_default() {
            let Some((name, selection)) = identifier(ident) else {
                continue;
            };
            if inherited.contains(name) {
                continue;
            }
            let projection = owner.append_core(name);
            if structure.fields.iter().any(|field| {
                &field.name == name && field.projection == projection && field.subobject.is_none()
            }) && environment.contains(&projection)
            {
                origins.push((projection, syntax, selection));
            }
        }
    }
    Ok(origins)
}

fn syntax_range(
    syntax: &Syntax,
    work: &mut usize,
    limit_: usize,
) -> Result<Option<Range<usize>>, SourceModuleCheckError> {
    let mut pending = vec![syntax];
    let mut start = usize::MAX;
    let mut end = 0;
    while let Some(syntax) = pending.pop() {
        *work = work
            .checked_sub(1)
            .ok_or_else(|| limit("document symbol syntax", limit_))?;
        if let Some(pos) = syntax.info().pos(true) {
            start = start.min(pos.0);
        }
        if let Some(pos) = syntax.info().end_pos(true) {
            end = end.max(pos.0);
        }
        if let Syntax::Node { args, .. } = syntax {
            pending.extend(args);
        }
    }
    Ok((start < end).then_some(start..end))
}

fn extract_doc_comment_node(node: &Syntax) -> Option<String> {
    let Syntax::Node { kind, args, .. } = node else {
        return None;
    };
    if kind == &Name::from_components(["Lean", "Parser", "Command", "docComment"]) {
        let mut raw = String::new();
        for part in args.iter().skip(1) {
            collect_syntax_atoms(part, &mut raw);
        }
        let trimmed = raw.strip_suffix("-/").unwrap_or(&raw).trim();
        return (!trimmed.is_empty()).then(|| trimmed.to_owned());
    }
    if kind == &Name::from_components(["null"]) {
        for arg in args {
            if let Some(doc) = extract_doc_comment_node(arg) {
                return Some(doc);
            }
        }
    }
    None
}

fn collect_syntax_atoms(syntax: &Syntax, out: &mut String) {
    match syntax {
        Syntax::Atom { val, .. } => out.push_str(val),
        Syntax::Node { args, .. } => {
            for arg in args {
                collect_syntax_atoms(arg, out);
            }
        }
        Syntax::Ident { .. } | Syntax::Missing => {}
    }
}

fn extract_decl_modifiers_doc(modifiers: &Syntax) -> Option<String> {
    node_args(modifiers, "declModifiers")
        .and_then(|args| args.first())
        .and_then(extract_doc_comment_node)
}

fn extract_declaration_doc_text(syntax: &Syntax) -> Option<String> {
    node_args(syntax, "declaration")
        .and_then(|args| args.first())
        .and_then(extract_decl_modifiers_doc)
}

fn extract_child_doc_text(syntax: &Syntax) -> Option<String> {
    if let Some(args) = node_args(syntax, "ctor") {
        return args
            .first()
            .and_then(extract_doc_comment_node)
            .or_else(|| args.get(2).and_then(extract_decl_modifiers_doc));
    }
    if let Some(args) = node_args(syntax, "structCtor") {
        return args.first().and_then(extract_decl_modifiers_doc);
    }
    for leaf in [
        "structSimpleBinder",
        "structExplicitBinder",
        "structImplicitBinder",
        "structInstBinder",
    ] {
        if let Some(args) = node_args(syntax, leaf) {
            return args.first().and_then(|slot| {
                extract_decl_modifiers_doc(slot).or_else(|| extract_doc_comment_node(slot))
            });
        }
    }
    None
}

fn extract_add_decl_doc_text(grammar: &mut SourceGrammar, command: &[u8]) -> Option<String> {
    let parsed = grammar
        .enter(|| fln_parse::parse_source_command(command))
        .ok()?;
    let args = node_args(parsed.syntax(), "addDocString")?;
    args.first().and_then(extract_doc_comment_node)
}

#[cfg(test)]
mod tests {
    use super::*;

    std::thread_local! {
        pub(super) static PROJECTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    fn origin_editor(retention: modules::SourceModuleCacheLimits) -> SourceModuleSession {
        let admission = crate::EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        SourceModuleSession::from_lean_imports(
            modules::imported::SourceOleanImport::empty(&KVMap::new()),
            KVMap::new(),
            SourceModuleCheckLimits::new(crate::SourceCheckLimits::new(admission)),
            retention,
        )
        .editor_session()
    }

    fn metadata(
        session: &mut SourceModuleSession,
        inputs: &[SourceModuleInput<'_>],
        limits: SourceIleanLimits,
    ) -> crate::Ilean {
        session
            .ilean(inputs, inputs.last().unwrap().name, limits)
            .unwrap()
            .into_complete()
            .unwrap()
    }

    #[test]
    fn dependency_origins_charge_only_currently_visible_syntax() {
        fn nodes(tree: &Syntax) -> usize {
            match tree {
                Syntax::Node { args, .. } => 1 + args.iter().map(nodes).sum::<usize>(),
                _ => 1,
            }
        }
        let charge = |bytes: &[u8]| nodes(fln_parse::parse_source_command(bytes).unwrap().syntax());
        let base = Name::from_components(["Base"]);
        let top = Name::from_components(["Top"]);
        let dep = SourceModuleInput {
            name: &base,
            source: b"module\r\nprelude\r\npublic axiom T : Type\r\nprivate axiom hidden : T\r\n",
        };
        let mut editor = origin_editor(Default::default());
        metadata(&mut editor, &[dep], Default::default());
        // Change only the importing module's view of the same snapshot.
        let visible = charge(b"public axiom T : Type") + charge(b"axiom item : T");
        let public = b"module\nprelude\npublic import Base\naxiom item : T\n";
        let all = b"module\nprelude\nimport all Base\naxiom item : T\n";
        for (source, syntax, projected) in [
            (public.as_slice(), visible, 2),
            (
                all.as_slice(),
                visible + charge(b"private axiom hidden : T"),
                3,
            ),
        ] {
            let inputs = [dep, SourceModuleInput { name: &top, source }];
            let mut limits = SourceIleanLimits::default();
            limits.source.max_syntax_nodes = syntax;
            limits.source.max_commands = 3;
            let mut replay = editor.editor_session();
            replay
                .check(&inputs, &top)
                .unwrap()
                .into_complete()
                .unwrap();
            let expected = metadata(&mut replay, &inputs, limits);
            PROJECTED.set(0);
            let actual = metadata(&mut editor, &inputs, limits);
            assert_eq!(PROJECTED.get(), projected);
            assert_eq!(actual, expected);
            limits.source.max_syntax_nodes -= 1;
            for session in [&mut replay, &mut editor] {
                assert!(matches!(
                    session.ilean(&inputs, &top, limits),
                    Err(SourceModuleCheckError::Limit { resource: "document symbol syntax", limit })
                        if limit == syntax - 1
                ));
                let mut both = limits;
                both.source.max_commands = 2;
                assert!(matches!(
                    session.ilean(&inputs, &top, both),
                    Err(SourceModuleCheckError::Limit {
                        resource: "document symbol commands",
                        limit: 2
                    })
                ));
            }
        }
    }

    #[test]
    fn dependency_origins_follow_only_the_successful_retained_snapshot() {
        let base = Name::from_components(["Base"]);
        let top = Name::from_components(["Top"]);
        let source = b"module\nprelude\npublic inductive T where\n | left\n | right\n@[expose] public def keep (x : T) : T := x\n";
        let dep = SourceModuleInput {
            name: &base,
            source,
        };
        let entry = SourceModuleInput {
            name: &top,
            source: b"module\nprelude\npublic import Base\n@[expose] public def copy (x : T) : T := keep x\n",
        };
        let read = |session: &mut SourceModuleSession, inputs: &[SourceModuleInput<'_>]| {
            metadata(session, inputs, Default::default())
        };
        let mut editor = origin_editor(Default::default());
        let tiny = SourceIleanLimits {
            max_references: 1,
            ..Default::default()
        };
        assert!(matches!(
            editor.ilean(&[dep], &base, tiny),
            Err(SourceModuleCheckError::Limit {
                resource: "ilean references",
                limit: 1
            })
        ));
        assert!(editor.dependency_origins(&base, source).is_empty());
        editor.clear();
        read(&mut editor, &[dep]);
        assert!(matches!(
            editor.dependency_origins(&base, source),
            [None, Some(_)]
        ));
        let expected = read(&mut editor.editor_session(), &[dep, entry]);
        PROJECTED.set(0);
        assert_eq!(read(&mut editor, &[dep, entry]), expected);
        assert_eq!(PROJECTED.get(), 2);
        // Same module, command spans and semantics, different source bytes.
        let renamed = std::str::from_utf8(source)
            .unwrap()
            .replace("(x : T) : T := x", "(y : T) : T := y");
        let changed = SourceModuleInput {
            name: &base,
            source: renamed.as_bytes(),
        };
        assert_eq!(source.len(), changed.source.len());
        assert!(editor.dependency_origins(&base, changed.source).is_empty());
        PROJECTED.set(0);
        assert_eq!(read(&mut editor, &[changed, entry]), expected);
        assert_eq!(PROJECTED.get(), 1);
        assert!(editor.dependency_origins(&base, source).is_empty());
        read(&mut editor, &[dep]);
        assert!(!editor.dependency_origins(&base, source).is_empty());
        editor.clear();
        assert!(editor.dependency_origins(&base, source).is_empty());
        let mut small = origin_editor(modules::SourceModuleCacheLimits {
            max_source_bytes: source.len() - 1,
            ..Default::default()
        });
        read(&mut small, &[dep]);
        assert!(small.dependency_origins(&base, source).is_empty());
    }

    #[test]
    fn origin_projection_stops_at_scope_changes_and_never_crosses_entries() {
        let base = Name::from_components(["Base"]);
        let top = Name::from_components(["Top"]);
        let inputs = [
            SourceModuleInput {
                name: &base,
                source: b"module\nprelude\npublic axiom P : Prop\nprivate axiom hidden : P\nnamespace N\npublic theorem checked : P := hidden\nend N\n",
            },
            SourceModuleInput {
                name: &top,
                source: b"module\nprelude\npublic import Base\npublic axiom another : P\n",
            },
        ];
        let admission = crate::EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let mut session = SourceModuleSession::from_lean_imports(
            modules::imported::SourceOleanImport::empty(&KVMap::new()),
            KVMap::new(),
            SourceModuleCheckLimits::new(crate::SourceCheckLimits::new(admission)),
            modules::SourceModuleCacheLimits::default(),
        )
        .editor_session();
        let mut read = |entry: &Name, count, expected| {
            PROJECTED.set(0);
            let data = session
                .ilean(&inputs[..count], entry, Default::default())
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(PROJECTED.get(), expected);
            data
        };
        let cold = read(&base, 1, 2);
        assert!(cold.decls.contains_key("_private.Base.0.hidden"));
        assert!(cold.decls.contains_key("N.checked"));
        assert_eq!(cold, read(&base, 1, 0));
        let imported = read(&top, 2, 1);
        assert!(imported.decls.contains_key("another"));
        assert!(!imported.decls.contains_key("P"));
        assert_eq!(imported, read(&top, 2, 0));
    }

    #[test]
    fn origin_projection_excludes_census_imports_and_grammar_journals() {
        let empty = Engine::builder().build_empty();
        let header = modules::parse_source_header(b"module\nprelude\nimport LocalDep\n").unwrap();
        assert!(OriginSyntax::eligible(&header, &empty));
        for source in [
            b"module\nprelude\nimport Init.Prelude\n".as_slice(),
            b"module\nprelude\nimport LocalDep\nimport Init.Prelude\n",
        ] {
            let header = modules::parse_source_header(source).unwrap();
            assert!(!OriginSyntax::eligible(&header, &empty));
        }

        // Even a local-only usage marker must send us through ordinary replay.
        let mut native = empty.clone();
        native.environment = grammar::publish_module(
            empty.environment(),
            &Default::default(),
            &Default::default(),
            true,
            true,
        )
        .unwrap();
        assert!(!OriginSyntax::eligible(&header, &native));
        let mut deprecated = empty.clone();
        deprecated.environment = fln_elab::deprecations::register_syntax(
            empty.environment(),
            &[fln_elab::deprecations::SyntaxDeprecation {
                kind: Name::from_components(["LocalDep", "old"]),
                text: None,
                since: None,
            }],
        )
        .unwrap();
        assert!(!OriginSyntax::eligible(&header, &deprecated));
    }
}
