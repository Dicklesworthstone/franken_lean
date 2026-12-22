//! Native `.ilean` metadata from checked source and actual identifier resolution.
//! Original source bytes own positions; imported checked entries own module names.
use super::symbols::{OriginObservations, SourceOriginBudget, node_args, null_args, source_error};
use super::*;
use crate::{Ilean, IleanDeclInfo, IleanImport, IleanLocation, IleanRefIdent, IleanRefInfo};
use fln_elab::source::inspect::SourceReference;
use fln_parse::command_scope::ScopeCommand;
use fln_syntax::tree::Syntax;
use std::collections::BTreeMap;
use std::ops::Range;

// Preserve all three outcomes through the independent metadata passes.
macro_rules! complete {
    ($value:expr) => {
        match $value {
            Outcome::Complete(value) => value,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
    };
}

/// Independent metadata bounds in addition to the session's checking budget.
#[derive(Debug, Clone, Copy)]
pub struct SourceIleanLimits {
    pub source: DocumentSymbolLimits,
    pub max_references: usize,
    pub max_imported_declarations: usize,
    /// Aggregate rendered names, including repeated parent declaration strings.
    pub max_name_bytes: usize,
}

impl Default for SourceIleanLimits {
    fn default() -> Self {
        Self {
            source: DocumentSymbolLimits::default(),
            max_references: 100_000,
            max_imported_declarations: 1_000_000,
            max_name_bytes: 16 * 1024 * 1024,
        }
    }
}

enum Shape {
    Ordinary,
    Axiom,
    Inductive(Option<usize>),
    Record(Option<Vec<RecordChild>>),
}

enum RecordChild {
    Constructor,
    Field(Name),
}

type Resolution = Result<Outcome<Vec<SourceReference>>, SourceModuleCheckError>;
type Resolver<'a> = dyn FnMut(usize) -> Resolution + 'a;
type Observation = Result<Outcome<()>, SourceModuleCheckError>;
type Visitor<'a> =
    dyn FnMut(usize, Shape, &fln_parse::ParsedSourceCommand, &mut Resolver<'_>) -> Observation + 'a;

/// Only successful observations can replace the streaming pass. Keep neither
/// syntax trees nor engines, and never hold an error from speculative work.
struct PrefixBuffer {
    rows: Vec<(usize, Shape, Vec<SourceReference>)>,
    origins: Vec<Option<OriginSyntax>>,
    references_left: usize,
    bytes_left: usize,
}

impl PrefixBuffer {
    fn charge_name(&mut self, name: &Name) -> Option<()> {
        // Charge each occurrence even when the underlying name shares a
        // prefix. Allow for the Arc header and node plus the component text.
        let mut part = name.clone();
        while !part.is_anonymous() {
            self.bytes_left = self.bytes_left.checked_sub(64)?;
            if let fln_core::name::LeafView::Str(text) = part.leaf_view() {
                self.bytes_left = self.bytes_left.checked_sub(text.len())?;
            }
            part = part.parent();
        }
        Some(())
    }

    fn save_origin(&mut self, origin: Option<OriginSyntax>) -> Option<()> {
        if let Some(origin) = &origin {
            self.charge_name(&origin.written)?;
        }
        self.bytes_left = self.bytes_left.checked_sub(4 * size_of_val(&origin))?;
        self.origins.try_reserve(1).ok()?;
        self.origins.push(origin);
        Some(())
    }

    fn save(&mut self, index: usize, shape: Shape, resolve: &mut Resolver<'_>) -> Option<()> {
        let children = match &shape {
            Shape::Ordinary | Shape::Axiom => 0,
            Shape::Inductive(count) => (*count)?,
            Shape::Record(fields) => {
                let fields = fields.as_ref()?;
                for child in fields {
                    if let RecordChild::Field(name) = child {
                        self.charge_name(name)?;
                    }
                }
                fields.len()
            }
        };
        self.references_left = self.references_left.checked_sub(children)?;
        let references = resolve(self.references_left).ok()?.into_complete().ok()?;
        self.references_left = self.references_left.checked_sub(references.len() + 1)?;
        for reference in &references {
            self.charge_name(&reference.name)?;
        }
        self.bytes_left = self
            .bytes_left
            .checked_sub(references.capacity() * size_of::<SourceReference>())?;
        if let Shape::Record(Some(fields)) = &shape {
            self.bytes_left = self
                .bytes_left
                .checked_sub(fields.capacity() * size_of::<RecordChild>())?;
        }
        let row = (index, shape, references);
        // The outer vector grows geometrically, starting at four slots.
        self.bytes_left = self.bytes_left.checked_sub(4 * size_of_val(&row))?;
        self.rows.try_reserve(1).ok()?;
        self.rows.push(row);
        Some(())
    }
}

impl SourceModuleSession {
    /// Produce the pin's editor metadata for a successfully checked source module.
    /// This is an explicit, bounded native declaration path. Unsupported reference
    /// forms are capability failures, never successful artifacts with missing refs.
    /// Use `from_lean_imports` for the ordinary Lean frontend's implicit Init policy.
    pub fn ilean(
        &mut self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        limits: SourceIleanLimits,
    ) -> Result<Outcome<Ilean>, SourceModuleCheckError> {
        self.observing_metadata(|view| view.collect_ilean(inputs, entry, limits))
    }

    fn collect_ilean(
        &mut self,
        inputs: &[SourceModuleInput<'_>],
        entry: &Name,
        limits: SourceIleanLimits,
    ) -> Result<Outcome<Ilean>, SourceModuleCheckError> {
        if inputs.len() > limits.source.max_modules {
            return Err(limit("ilean modules", limits.source.max_modules));
        }
        let mut bytes = 0usize;
        for input in inputs {
            bytes = bytes
                .checked_add(input.source.len())
                .filter(|bytes| *bytes <= limits.source.max_source_bytes)
                .ok_or_else(|| limit("ilean source bytes", limits.source.max_source_bytes))?;
        }
        let source_index = inputs
            .iter()
            .position(|input| input.name == entry)
            .ok_or_else(|| SourceModuleCheckError::MissingModule {
                importer: entry.clone(),
                module: entry.clone(),
            })?;
        let source = inputs[source_index].source;
        let text = std::str::from_utf8(source)
            .map_err(|error| source_error(entry, 0, 0, error.to_string()))?;
        let header = modules::parse_source_header(source).map_err(|error| {
            SourceModuleCheckError::Header {
                module: entry.clone(),
                error,
            }
        })?;
        let body = &source[header.body_start.0..];
        // Defer partitioning until the checker reaches a real entry command.
        // A warm hit first needs it after collecting the checked origins.
        let commands = std::cell::LazyCell::new(|| fln_parse::command_scope::partition(body));
        let kernel_budget = self.inspection_kernel_budget();
        let visit = |index: usize,
                     prefix: crate::source_check::CommandPrefix<'_>,
                     syntax_left: &mut usize,
                     visitor: &mut Visitor<'_>| {
            let command = prefix.command;
            let base = header.body_start.0 + prefix.start.0;
            if commands.as_ref().ok().and_then(|rows| rows.get(index))
                != Some(&(prefix.start, command))
            {
                return Err(unsupported(entry, index, base, ".ilean command partition"));
            }
            if let Some(control) = prefix
                .grammar
                .enter(|| fln_parse::command_scope::parse(command))
                .map_err(|error| SourceModuleCheckError::Header {
                    module: entry.clone(),
                    error,
                })?
            {
                if matches!(
                    control,
                    ScopeCommand::Namespace(_)
                        | ScopeCommand::Section(_)
                        | ScopeCommand::SectionWithModifiers { .. }
                        | ScopeCommand::End(_)
                        | ScopeCommand::Open(_)
                        | ScopeCommand::OpenScoped(_)
                        | ScopeCommand::Universe(_)
                        | ScopeCommand::Trivia
                ) {
                    return Ok(Outcome::Complete(()));
                }
                return Err(unsupported(
                    entry,
                    index,
                    base,
                    ".ilean references for this source scope command",
                ));
            }
            let parsed = prefix
                .grammar
                .enter(|| fln_parse::parse_source_command(command))
                .map_err(|error| SourceModuleCheckError::Header {
                    module: entry.clone(),
                    error,
                })?;
            let mut pattern_heads = Vec::new();
            if parsed.kind() != crate::SourceCommandKind::Definition
                || !supported_syntax(
                    parsed.syntax(),
                    syntax_left,
                    limits.source.max_syntax_nodes,
                    &mut pattern_heads,
                )?
            {
                return Err(unsupported(
                    entry,
                    index,
                    base,
                    ".ilean references for this declaration or term syntax",
                ));
            }
            let body = node_args(parsed.syntax(), "declaration").and_then(|args| args.get(1));
            let record = body.and_then(|body| node_args(body, "structure"));
            let shape = if let Some(record) = record {
                Shape::Record(record_children(record))
            } else if let Some(args) = body.and_then(|body| node_args(body, "inductive")) {
                Shape::Inductive(constructor_count(args))
            } else if matches!(parsed.syntax(), Syntax::Node { args, .. }
                if args.get(1).and_then(Syntax::kind)
                    == Some(&Name::from_components(["Lean", "Parser", "Command", "axiom"])))
            {
                Shape::Axiom
            } else {
                Shape::Ordinary
            };
            visitor(index, shape, &parsed, &mut |references_left| {
                resolve_references(
                    entry,
                    (index, base),
                    &prefix,
                    &parsed,
                    &pattern_heads,
                    kernel_budget,
                    references_left,
                )
            })
        };
        // A miss can supply the same live command worlds as a later replay.
        // This cap controls retention only. Never turn a failed observation
        // into a check result, or let it mask a later admission failure.
        let mut buffer = PrefixBuffer {
            rows: Vec::new(),
            origins: Vec::new(),
            references_left: limits.max_references,
            bytes_left: 4 * 1024 * 1024,
        };
        let mut syntax_left = limits.source.max_syntax_nodes;
        let mut seen = 0;
        let mut capture = true;
        let (checked, mut imports) =
            complete!(self.check_for_ilean(inputs, entry, &mut |prefix| {
                if capture
                    && commands
                        .as_ref()
                        .is_ok_and(|rows| rows.len() <= limits.source.max_commands)
                {
                    // A scope command never reaches the visitor, leaving a gap
                    // that ends this prefix. Stop before possible grammar effects
                    // too, including definitions of parser choices.
                    let command = prefix.command;
                    let base = header.body_start.0 + prefix.start.0;
                    let project = buffer.origins.len() == seen
                        && (seen != 0 || OriginSyntax::eligible(&header, prefix.engine))
                        && !super::super::grammar::may_declare(command)
                        && OriginSyntax::unchanged(prefix.grammar);
                    let observed = visit(
                        seen,
                        prefix,
                        &mut syntax_left,
                        &mut |index, shape, parsed, resolve| {
                            capture = buffer.save(index, shape, resolve).is_some();
                            if capture && project {
                                let origin = OriginSyntax::capture(entry, base, command, parsed);
                                capture = buffer.save_origin(origin).is_some();
                            }
                            Ok(Outcome::Complete(()))
                        },
                    );
                    capture &= matches!(observed, Ok(Outcome::Complete(())));
                    seen += 1;
                }
            })?);
        let mut names = NameBudget::new(entry, limits.max_name_bytes);
        let mut result = Ilean {
            version: crate::ILEAN_VERSION,
            module: names.render(entry)?,
            direct_imports: header
                .import_specs
                .iter()
                .map(|import| {
                    Ok(IleanImport {
                        module: names.render(&import.module)?,
                        is_private: header.module_system && import.public_at.is_none(),
                        is_all: import.all_at.is_some(),
                        is_meta: import.meta_at.is_some(),
                    })
                })
                .collect::<Result<_, SourceModuleCheckError>>()?,
            references: BTreeMap::new(),
            decls: BTreeMap::new(),
        };
        // The module checker runs no commands for a header-only file. The
        // standalone partitioner would synthesize one empty trivia command,
        // for which there can never be a prefix observation. The imports
        // above still come from a successfully checked complete closure.
        if header.body_start.0 == source.len() {
            return Ok(Outcome::Complete(result));
        }
        let environment = checked.checked.checked.engine.environment();
        let mut origin_budget = SourceOriginBudget::new(limits.source);
        let mut owners = self.imported_declaration_owners(limits.max_imported_declarations)?;
        let mut positions = Positions::new(text, limits.source.max_source_bytes.saturating_mul(4));
        let mut own_origins = Vec::new();
        for module in &checked.checked.module_order {
            let Some(input) = inputs.iter().find(|input| input.name == module) else {
                continue;
            };
            let origins = complete!(self.declaration_origins_with_prefix(
                inputs,
                module,
                input.source,
                environment,
                &mut origin_budget,
                if module == entry {
                    OriginObservations::Entry(
                        &mut imports,
                        if capture { &buffer.origins } else { &[] },
                    )
                } else {
                    OriginObservations::Dependency
                },
            )?);
            for origin in &origins {
                owners.insert(origin.name.clone(), module.clone());
                // An implicit record constructor has an owner but no written
                // definition site. Use the checked inductive, never a suffix
                // guessed from a use of a dotted identifier.
                if let Some(fln_env::constants::ConstantInfo::Induct(info)) =
                    environment.find(&origin.name)
                    && let [ctor] = info.ctors.as_slice()
                {
                    owners.insert(ctor.clone(), module.clone());
                }
            }
            if module == entry {
                own_origins = origins;
            }
        }
        let commands = commands
            .as_ref()
            .map_err(|error| SourceModuleCheckError::Header {
                module: entry.clone(),
                error: error.clone(),
            })?;
        if commands.len() > limits.source.max_commands {
            return Err(limit("ilean commands", limits.source.max_commands));
        }
        let mut references_left = limits.max_references;
        own_origins.sort_by_key(|origin| origin.symbol.selection_range.start);
        // Both paths validate admitted families, charge budgets, look up
        // owners and render positions in the original diagnostic order.
        let mut collect = |index: usize, shape: Shape, resolve: &mut Resolver<'_>| {
            let (start, command) = commands[index];
            let base = header.body_start.0 + start.0;
            let first = own_origins.partition_point(|o| o.symbol.selection_range.start < base);
            let mut origins = own_origins[first..]
                .iter()
                .take_while(|o| o.symbol.selection_range.start < base + command.len())
                .filter(|o| o.symbol.selection_range.end <= base + command.len());
            let Some(origin) = origins.next() else {
                return Err(unsupported(
                    entry,
                    index,
                    base,
                    ".ilean references for anonymous or generated declarations",
                ));
            };
            let parent = names.render(&origin.name)?;
            let family = matches!(shape, Shape::Record(_) | Shape::Inductive(_));
            let is_axiom = matches!(shape, Shape::Axiom);
            if family {
                let unsupported_shape = || {
                    unsupported(
                        entry,
                        index,
                        base,
                        ".ilean references for inductive or record signatures, fields or generated declarations",
                    )
                };
                let Some(fln_env::constants::ConstantInfo::Induct(info)) =
                    environment.find(&origin.name)
                else {
                    return Err(unsupported_shape());
                };
                let fields;
                let children = match shape {
                    Shape::Record(Some(record)) => {
                        let [ctor] = info.ctors.as_slice() else {
                            return Err(unsupported_shape());
                        };
                        fields = record
                            .into_iter()
                            .map(|child| match child {
                                RecordChild::Constructor => ctor.clone(),
                                RecordChild::Field(name) => origin.name.append_core(&name),
                            })
                            .collect::<Vec<_>>();
                        &fields
                    }
                    Shape::Inductive(Some(count)) if count == info.ctors.len() => &info.ctors,
                    _ => return Err(unsupported_shape()),
                };
                references_left = references_left
                    .checked_sub(children.len())
                    .ok_or_else(|| limit("ilean references", limits.max_references))?;
                // The pin's addTermInfoViews registers the type and every named
                // constructor or field under withDeclName(type). Only the type
                // contributes a parent declaration range.
                let mut binders = std::iter::once(origin).chain(origins);
                for expected in std::iter::once(&origin.name).chain(children) {
                    let binder = binders
                        .next()
                        .filter(|binder| &binder.name == expected)
                        .ok_or_else(unsupported_shape)?;
                    let definition = location(
                        &mut positions,
                        binder.symbol.selection_range.clone(),
                        Some(names.copy(&parent)?),
                        entry,
                    )?;
                    result.references.insert(
                        IleanRefIdent::Const {
                            module: names.copy(&result.module)?,
                            name: names.render(expected)?,
                        },
                        IleanRefInfo {
                            definition: Some(definition),
                            usages: Vec::new(),
                        },
                    );
                }
            }
            let references = complete!(resolve(references_left)?);
            references_left = references_left
                .checked_sub(references.len() + 1)
                .ok_or_else(|| limit("ilean references", limits.max_references))?;
            if !family {
                let definition = location(
                    &mut positions,
                    origin.symbol.selection_range.clone(),
                    is_axiom.then(|| names.copy(&parent)).transpose()?,
                    entry,
                )?;
                result.references.insert(
                    IleanRefIdent::Const {
                        module: names.copy(&result.module)?,
                        name: names.copy(&parent)?,
                    },
                    IleanRefInfo {
                        definition: Some(definition),
                        usages: Vec::new(),
                    },
                );
            }
            if family || is_axiom || !references.is_empty() {
                result.decls.insert(
                    names.copy(&parent)?,
                    declaration_range(&mut positions, &origin.symbol, entry)?,
                );
            }
            for reference in references {
                let owner = if let Some(owner) = owners.get(&reference.name) {
                    owner.clone()
                } else {
                    return Err(unsupported(
                        entry,
                        index,
                        base,
                        ".ilean ownership for seed constants or generated source declarations",
                    ));
                };
                let usage = location(
                    &mut positions,
                    reference.range,
                    Some(names.copy(&parent)?),
                    entry,
                )?;
                result
                    .references
                    .entry(IleanRefIdent::Const {
                        module: names.render(&owner)?,
                        name: names.render(&reference.name)?,
                    })
                    .or_insert_with(|| IleanRefInfo {
                        definition: None,
                        usages: Vec::new(),
                    })
                    .usages
                    .push(usage);
            }
            Ok(Outcome::Complete(()))
        };
        if capture && seen == commands.len() && seen != 0 {
            // A scope or grammar barrier leaves a short vector. Families
            // have a full observation but require a fresh parse for children.
            let retain = header.imports.is_empty()
                && buffer.origins.len() == seen
                && buffer.origins.iter().any(Option::is_some)
                && buffer
                    .rows
                    .iter()
                    .zip(&buffer.origins)
                    .all(|((_, shape, _), row)| {
                        row.is_some() || matches!(shape, Shape::Inductive(_) | Shape::Record(_))
                    });
            for (index, shape, mut references) in buffer.rows {
                complete!(collect(index, shape, &mut |_| {
                    Ok(Outcome::Complete(std::mem::take(&mut references)))
                })?);
            }
            if retain {
                self.retain_ilean_origins(entry, source, buffer.origins);
            }
        } else {
            // An entry hit has only a final environment. Also stream when
            // the speculative pass stopped or could not retain every row.
            drop(buffer);
            syntax_left = limits.source.max_syntax_nodes;
            let mut observed = Ok(Outcome::Complete(()));
            let mut index = 0;
            complete!(self.check_observing(
                inputs,
                entry,
                None,
                Some(&mut |prefix| {
                    if matches!(observed, Ok(Outcome::Complete(()))) {
                        observed = visit(
                            index,
                            prefix,
                            &mut syntax_left,
                            &mut |index, shape, _, resolve| collect(index, shape, resolve),
                        );
                        index += 1;
                    }
                }),
            )?);
            complete!(observed?);
            if index != commands.len() {
                return Err(unsupported(
                    entry,
                    index,
                    source.len(),
                    ".ilean incomplete command observations",
                ));
            }
        }
        Ok(Outcome::Complete(result))
    }
}

fn resolve_references(
    entry: &Name,
    (index, base): (usize, usize),
    prefix: &crate::source_check::CommandPrefix<'_>,
    parsed: &fln_parse::ParsedSourceCommand,
    pattern_heads: &[Range<usize>],
    kernel_budget: Budget,
    references_left: usize,
) -> Resolution {
    let syntax = parsed.syntax();
    let mut scope = prefix
        .scopes
        .current
        .for_declaration(syntax)
        .map_err(|error| source_error(entry, index, base, error.to_string()))?;
    let private_scope = scope.clone();
    let private_environment = prefix.engine.environment();
    let environment = if scope.exports_declaration() {
        scope.instance_scopes = prefix.scopes.public_scope().instance_scopes;
        let public = prefix.public.ok_or_else(|| {
            source_error(
                entry,
                index,
                base,
                "missing checked public environment".into(),
            )
        })?;
        scope.computability = Some(public.public_computability_provider(prefix.engine));
        public.environment()
    } else {
        private_environment
    };
    let record = node_args(syntax, "declaration")
        .and_then(|args| args.get(1))
        .and_then(|body| node_args(body, "structure"));
    let needs_worlds = scope.exports_declaration()
        && (record.is_some()
            || fln_elab::source::is_theorem(syntax)
            || fln_elab::source::is_instance(syntax)
            || (!scope.expose_definitions && fln_elab::source::is_definition_body(syntax)));
    let collected = if needs_worlds {
        fln_elab::source::inspect::public_declaration_references(
            syntax,
            &fln_elab::source::TheoremWorlds {
                public: environment,
                private: private_environment,
                public_scope: &scope,
                private_scope: &private_scope,
            },
            kernel_budget,
            references_left,
        )
    } else {
        fln_elab::source::inspect::declaration_references(
            syntax,
            environment,
            kernel_budget,
            &scope,
            references_left,
        )
    };
    let collected = source_records::elaboration_outcome(collected).map_err(|error| {
        SourceModuleCheckError::Source {
            module: entry.clone(),
            error: SourceCheckError::Command {
                file: 0,
                command: index,
                offset: base,
                error: Box::new(error),
            },
        }
    })?;
    let Some(mut references) = complete!(collected) else {
        return Err(unsupported(
            entry,
            index,
            base,
            ".ilean references for field notation or recursive local references",
        ));
    };
    references.sort_by_key(|reference| (reference.range.start, reference.range.end));
    references.dedup_by(|right, left| right.name == left.name && right.range == left.range);
    // A matrix rewrite may consume a pattern before the regular match
    // elaborator sees it. Never publish an incomplete reference map.
    for head in pattern_heads {
        if references
            .binary_search_by_key(&(head.start, head.end), |r| (r.range.start, r.range.end))
            .is_err()
        {
            return Err(unsupported(
                entry,
                index,
                base,
                ".ilean references for unresolved pattern heads",
            ));
        }
    }
    let view = parsed.source_view();
    for reference in &mut references {
        reference.range = base
            + view
                .to_original(fln_parse::BytePos(reference.range.start))
                .0
            ..base
                + view
                    .to_original(fln_parse::BytePos(reference.range.end - 1))
                    .0
                + 1;
    }
    Ok(Outcome::Complete(references))
}

fn declaration_range(
    positions: &mut Positions<'_>,
    symbol: &SourceDocumentSymbol,
    entry: &Name,
) -> Result<IleanDeclInfo, SourceModuleCheckError> {
    let range = location(positions, symbol.range.clone(), None, entry)?;
    let selection = location(positions, symbol.selection_range.clone(), None, entry)?;
    Ok(IleanDeclInfo {
        range_start_line: range.start_line,
        range_start_character: range.start_character,
        range_end_line: range.end_line,
        range_end_character: range.end_character,
        selection_start_line: selection.start_line,
        selection_start_character: selection.start_character,
        selection_end_line: selection.end_line,
        selection_end_character: selection.end_character,
    })
}

fn empty(syntax: &Syntax) -> bool {
    null_args(syntax).is_some_and(<[Syntax]>::is_empty)
}

/// Only explicit names produce definition ranges. Each must also match the
/// corresponding checked constructor or projection origin, in source order.
/// Inheritance and default values can introduce additional generated owners.
fn record_children(args: &[Syntax]) -> Option<Vec<RecordChild>> {
    let [keyword, id, _, parents, body, deriving] = args else {
        return None;
    };
    if node_args(keyword, "structureTk").is_none()
        || !matches!(node_args(id, "declId")?, [_, levels] if empty(levels))
        || !empty(parents)
        || !matches!(node_args(deriving, "optDeriving")?, [clause] if empty(clause))
    {
        return None;
    }
    let mut children = Vec::new();
    let [_, explicit, fields] = null_args(body)? else {
        return None;
    };
    if !empty(explicit) {
        let [named] = null_args(explicit)? else {
            return None;
        };
        node_args(named, "structCtor")?;
        children.push(RecordChild::Constructor);
    }
    let [binders] = node_args(fields, "structFields")? else {
        return None;
    };
    for binder in null_args(binders)? {
        let [_, Syntax::Ident { val, .. }, _, default] = node_args(binder, "structSimpleBinder")?
        else {
            return None;
        };
        if !empty(default) {
            return None;
        }
        children.push(RecordChild::Field(val.clone()));
    }
    Some(children)
}

/// Only the ordinary single-family telescope is replayed. Generated declarations
/// from computed fields and deriving require their own reference observations.
fn constructor_count(args: &[Syntax]) -> Option<usize> {
    // Lean v4.36.0 `Command.inductive` carries 8 slots (slot 7 = optional `monotonicityBy`).
    let [_, id, _, _, constructors, fields, deriving, trailing] = args else {
        return None;
    };
    if !matches!(node_args(id, "declId")?, [_, levels] if empty(levels))
        || !empty(fields)
        || !matches!(node_args(deriving, "optDeriving"), Some([clause]) if empty(clause))
        || !empty(trailing)
    {
        return None;
    }
    Some(null_args(constructors)?.len())
}

fn limit(resource: &'static str, limit: usize) -> SourceModuleCheckError {
    SourceModuleCheckError::Limit { resource, limit }
}

struct NameBudget {
    module: Name,
    left: usize,
    limit: usize,
}

impl NameBudget {
    fn new(module: &Name, limit: usize) -> Self {
        Self {
            module: module.clone(),
            left: limit,
            limit,
        }
    }

    fn render(&mut self, name: &Name) -> Result<String, SourceModuleCheckError> {
        use fln_core::name::identifier::{NameRenderError, to_identifier_string};
        let text = to_identifier_string(name, self.left).map_err(|error| match error {
            NameRenderError::ByteBudgetExceeded { .. } => limit("ilean name bytes", self.limit),
            NameRenderError::OverflowedComponent => unsupported(
                &self.module,
                0,
                0,
                ".ilean names with overflowed numeric components",
            ),
        })?;
        self.left -= text.len();
        Ok(text)
    }

    fn copy(&mut self, text: &str) -> Result<String, SourceModuleCheckError> {
        self.left = self
            .left
            .checked_sub(text.len())
            .ok_or_else(|| limit("ilean name bytes", self.limit))?;
        Ok(text.to_owned())
    }
}

fn unsupported(
    module: &Name,
    command: usize,
    offset: usize,
    feature: &'static str,
) -> SourceModuleCheckError {
    SourceModuleCheckError::Source {
        module: module.clone(),
        error: SourceCheckError::Command {
            file: 0,
            command,
            offset,
            error: Box::new(EngineExecutionError::NotImplemented { feature }),
        },
    }
}

struct Positions<'a> {
    text: &'a str,
    lines: Vec<usize>,
    known: BTreeMap<usize, (u64, u64)>,
    left: usize,
    limit: usize,
}

impl<'a> Positions<'a> {
    fn new(text: &'a str, limit: usize) -> Self {
        let lines = std::iter::once(0)
            .chain(
                text.bytes()
                    .enumerate()
                    .filter_map(|(at, byte)| (byte == b'\n').then_some(at + 1)),
            )
            .collect();
        Self {
            text,
            lines,
            known: BTreeMap::new(),
            left: limit,
            limit,
        }
    }

    fn at(&mut self, offset: usize) -> Result<(u64, u64), SourceModuleCheckError> {
        if let Some(position) = self.known.get(&offset) {
            return Ok(*position);
        }
        let line = self.lines.partition_point(|start| *start <= offset) - 1;
        let start = self.lines[line];
        let (from, column) = self
            .known
            .range(start..=offset)
            .next_back()
            .map_or((start, 0), |(at, (_, column))| (*at, *column));
        self.left = self
            .left
            .checked_sub(offset - from)
            .ok_or_else(|| limit("ilean position bytes", self.limit))?;
        let position = (
            line as u64,
            column + self.text[from..offset].encode_utf16().count() as u64,
        );
        self.known.insert(offset, position);
        Ok(position)
    }
}

fn location(
    positions: &mut Positions<'_>,
    range: Range<usize>,
    parent_decl: Option<String>,
    module: &Name,
) -> Result<IleanLocation, SourceModuleCheckError> {
    let text = positions.text;
    if range.start > range.end
        || range.end > text.len()
        || !text.is_char_boundary(range.start)
        || !text.is_char_boundary(range.end)
    {
        return Err(source_error(
            module,
            0,
            range.start,
            "invalid original source reference range".into(),
        ));
    }
    let (start_line, start_character) = positions.at(range.start)?;
    let (end_line, end_character) = positions.at(range.end)?;
    Ok(IleanLocation {
        start_line,
        start_character,
        end_line,
        end_character,
        parent_decl,
    })
}

/// Accept one written constructor with only binder or wildcard fields.
/// Resolution is checked separately against the elaborator's observations.
fn flat_pattern_head(args: &[Syntax]) -> Option<&Syntax> {
    let [_, rows, _, _] = args else { return None };
    let [row] = null_args(rows)? else { return None };
    let [pattern] = null_args(row)? else {
        return None;
    };
    let term = |leaf| Name::from_components(["Lean", "Parser", "Term", leaf]);
    let head = match pattern {
        Syntax::Node { kind, args, .. } if kind == &term("app") => {
            let [head, fields] = args.as_slice() else {
                return None;
            };
            if !null_args(fields)?.iter().all(|field| {
                matches!(field, Syntax::Ident { .. }) || field.kind() == Some(&term("hole"))
            }) {
                return None;
            }
            head
        }
        _ => pattern,
    };
    (matches!(head, Syntax::Ident { .. }) || head.kind() == Some(&term("dotIdent"))).then_some(head)
}

// These forms resolve their original global identifiers through the term
// collector or grind's explicit global-parameter observations. Other tactic-selected lemmas,
// unsupported tactic controls, record fields, nested declarations and user
// macros need their own source observations before they can join this artifact.
fn supported_syntax(
    syntax: &Syntax,
    left: &mut usize,
    limit_: usize,
    pattern_heads: &mut Vec<Range<usize>>,
) -> Result<bool, SourceModuleCheckError> {
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        *left = left
            .checked_sub(1)
            .ok_or_else(|| limit("ilean syntax nodes", limit_))?;
        if let Syntax::Node { kind, args, .. } = node {
            let kind = kind.to_display_string();
            if kind == "Lean.Parser.Term.matchAlt" {
                let Some(head) = flat_pattern_head(args) else {
                    return Ok(false);
                };
                if let Syntax::Ident { info, .. } = head {
                    let (Some(start), Some(end)) = (info.pos(true), info.end_pos(true)) else {
                        return Ok(false);
                    };
                    pattern_heads.push(start.0..end.0);
                }
            }
            if kind == "Lean.Parser.Term.dotIdent" {
                let [dot, ident] = args.as_slice() else {
                    return Ok(false);
                };
                let (Some(start), Some(end)) = (dot.info().pos(true), ident.info().end_pos(true))
                else {
                    return Ok(false);
                };
                pattern_heads.push(start.0..end.0);
            }
            let allowed = kind == "null"
                || kind == "group"
                || kind == "hygieneInfo"
                || kind.is_empty()
                || matches!(kind.as_str(), "num" | "str" | "char" | "scientific")
                || kind
                    .strip_prefix("Lean.Parser.Command.")
                    .is_some_and(|kind| {
                        matches!(
                            kind,
                            "declaration"
                                | "declModifiers"
                                | "inductive"
                                | "ctor"
                                | "structure"
                                | "structureTk"
                                | "structCtor"
                                | "structFields"
                                | "structSimpleBinder"
                                | "optDeriving"
                                | "definition"
                                | "theorem"
                                | "abbrev"
                                | "opaque"
                                | "axiom"
                                | "declId"
                                | "declSig"
                                | "optDeclSig"
                                | "declValSimple"
                                | "visibility"
                                | "noncomputable"
                                | "unsafe"
                                | "private"
                                | "public"
                                | "protected"
                        )
                    })
                || kind.strip_prefix("Lean.Parser.Term.").is_some_and(|kind| {
                    matches!(
                        kind,
                        "attributes"
                            | "attrInstance"
                            | "attrKind"
                            | "app"
                            | "match"
                            | "matchDiscr"
                            | "matchAlts"
                            | "matchAlt"
                            | "dotIdent"
                            | "paren"
                            | "hygienicLParen"
                            | "explicit"
                            | "explicitUniv"
                            | "type"
                            | "sort"
                            | "prop"
                            | "fun"
                            | "basicFun"
                            | "forall"
                            | "arrow"
                            | "typeSpec"
                            | "typeAscription"
                            | "binderIdent"
                            | "explicitBinder"
                            | "implicitBinder"
                            | "strictImplicitBinder"
                            | "instBinder"
                            | "simpleBinder"
                            | "hole"
                            | "syntheticHole"
                            | "let"
                            | "letDecl"
                            | "letId"
                            | "letIdDecl"
                            | "letDeclId"
                            | "letType"
                            | "letVal"
                            | "optType"
                            | "quotedName"
                            | "byTactic"
                    )
                })
                || (kind == "Lean.Parser.Term.letConfig"
                    && matches!(args.as_slice(), [items] if empty(items)))
                || kind
                    .strip_prefix("Lean.Parser.Tactic.")
                    .is_some_and(|kind| {
                        matches!(
                            kind,
                            "tacticSeq"
                                | "tacticSeq1Indented"
                                | "tacticSeqBracketed"
                                | "paren"
                                | "exact"
                                | "apply"
                                | "refine"
                                | "intro"
                                | "intros"
                                | "assumption"
                                | "first"
                                | "tacticTry_"
                                | "grind"
                                | "grindParam"
                                | "grindLemma"
                        )
                    })
                || (kind == "Lean.Parser.Tactic.optConfig"
                    && matches!(args.as_slice(), [items] if empty(items)))
                || matches!(
                    kind.as_str(),
                    "Lean.Parser.Attr.grindMod" | "Lean.Parser.Attr.grindFunCC"
                )
                || (kind == "Lean.Parser.Attr.simple"
                    && matches!(args.as_slice(), [Syntax::Ident { val, .. }, argument]
                        if (val == &Name::from_components(["expose"]) || val == &Name::from_components(["no_expose"]))
                            && empty(argument)))
                || kind.strip_prefix("Lean.Parser.Level.").is_some()
                || kind == "Lean.Parser.Termination.suffix"
                || matches!(
                    kind.as_str(),
                    "term_+_" | "term_-_" | "term_*_" | "term_=_" | "term_≠_" | "term_∨_"
                );
            if !allowed {
                return Ok(false);
            }
            pending.extend(args.iter().rev());
        }
    }
    Ok(true)
}
