//! Receipt-bound physical parser abbreviations for downstream source syntax.
//!
//! A syntax abbreviation has no ParserExtension registration of its own. Its
//! exact checked meta definition supplies a named node or a choice of named nodes,
//! while the selected module and its complete import world supply authority.
//! Keep this product separate from registration rows: installing an alias must
//! neither manufacture a parser registration nor republish imported ownership.

use super::*;
use fln_core::expr::Literal;
use fln_env::constants::DefinitionVal;
use fln_parse::extensions::Descr;

/// Source-only evidence accompanying the ordinary ordered parser journal.
/// The alias map can be constructed only by the checked importer below.
#[derive(Debug, Clone, Default)]
pub(crate) struct SourceParserProjection {
    syntax: ImportedSyntaxModule,
    aliases: Arc<BTreeMap<Name, SourceParserAlias>>,
    rule_keys: Arc<BTreeMap<Name, SourceParserKey>>,
}

impl SourceParserProjection {
    /// Existing grammar-only clients do not acquire abbreviation authority.
    pub(crate) fn from_syntax(syntax: ImportedSyntaxModule) -> Self {
        Self {
            syntax,
            ..Self::default()
        }
    }

    pub(crate) fn syntax(&self) -> &ImportedSyntaxModule {
        &self.syntax
    }

    pub(crate) fn aliases(&self) -> &BTreeMap<Name, SourceParserAlias> {
        &self.aliases
    }

    pub(crate) fn rule_keys(&self) -> &BTreeMap<Name, SourceParserKey> {
        &self.rule_keys
    }

    pub(super) fn new(
        syntax: ImportedSyntaxModule,
        aliases: BTreeMap<Name, SourceParserAlias>,
        rule_keys: BTreeMap<Name, SourceParserKey>,
    ) -> Self {
        Self {
            syntax,
            aliases: Arc::new(aliases),
            rule_keys: Arc::new(rule_keys),
        }
    }
}

/// A category parser registered by its checked meta definition. Unlike an
/// alias, its description is already installed through the physical journal.
/// The projection publishes it as a macro_rules target only after checking
/// every imported module's complete macro registration journal for this key.
#[derive(Debug, Clone)]
pub(crate) struct SourceParserKey {
    pub(super) declaration: Arc<SyntaxDecl>,
    pub(super) owner: DefinitionVal,
}

impl SourceParserKey {
    pub(crate) fn declaration(&self) -> &Arc<SyntaxDecl> {
        &self.declaration
    }

    pub(crate) fn owner(&self) -> &DefinitionVal {
        &self.owner
    }
}

/// One checked physical abbreviation and the code whose behavior its expanded
/// data replaces. Private fields prevent an arbitrary flat grammar entry from
/// becoming source compilation evidence.
#[derive(Debug, Clone)]
pub(crate) struct SourceParserAlias {
    declaration: Arc<SyntaxDecl>,
    owner: DefinitionVal,
    code_dependencies: Arc<BTreeSet<Name>>,
}

impl SourceParserAlias {
    pub(crate) fn declaration(&self) -> &Arc<SyntaxDecl> {
        &self.declaration
    }

    pub(crate) fn owner(&self) -> &DefinitionVal {
        &self.owner
    }

    /// Includes statically referenced helpers even when beta/zeta reduction
    /// did not evaluate them. Publication must recheck their executable
    /// metadata after the source module's own attributes have been applied.
    pub(crate) fn code_dependencies(&self) -> &BTreeSet<Name> {
        &self.code_dependencies
    }
}

#[derive(Debug, Clone)]
pub(super) struct PreparedAlias {
    pub(super) source: SourceParserAlias,
    pub(super) bindings: Arc<BTreeMap<Name, ConstantInfo>>,
}

pub(super) struct World<'a> {
    pub(super) checked: &'a CheckedOleanModule,
    pub(super) index: usize,
    pub(super) admitted: &'a Environment,
    pub(super) allowed: &'a BTreeSet<Name>,
    pub(super) origins: data::OwnerWorlds<'a>,
    /// Names from the importer-validated metaExt journal, never declMeta.
    pub(super) meta_names: &'a BTreeSet<Name>,
    /// Registered parser owners remain registration rows, not abbreviations.
    pub(super) registrations: &'a BTreeSet<Name>,
    pub(super) limits: ParserRegistryLimits,
}

/// Called only for explicitly selected modules, including selected alias-only
/// modules whose parser journal is absent or empty. All reconstruction and
/// static dependency visits spend the closure's shared preparation allowance.
pub(super) fn prepare(
    world: World<'_>,
    remaining: &mut data::DataLimits,
    nodes: &mut usize,
) -> Result<BTreeMap<Name, PreparedAlias>, ParserRegistrationError> {
    let module = &world.checked.name;
    let mut result = BTreeMap::new();
    for constant in &world.checked.decoded.constants {
        charge(remaining)?;
        let declaration = constant.name();
        if !world.meta_names.contains(declaration) || world.registrations.contains(declaration) {
            continue;
        }
        let ConstantInfo::Defn(definition) = constant else {
            continue;
        };
        if definition.safety != DefinitionSafety::Safe
            || !definition.base.level_params.is_empty()
            || !matches!(definition.base.type_.node(), ExprNode::Const { name: ty, levels }
                if levels.is_empty() && *ty == name(parsers::PARSER_DESCR_TYPE))
        {
            continue;
        }
        checked_owner(
            module,
            declaration,
            world.index,
            world.origins.owners,
            world.admitted,
        )?;
        let mut reader = data::Reader::new(world.admitted, world.allowed, *remaining)
            .with_owner_worlds(world.origins);
        reader
            .bind_declaration(declaration)
            .and_then(|()| reader.expected_type(parsers::PARSER_DESCR_TYPE))
            .map_err(|error| data_error(module, declaration, error))?;
        let descr = descriptions::read(
            &mut reader,
            &definition.value,
            world.admitted,
            module,
            declaration,
            nodes,
            world.limits.max_depth,
        )?;
        if !matches!(&descr, Descr::NodeWithAntiquot(_, kind, _) if kind == declaration)
            && !descr.is_parser_choice(true)
        {
            // A same-typed ordinary helper is not a syntax abbreviation.
            *remaining = reader.remaining_limits();
            continue;
        }
        let code_dependencies = static_dependencies(
            &mut reader,
            world.admitted,
            module,
            declaration,
            world.limits.max_declarations,
        )?;
        *remaining = reader.remaining_limits();
        let mut bindings = BTreeMap::new();
        for dependency in reader.into_used() {
            charge(remaining)?;
            let constant = world.admitted.find(&dependency).ok_or_else(|| {
                owner_error(
                    module,
                    &dependency,
                    "parser abbreviation dependency disappeared",
                )
            })?;
            bindings.insert(dependency, constant.clone());
        }
        let source = SourceParserAlias {
            declaration: Arc::new(SyntaxDecl {
                module: module.clone(),
                decl: declaration.clone(),
                category: None,
                leading: true,
                // Abbreviations have no category registration or dispatch
                // priority; use the same inert field as source abbreviations.
                priority: 1000,
                scope: None,
                descr,
            }),
            owner: definition.clone(),
            code_dependencies: Arc::new(code_dependencies),
        };
        result.insert(
            declaration.clone(),
            PreparedAlias {
                source,
                bindings: Arc::new(bindings),
            },
        );
    }
    Ok(result)
}

/// Follow complete definition bodies, not only constants unfolded by the data
/// reader. In particular `(fun _ => description) hiddenHelper` must retain
/// hiddenHelper and its own helpers even though reduction discards its value.
pub(super) fn static_dependencies(
    reader: &mut data::Reader<'_>,
    admitted: &Environment,
    module: &Name,
    owner: &Name,
    max_declarations: usize,
) -> Result<BTreeSet<Name>, ParserRegistrationError> {
    let mut seen = BTreeSet::new();
    let mut code = BTreeSet::new();
    // ParserDescr.parser stores its target as Name data, not an Expr constant.
    // Include every declaration actually bound during reconstruction as a
    // root, then follow the complete bodies of all those roots. Starting from
    // only the owner's Expr would miss these name-valued dependency edges.
    let mut pending: Vec<_> = reader
        .used()
        .iter()
        .cloned()
        .map(|name| (name, 0usize))
        .collect();
    pending.push((owner.clone(), 0usize));
    while let Some((declaration, depth)) = pending.pop() {
        reader
            .tick()
            .map_err(|error| data_error(module, owner, error))?;
        if seen.contains(&declaration) {
            continue;
        }
        if seen.len() >= max_declarations {
            return Err(ParserRegistrationError::Limit(
                "parser abbreviation dependency declarations",
            ));
        }
        reader
            .depth(depth)
            .map_err(|error| data_error(module, owner, error))?;
        charge_name(reader, &declaration).map_err(|error| data_error(module, owner, error))?;
        reader
            .bind_declaration(&declaration)
            .map_err(|error| data_error(module, owner, error))?;
        seen.insert(declaration.clone());
        let constant = admitted.find(&declaration).ok_or_else(|| {
            owner_error(
                module,
                &declaration,
                "parser abbreviation dependency disappeared",
            )
        })?;
        // Keep every static value reference in the override set, including
        // axiom/constructor names that an attribute might otherwise reroute.
        // Only genuine bodies create further executable dependency edges.
        code.insert(declaration.clone());
        let body = match constant {
            ConstantInfo::Defn(definition) if definition.safety == DefinitionSafety::Safe => {
                Some(&definition.value)
            }
            ConstantInfo::Opaque(definition) if !definition.is_unsafe => Some(&definition.value),
            ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) => {
                return Err(owner_error(
                    module,
                    &declaration,
                    "parser abbreviation has an unsafe or partial executable dependency",
                ));
            }
            // Constructors, inductive interfaces and proof declarations are
            // bound but do not acquire a fabricated executable body here.
            _ => None,
        };
        let Some(body) = body else {
            continue;
        };
        let mut expressions = vec![(body, 0usize)];
        while let Some((expression, expression_depth)) = expressions.pop() {
            reader
                .tick()
                .map_err(|error| data_error(module, owner, error))?;
            reader
                .depth(expression_depth)
                .map_err(|error| data_error(module, owner, error))?;
            let next = expression_depth.saturating_add(1);
            match expression.node() {
                ExprNode::Const { name, .. } => pending.push((name.clone(), depth + 1)),
                ExprNode::App { f, a } => expressions.extend([(f, next), (a, next)]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    expressions.extend([(binder_type, next), (body, next)]);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    expressions.extend([(type_, next), (value, next), (body, next)]);
                }
                ExprNode::MData { expr, .. } => expressions.push((expr, next)),
                ExprNode::Proj {
                    struct_name, expr, ..
                } => {
                    pending.push((struct_name.clone(), depth + 1));
                    expressions.push((expr, next));
                }
                ExprNode::Lit {
                    literal: Literal::Str(text),
                } => {
                    reader
                        .bytes(text.len())
                        .map_err(|error| data_error(module, owner, error))?;
                }
                ExprNode::Lit {
                    literal: Literal::Nat(value),
                } => {
                    reader
                        .bytes(value.limbs_le().len().saturating_mul(8))
                        .map_err(|error| data_error(module, owner, error))?;
                }
                ExprNode::FVar { .. } | ExprNode::MVar { .. } => {
                    return Err(owner_error(
                        module,
                        &declaration,
                        "open parser abbreviation dependency",
                    ));
                }
                _ => {}
            }
        }
    }
    Ok(code)
}

fn charge_name(reader: &mut data::Reader<'_>, name: &Name) -> Result<(), data::DataError> {
    let mut current = name.clone();
    let mut depth = 0usize;
    while !current.is_anonymous() {
        reader.tick()?;
        reader.depth(depth)?;
        if current.component_overflowed() {
            return Err(data::DataError::Unsupported(
                "overflowed parser dependency name",
            ));
        }
        if let LeafView::Str(text) = current.leaf_view() {
            reader.bytes(text.len())?;
        }
        current = current.parent();
        depth = depth.saturating_add(1);
    }
    Ok(())
}

fn work(remaining: &mut data::DataLimits, amount: usize) -> Result<(), ParserRegistrationError> {
    remaining.max_steps =
        remaining
            .max_steps
            .checked_sub(amount)
            .ok_or(ParserRegistrationError::Limit(
                "parser abbreviation executable metadata work",
            ))?;
    Ok(())
}

/// Repeated at preparation and every source projection. A checked logical
/// definition alone cannot stand in for its extern/replacement implementation.
pub(super) fn validate_overrides<'a>(
    environment: &Environment,
    aliases: impl IntoIterator<Item = &'a SourceParserAlias>,
    runtime_initializers: &BTreeSet<Name>,
    remaining: &mut data::DataLimits,
) -> Result<(), ParserRegistrationError> {
    let mut dependencies = BTreeMap::new();
    for alias in aliases {
        work(remaining, 1)?;
        for dependency in alias.code_dependencies() {
            work(remaining, 1)?;
            dependencies.entry(dependency).or_insert(alias);
        }
    }
    validate_override_dependencies(
        environment,
        dependencies
            .into_iter()
            .map(|(dependency, alias)| (dependency, &alias.declaration.module)),
        runtime_initializers,
        remaining,
    )
}

/// Reuse the same bounded static-code guard for checked primitive bodies.
/// Unlike logical shape checks, executable attributes can redirect otherwise
/// identical constants, including helpers discarded by pure-data reduction.
pub(super) fn validate_dependency_overrides(
    environment: &Environment,
    module: &Name,
    dependencies: &BTreeSet<Name>,
    runtime_initializers: &BTreeSet<Name>,
    remaining: &mut data::DataLimits,
) -> Result<(), ParserRegistrationError> {
    work(remaining, dependencies.len())?;
    validate_override_dependencies(
        environment,
        dependencies.iter().map(|dependency| (dependency, module)),
        runtime_initializers,
        remaining,
    )
}

/// Late publication uses the same executable contract after source attributes
/// have changed the environment. Return actual shared-budget consumption.
pub(crate) fn check_parser_code_dependencies(
    environment: &Environment,
    module: &Name,
    dependencies: &BTreeSet<Name>,
    runtime_initializers: &BTreeSet<Name>,
    max_work: usize,
    max_bytes: usize,
) -> Result<(usize, usize), ParserRegistrationError> {
    let mut remaining = data::DataLimits {
        max_steps: max_work,
        max_depth: 128,
        max_bytes,
    };
    validate_dependency_overrides(
        environment,
        module,
        dependencies,
        runtime_initializers,
        &mut remaining,
    )?;
    Ok((
        max_work - remaining.max_steps,
        max_bytes - remaining.max_bytes,
    ))
}

fn validate_override_dependencies<'a>(
    environment: &Environment,
    dependencies: impl IntoIterator<Item = (&'a Name, &'a Name)>,
    runtime_initializers: &BTreeSet<Name>,
    remaining: &mut data::DataLimits,
) -> Result<(), ParserRegistrationError> {
    use fln_elab::externs::{ExternError, ExternReadError, ExternTable};
    use fln_elab::implemented_by::{
        ImplementedByError, ImplementedByReadError, ImplementedByTable,
    };
    let mut dependencies = dependencies.into_iter().peekable();
    if dependencies.peek().is_none() {
        return Ok(());
    }
    for journal in [
        fln_elab::externs::journal_name(),
        fln_elab::implemented_by::journal_name(),
        fln_elab::noncomputable::journal_name(),
    ] {
        if let Some(extension) = environment.extension(&journal) {
            work(remaining, extension.len())?;
            for entry in extension.entries() {
                remaining.max_bytes = remaining.max_bytes.checked_sub(entry.payload.len()).ok_or(
                    ParserRegistrationError::Limit("parser abbreviation executable metadata bytes"),
                )?;
            }
        }
    }
    let malformed = |reason| ParserRegistrationError::Description {
        module: Name::anonymous(),
        declaration: Name::anonymous(),
        reason,
    };
    let externs = ExternTable::read_metered(environment, |amount| work(remaining, amount))
        .map_err(|error| match error {
            ExternReadError::Budget(error) => error,
            ExternReadError::Registry(ExternError::Limit) => {
                ParserRegistrationError::Limit("parser abbreviation extern metadata")
            }
            ExternReadError::Registry(_) => {
                malformed("invalid parser abbreviation extern metadata")
            }
        })?;
    let replacements =
        ImplementedByTable::read_metered(environment, |amount| work(remaining, amount)).map_err(
            |error| match error {
                ImplementedByReadError::Budget(error) => error,
                ImplementedByReadError::Registry(ImplementedByError::Limit) => {
                    ParserRegistrationError::Limit("parser abbreviation replacement metadata")
                }
                ImplementedByReadError::Registry(_) => {
                    malformed("invalid parser abbreviation replacement metadata")
                }
            },
        )?;
    if let Some(extension) = environment.extension(&fln_elab::noncomputable::journal_name()) {
        for entry in extension.entries() {
            work(remaining, entry.payload.len())?;
        }
    }
    let noncomputable = fln_elab::noncomputable::read(environment).map_err(|error| {
        if matches!(error, fln_elab::noncomputable::NoncomputableError::Limit) {
            ParserRegistrationError::Limit("parser abbreviation noncomputable metadata")
        } else {
            malformed("invalid parser abbreviation noncomputable metadata")
        }
    })?;
    for (dependency, module) in dependencies {
        work(remaining, 1)?;
        if runtime_initializers.contains(dependency) {
            return Err(owner_error(
                module,
                dependency,
                "parser abbreviation dependency requires runtime initialization",
            ));
        }
        if externs.get(dependency).is_some() || noncomputable.contains(dependency) {
            return Err(owner_error(
                module,
                dependency,
                "parser abbreviation dependency has an executable override",
            ));
        }
        if replacements.get(dependency).is_some() {
            let (pinned_constructor, used_work, used_bytes) = crate::runtime::Preparation::new(
                environment,
                fln_comp::ingress::IngressLimits {
                    max_nodes: remaining.max_steps,
                    max_literal_bytes: remaining.max_bytes,
                    ..Default::default()
                },
            )
            .with_runtime_initializers(runtime_initializers)
            .checked_logical_name_constructor(dependency)
            .map_err(|error| {
                if error.is_resource_exhaustion() {
                    ParserRegistrationError::Limit("parser Name constructor model")
                } else {
                    owner_error(
                        module,
                        dependency,
                        "parser Name constructor differs from its checked executable model",
                    )
                }
            })?;
            work(remaining, used_work)?;
            remaining.max_bytes = remaining.max_bytes.checked_sub(used_bytes).ok_or(
                ParserRegistrationError::Limit("parser Name constructor model bytes"),
            )?;
            if !pinned_constructor {
                return Err(owner_error(
                    module,
                    dependency,
                    "parser abbreviation dependency has an executable override",
                ));
            }
        }
    }
    Ok(())
}
