//! Closed parser descriptions from the same artifacts that passed admission.
//!
//! The journal supplies registration order and scope; checked declarations
//! supply data, never executable parser closures. Every selected row is prepared
//! before a grammar is published. A source module then projects this immutable
//! product to its own dependency order and rechecks its declaration bindings.

use crate::{CheckedOleanModule, Engine, Environment};
use fln_core::expr::{Expr, ExprNode};
use fln_core::name::{LeafView, Name, hygiene::extract_macro_scopes};
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_olean::region::OpaqueExtensionBlock;
use fln_olean::source_extensions::{
    DecodeError, DecodeLimits, ParserAttributeEntry, parser_attributes, parsers,
};
use fln_parse::closure_registry::ClosureSyntaxRegistry;
use fln_parse::extensions::{ImportedSyntaxEntry, ImportedSyntaxModule, SyntaxDecl};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

mod aliases;
mod data;
mod descriptions;
mod source;

pub(crate) use aliases::{
    SourceParserAlias, SourceParserKey, SourceParserProjection, check_parser_code_dependencies,
};
pub(crate) use source::{
    check_local_grammar_prerequisites, check_parser_description_prerequisites,
    checked_macro_throw_unsupported, has_macro_throw_unsupported,
};

#[cfg(test)]
mod reference;

#[cfg(test)]
mod tests;

#[cfg(test)]
#[path = "../../fln-olean/src/source_extension_format.rs"]
pub(crate) mod test_wire;

#[cfg(test)]
pub(crate) use data::tests::{fixture_declarations, string_function};

/// Complete selected journals, in dependency-first artifact replay order.
pub struct ParserRegistrationModule<'a> {
    pub checked: &'a CheckedOleanModule,
    pub extensions: &'a [OpaqueExtensionBlock],
}

/// All allowances are cumulative across the supplied artifact closure, except
/// the depth ceiling. Data reduction performs only native delta, beta, zeta and
/// structure projection; it has no VM, recursor or executable parser fallback.
#[derive(Debug, Clone, Copy)]
pub struct ParserRegistryLimits {
    pub max_modules: usize,
    pub max_declarations: usize,
    pub max_steps: usize,
    pub max_depth: usize,
    pub max_bytes: usize,
    pub max_description_nodes: usize,
    pub metadata: DecodeLimits,
}

impl Default for ParserRegistryLimits {
    fn default() -> Self {
        Self {
            max_modules: 4096,
            max_declarations: 1 << 20,
            max_steps: 1 << 22,
            max_depth: 128,
            max_bytes: 16 << 20,
            max_description_nodes: 1 << 18,
            metadata: DecodeLimits::default(),
        }
    }
}

#[derive(Debug)]
pub enum ParserRegistrationError {
    Limit(&'static str),
    DuplicateModule(Name),
    ImportOrder {
        module: Name,
        dependency: Name,
    },
    MissingImport {
        module: Name,
        dependency: Name,
    },
    MissingPrivateJournal(Name),
    Decode {
        module: Name,
        error: DecodeError,
    },
    Owner {
        module: Name,
        declaration: Name,
        reason: &'static str,
    },
    Description {
        module: Name,
        declaration: Name,
        reason: &'static str,
    },
}

impl ParserRegistrationError {
    pub fn is_resource(&self) -> bool {
        matches!(self, Self::Limit(_))
            || matches!(self, Self::Decode { error, .. } if error.is_resource())
    }
}

impl std::fmt::Display for ParserRegistrationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Limit(resource) => write!(f, "imported parser preparation exhausted {resource}"),
            Self::DuplicateModule(module) => {
                write!(f, "duplicate parser module {}", module.to_display_string())
            }
            Self::ImportOrder { module, dependency } => write!(
                f,
                "parser module {} precedes dependency {}",
                module.to_display_string(),
                dependency.to_display_string()
            ),
            Self::MissingImport { module, dependency } => write!(
                f,
                "parser module {} is missing retained import {}",
                module.to_display_string(),
                dependency.to_display_string()
            ),
            Self::MissingPrivateJournal(module) => write!(
                f,
                "parser module {} requires its complete private journal",
                module.to_display_string()
            ),
            Self::Decode { module, error } => write!(
                f,
                "parser metadata in {}: {error}",
                module.to_display_string()
            ),
            Self::Owner {
                module,
                declaration,
                reason,
            } => write!(
                f,
                "parser owner {} in {}: {reason}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
            Self::Description {
                module,
                declaration,
                reason,
            } => write!(
                f,
                "parser description {} in {}: {reason}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
        }
    }
}

impl std::error::Error for ParserRegistrationError {}

fn name(label: &str) -> Name {
    Name::from_components(label.split('.'))
}

/// Check generated literals with the same closed-data evaluator used on import.
/// A local prelude can define e.g. mkStr2 with its arguments reversed. Kernel
/// admission alone would still accept the resulting, different parser kind.
pub(crate) struct ParserLiterals<'a>(data::Reader<'a>);

impl<'a> ParserLiterals<'a> {
    pub(crate) fn new(environment: &'a Environment) -> Self {
        static ALLOWED: std::sync::OnceLock<BTreeSet<Name>> = std::sync::OnceLock::new();
        let allowed = ALLOWED.get_or_init(|| {
            let mut names = BTreeSet::from([
                name("Lean.Name"),
                name("String"),
                name("Nat"),
                name("OfNat"),
                name("OfNat.mk"),
                name(parsers::PARSER_NAT_LITERAL_PROJECTION),
                name(parsers::PARSER_NAT_LITERAL_INSTANCE),
            ]);
            names.extend(
                parsers::PARSER_NAME_LITERAL_FORMS
                    .iter()
                    .map(|(s, _)| name(s)),
            );
            names.extend(
                parsers::PARSER_NAT_CONSTRUCTOR_FIELDS
                    .iter()
                    .map(|(s, _)| name(s)),
            );
            names
        });
        // All helpers in one declaration share a single reduction budget.
        let limits = ParserRegistryLimits::default();
        Self(data::Reader::new(
            environment,
            allowed,
            data::DataLimits {
                max_steps: limits.max_steps,
                max_depth: limits.max_depth,
                max_bytes: limits.max_bytes,
            },
        ))
    }

    fn check(result: Result<bool, data::DataError>) -> Result<(), crate::EngineExecutionError> {
        match result {
            Ok(true) => Ok(()),
            Err(data::DataError::Resource(resource)) => {
                let limits = ParserRegistryLimits::default();
                Err(crate::EngineExecutionError::SourceScopeLimit {
                    resource,
                    limit: match resource {
                        "parser-description data depth" => limits.max_depth,
                        "parser-description data bytes" => limits.max_bytes,
                        _ => limits.max_steps,
                    },
                })
            }
            _ => Err(crate::EngineExecutionError::NotImplemented {
                feature: "a parser literal helper that does not reduce to the requested value",
            }),
        }
    }

    pub(crate) fn name(
        &mut self,
        expr: &Expr,
        expected: &Name,
    ) -> Result<(), crate::EngineExecutionError> {
        Self::check(
            self.0
                .name(data::Value::closed(expr.clone()))
                .map(|n| n == *expected),
        )
    }

    pub(crate) fn natural(
        &mut self,
        expr: &Expr,
        expected: u64,
    ) -> Result<(), crate::EngineExecutionError> {
        Self::check(
            self.0
                .nat_u64(data::Value::closed(expr.clone()))
                .map(|n| n == expected),
        )
    }
}

fn owner_error(module: &Name, declaration: &Name, reason: &'static str) -> ParserRegistrationError {
    ParserRegistrationError::Owner {
        module: module.clone(),
        declaration: declaration.clone(),
        reason,
    }
}

fn data_error(
    module: &Name,
    declaration: &Name,
    error: data::DataError,
) -> ParserRegistrationError {
    match error {
        data::DataError::Resource(resource) => ParserRegistrationError::Limit(resource),
        data::DataError::Missing(missing) => owner_error(
            module,
            &missing,
            "description dependency has no admitted declaration",
        ),
        data::DataError::NotPermitted(missing) => owner_error(
            module,
            &missing,
            "description dependency is outside its checked import closure",
        ),
        data::DataError::Unsupported(reason) => ParserRegistrationError::Description {
            module: module.clone(),
            declaration: declaration.clone(),
            reason,
        },
    }
}

#[derive(Debug, Clone)]
struct PreparedModule {
    imports: Vec<Name>,
    syntax: ImportedSyntaxModule,
    /// Includes literal helpers and constructor interfaces, not just the parser
    /// owner. Rebinding any one of them invalidates the prepared product.
    bindings: BTreeMap<Name, ConstantInfo>,
    aliases: BTreeMap<Name, aliases::PreparedAlias>,
    rule_keys: BTreeMap<Name, SourceParserKey>,
}

/// Immutable checked descriptions; no source scope activation is retained here.
#[derive(Debug, Clone)]
pub struct RegisteredParsers {
    modules: Arc<BTreeMap<Name, PreparedModule>>,
    limits: ParserRegistryLimits,
    macro_keys: Option<Arc<BTreeMap<Name, BTreeSet<Name>>>>,
}

struct SourceAliases<'a> {
    selected: &'a BTreeSet<Name>,
    macro_journals: Option<&'a [(Name, Vec<OpaqueExtensionBlock>)]>,
    meta: &'a crate::source_check::modules::ImportedMetaAnnotations,
    runtime_initializers: &'a BTreeSet<Name>,
}

impl RegisteredParsers {
    /// Reconstruct the complete selected journals. Owners must be definitions
    /// in the exact checked module named by the row; references may use only
    /// that module's actual checked dependencies and the admitted base.
    pub fn prepare(
        ordered_modules: &[ParserRegistrationModule<'_>],
        admitted: &Environment,
        limits: ParserRegistryLimits,
    ) -> Result<Self, ParserRegistrationError> {
        Self::prepare_impl(ordered_modules, admitted, limits, None)
    }

    /// Retain source abbreviations only from explicitly selected modules and
    /// the importer's checked metaExt annotations. The compiled declMeta
    /// closure is not source-level phase evidence.
    pub(crate) fn prepare_source(
        ordered_modules: &[ParserRegistrationModule<'_>],
        checked: &Engine,
        limits: ParserRegistryLimits,
        selected_alias_modules: &BTreeSet<Name>,
        meta: &crate::source_check::modules::ImportedMetaAnnotations,
        macro_journals: Option<&[(Name, Vec<OpaqueExtensionBlock>)]>,
    ) -> Result<Self, ParserRegistrationError> {
        Self::prepare_impl(
            ordered_modules,
            checked.environment(),
            limits,
            Some(SourceAliases {
                selected: selected_alias_modules,
                macro_journals,
                meta,
                runtime_initializers: &checked.runtime_initializers,
            }),
        )
    }

    fn prepare_impl(
        ordered_modules: &[ParserRegistrationModule<'_>],
        admitted: &Environment,
        limits: ParserRegistryLimits,
        source: Option<SourceAliases<'_>>,
    ) -> Result<Self, ParserRegistrationError> {
        if ordered_modules.len() > limits.max_modules {
            return Err(ParserRegistrationError::Limit("modules"));
        }
        let mut positions = BTreeMap::new();
        let mut owners = BTreeMap::new();
        let mut shared_proofs = BTreeSet::new();
        // The default macro-only path selects no parser journals. Retain its
        // exact module graph without indexing every unrelated declaration in
        // Init merely to construct an empty grammar.
        let read_descriptions = source
            .as_ref()
            .is_some_and(|source| !source.selected.is_empty())
            || ordered_modules.iter().any(|module| {
                module
                    .extensions
                    .iter()
                    .any(|block| !block.entries.is_empty())
            });
        let mut remaining = data::DataLimits {
            max_steps: limits.max_steps,
            max_depth: limits.max_depth,
            max_bytes: limits.max_bytes,
        };
        if let Some(source) = &source {
            debit_meta(&mut remaining, source.meta)?;
        }
        for (index, input) in ordered_modules.iter().enumerate() {
            let checked = input.checked;
            if positions.insert(checked.name.clone(), index).is_some() {
                return Err(ParserRegistrationError::DuplicateModule(
                    checked.name.clone(),
                ));
            }
            if checked.decoded.module.is_module && !checked.decoded.companion_parts_loaded {
                return Err(ParserRegistrationError::MissingPrivateJournal(
                    checked.name.clone(),
                ));
            }
            if read_descriptions {
                for constant in &checked.decoded.constants {
                    charge(&mut remaining)?;
                    if owners.len() >= limits.max_declarations {
                        return Err(ParserRegistrationError::Limit("owner declarations"));
                    }
                    if let Some((previous, other)) =
                        owners.insert(constant.name().clone(), (index, constant))
                    {
                        // Sibling modules can prove the same generated theorem
                        // independently. The council checks each proof and retains
                        // one. Neither occurrence is a unique parser owner.
                        let lookup = |name: &Name| admitted.find(name);
                        if previous != index
                            && matches!(constant, ConstantInfo::Thm(_))
                            && matches!(other, ConstantInfo::Thm(_))
                            && let Some(kept @ ConstantInfo::Thm(_)) = lookup(constant.name())
                            && fln_admission::olean_imports::subsumes_info(&lookup, kept, other)
                            && fln_admission::olean_imports::subsumes_info(&lookup, kept, constant)
                        {
                            shared_proofs.insert(constant.name().clone());
                            continue;
                        }
                        return Err(owner_error(
                            &checked.name,
                            constant.name(),
                            "declaration has multiple checked owners",
                        ));
                    }
                }
            }
        }
        if let Some(source) = &source {
            if source.selected.len() > limits.max_modules {
                return Err(ParserRegistrationError::Limit(
                    "selected parser abbreviation modules",
                ));
            }
            for selected in source.selected {
                charge(&mut remaining)?;
                if !positions.contains_key(selected) {
                    return Err(owner_error(
                        selected,
                        &Name::anonymous(),
                        "selected parser abbreviation module has no checked artifact",
                    ));
                }
            }
        }
        let mut base = BTreeSet::new();
        if read_descriptions {
            for declaration in admitted.constant_names() {
                charge(&mut remaining)?;
                if !owners.contains_key(declaration) {
                    if base.len().saturating_add(owners.len()) >= limits.max_declarations {
                        return Err(ParserRegistrationError::Limit("admitted declarations"));
                    }
                    base.insert(declaration.clone());
                }
            }
        }
        // Exclude repeats only after deriving the base, so they cannot become
        // ambient declarations. Registration and literal dependency lookup
        // must both refuse such a name.
        for proof in &shared_proofs {
            charge(&mut remaining)?;
            owners.remove(proof);
        }
        // Both extension families spend one metadata allowance. Decode parser
        // journals first so each incremental decoder also retains its own
        // cumulative Name-conversion accounting across the entire closure.
        let mut decoder = parsers::Decoder::new(limits.metadata);
        let mut journals = Vec::new();
        journals
            .try_reserve_exact(ordered_modules.len())
            .map_err(|_| ParserRegistrationError::Limit("parser journals"))?;
        for input in ordered_modules {
            journals.push(decoder.decode(input.extensions).map_err(|error| {
                ParserRegistrationError::Decode {
                    module: input.checked.name.clone(),
                    error,
                }
            })?);
        }
        let mut attribute_decoder = parser_attributes::Decoder::new(decoder.remaining_limits());
        let mut attributes = BTreeSet::new();
        let mut nodes = limits.max_description_nodes;
        let mut modules = BTreeMap::new();
        let mut closures: Vec<BTreeSet<usize>> = Vec::new();
        for (index, (input, rows)) in ordered_modules.iter().zip(journals).enumerate() {
            let module = &input.checked.name;
            let mut closure = BTreeSet::from([index]);
            let mut imports = Vec::new();
            for import in &input.checked.decoded.module.imports {
                charge(&mut remaining)?;
                let Some(&dependency) = positions.get(&import.module) else {
                    return Err(ParserRegistrationError::MissingImport {
                        module: module.clone(),
                        dependency: import.module.clone(),
                    });
                };
                if dependency >= index {
                    return Err(ParserRegistrationError::ImportOrder {
                        module: module.clone(),
                        dependency: import.module.clone(),
                    });
                }
                for &member in &closures[dependency] {
                    charge(&mut remaining)?;
                    closure.insert(member);
                }
                imports.push(import.module.clone());
            }
            let attribute_rows = attribute_decoder
                .decode(input.extensions)
                .map_err(|error| ParserRegistrationError::Decode {
                    module: module.clone(),
                    error,
                })?;
            validate_parser_attributes(
                module,
                &rows,
                &attribute_rows,
                &mut attributes,
                &mut remaining,
            )?;
            closures.push(closure);
            let source_aliases = source
                .as_ref()
                .filter(|source| source.selected.contains(module));
            // Empty journals retain dependency identity without scanning every
            // unrelated declaration or allocating an unnecessary literal world.
            if rows.is_empty() && source_aliases.is_none() {
                modules.insert(
                    module.clone(),
                    PreparedModule {
                        imports,
                        syntax: ImportedSyntaxModule::default(),
                        bindings: BTreeMap::new(),
                        aliases: BTreeMap::new(),
                        rule_keys: BTreeMap::new(),
                    },
                );
                continue;
            }
            remaining.max_steps = remaining.max_steps.checked_sub(base.len()).ok_or(
                ParserRegistrationError::Limit("description preparation steps"),
            )?;
            let mut allowed = base.clone();
            for &member in &closures[index] {
                for constant in &ordered_modules[member].checked.decoded.constants {
                    charge(&mut remaining)?;
                    if shared_proofs.contains(constant.name()) {
                        continue;
                    }
                    if admitted.find(constant.name()) != Some(constant) {
                        return Err(owner_error(
                            module,
                            constant.name(),
                            "admitted declaration differs from checked dependency",
                        ));
                    }
                    allowed.insert(constant.name().clone());
                }
            }
            let mut reader = data::Reader::new(admitted, &allowed, remaining).with_owner_worlds(
                data::OwnerWorlds {
                    owners: &owners,
                    imports: &closures,
                    base: &base,
                },
            );
            let mut syntax = ImportedSyntaxModule::default();
            let mut bindings = BTreeMap::new();
            let mut registrations = BTreeSet::new();
            let mut rule_keys = BTreeMap::new();
            for row in rows.entries {
                let scope = row.scope;
                let entry = match row.kind {
                    parsers::ParserEntryKind::Token(token) => {
                        ImportedSyntaxEntry::Token { scope, token }
                    }
                    parsers::ParserEntryKind::Kind(kind) => {
                        ImportedSyntaxEntry::Kind { scope, kind }
                    }
                    parsers::ParserEntryKind::Category {
                        category,
                        declaration,
                        behavior,
                    } => {
                        let owner = checked_owner(module, &declaration, index, &owners, admitted)?;
                        checked_category(module, &declaration, owner)?;
                        reader
                            .bind_declaration(&declaration)
                            .and_then(|()| reader.expected_type("Lean.Parser.Category"))
                            .map_err(|error| data_error(module, &declaration, error))?;
                        bindings.insert(declaration.clone(), owner.clone());
                        let behavior = match behavior {
                            parsers::LeadingIdentBehavior::Default => {
                                fln_parse::extensions::IdentBehavior::Default
                            }
                            parsers::LeadingIdentBehavior::Symbol => {
                                fln_parse::extensions::IdentBehavior::Symbol
                            }
                            parsers::LeadingIdentBehavior::Both => {
                                fln_parse::extensions::IdentBehavior::Both
                            }
                        };
                        ImportedSyntaxEntry::Category {
                            scope,
                            category,
                            declaration,
                            behavior,
                        }
                    }
                    parsers::ParserEntryKind::Parser {
                        category,
                        declaration,
                        priority,
                    } => {
                        let first_registration = registrations.insert(declaration.clone());
                        let owner = checked_owner(module, &declaration, index, &owners, admitted)?;
                        let (leading, body) = description_body(module, &declaration, owner)?;
                        reader
                            .bind_declaration(&declaration)
                            .map_err(|error| data_error(module, &declaration, error))?;
                        // Keep the original type spelling for dispatch, but
                        // independently bind and validate its actual definition.
                        // In particular the trailing abbreviation is an input
                        // dependency even when it never occurs in the body.
                        reader
                            .expected_type(if leading {
                                parsers::PARSER_DESCR_TYPE
                            } else {
                                parsers::TRAILING_PARSER_DESCR_TYPE
                            })
                            .map_err(|error| data_error(module, &declaration, error))?;
                        bindings.insert(declaration.clone(), owner.clone());
                        let descr = descriptions::read(
                            &mut reader,
                            body,
                            admitted,
                            module,
                            &declaration,
                            &mut nodes,
                            limits.max_depth,
                        )?;
                        let parser = Arc::new(SyntaxDecl {
                            module: module.clone(),
                            decl: declaration,
                            category: Some(category),
                            leading,
                            priority,
                            scope,
                            descr,
                        });
                        // Only the selected module's own meta-annotated parserExt
                        // registration can certify a target. Repeated registrations
                        // make the kind ambiguous for this source lowering.
                        if !first_registration {
                            rule_keys.remove(&parser.decl);
                        } else if source_aliases.is_some_and(|source| {
                            source.macro_journals.is_some()
                                && source.meta.names.contains(&parser.decl)
                        }) && crate::source_check::grammar::registration_key(&parser)
                            && let ConstantInfo::Defn(owner) = owner
                        {
                            rule_keys.insert(
                                parser.decl.clone(),
                                SourceParserKey {
                                    declaration: Arc::clone(&parser),
                                    owner: owner.clone(),
                                },
                            );
                        }
                        ImportedSyntaxEntry::Parser(parser)
                    }
                };
                syntax
                    .entries
                    .try_reserve(1)
                    .map_err(|_| ParserRegistrationError::Limit("journal allocation"))?;
                syntax.entries.push(entry);
            }
            remaining = reader.remaining_limits();
            for declaration in reader.into_used() {
                let owner = admitted.find(&declaration).ok_or_else(|| {
                    owner_error(module, &declaration, "description dependency disappeared")
                })?;
                bindings.insert(declaration, owner.clone());
            }
            let aliases = if let Some(source) = source_aliases {
                aliases::prepare(
                    aliases::World {
                        checked: input.checked,
                        index,
                        admitted,
                        allowed: &allowed,
                        origins: data::OwnerWorlds {
                            owners: &owners,
                            imports: &closures,
                            base: &base,
                        },
                        meta_names: &source.meta.names,
                        registrations: &registrations,
                        limits,
                    },
                    &mut remaining,
                    &mut nodes,
                )?
            } else {
                BTreeMap::new()
            };
            modules.insert(
                module.clone(),
                PreparedModule {
                    imports,
                    syntax,
                    bindings,
                    aliases,
                    rule_keys,
                },
            );
        }
        let empty_initializers = BTreeSet::new();
        aliases::validate_overrides(
            admitted,
            modules
                .values()
                .flat_map(|module| module.aliases.values().map(|alias| &alias.source)),
            source
                .as_ref()
                .map_or(&empty_initializers, |source| source.runtime_initializers),
            &mut remaining,
        )?;
        // Alias-only and grammar-only clients have no rule key to certify.
        // Preserve their metadata budget for the extensions they selected.
        let macro_keys = source
            .filter(|_| modules.values().any(|module| !module.rule_keys.is_empty()))
            .and_then(|source| source.macro_journals)
            .map(|journals| {
                checked_macro_keys(
                    ordered_modules,
                    journals,
                    attribute_decoder.remaining_limits(),
                    &mut remaining,
                )
            })
            .transpose()?
            .map(Arc::new);
        Ok(Self {
            modules: Arc::new(modules),
            limits,
            macro_keys,
        })
    }

    /// Select exactly a source module's dependency-first external import order.
    /// Lexical scopes start inactive; registration order is rebuilt, not filtered
    /// from another module's already activated grammar.
    pub fn project_imports(
        &self,
        ordered_imports: &[Name],
        engine: &Engine,
    ) -> Result<ImportedSyntaxModule, ParserRegistrationError> {
        self.project_imports_in(ordered_imports, engine, engine.environment(), None)
    }

    fn project_imports_in(
        &self,
        ordered_imports: &[Name],
        engine: &Engine,
        environment: &Environment,
        mut remaining: Option<&mut data::DataLimits>,
    ) -> Result<ImportedSyntaxModule, ParserRegistrationError> {
        if ordered_imports.len() > self.modules.len() {
            return Err(ParserRegistrationError::Limit("projected modules"));
        }
        let mut debit = || match remaining.as_deref_mut() {
            Some(remaining) => charge(remaining),
            None => Ok(()),
        };
        let mut seen = BTreeSet::new();
        let mut result = ImportedSyntaxModule::default();
        for module in ordered_imports {
            debit()?;
            let Some(prepared) = self.modules.get(module) else {
                return Err(owner_error(
                    module,
                    &Name::anonymous(),
                    "projected module has no retained parser journal",
                ));
            };
            if !seen.insert(module.clone()) {
                return Err(ParserRegistrationError::DuplicateModule(module.clone()));
            }
            if !engine.imported_modules().contains(module) {
                return Err(owner_error(
                    module,
                    &Name::anonymous(),
                    "parser module is not an admitted import of the source engine",
                ));
            }
            for dependency in &prepared.imports {
                debit()?;
                if !seen.contains(dependency) {
                    return Err(ParserRegistrationError::MissingImport {
                        module: module.clone(),
                        dependency: dependency.clone(),
                    });
                }
            }
            for (declaration, owner) in &prepared.bindings {
                debit()?;
                if environment.find(declaration) != Some(owner) {
                    return Err(owner_error(
                        module,
                        declaration,
                        "source engine differs from the checked parser dependency",
                    ));
                }
            }
            result
                .entries
                .try_reserve(prepared.syntax.entries.len())
                .map_err(|_| ParserRegistrationError::Limit("projected journal allocation"))?;
            for entry in &prepared.syntax.entries {
                debit()?;
                result.entries.push(entry.clone());
            }
        }
        Ok(result)
    }

    /// The source driver receives exact selected abbreviation evidence in
    /// addition to the ordered registration journal. Revalidate phase,
    /// declaration bodies and executable attributes in this source world;
    /// a preparation receipt cannot hide subsequently changed metadata.
    pub(crate) fn project_source_imports(
        &self,
        ordered_imports: &[Name],
        engine: &Engine,
    ) -> Result<SourceParserProjection, ParserRegistrationError> {
        let mut remaining = data::DataLimits {
            max_steps: self.limits.max_steps,
            max_depth: self.limits.max_depth,
            max_bytes: self.limits.max_bytes,
        };
        // A public import deliberately exposes safe Axiom interfaces for
        // opaque parser producers. Recover their exact checked implementations
        // without inserting any private name into source logical visibility.
        // The overlay also refuses removed/replaced public declarations before
        // the visibility filter below can omit genuinely private aliases.
        let runtime =
            if engine.has_checked_runtime_imports() {
                let (runtime, work, bytes) = engine
                .runtime_environment_with_usage(fln_comp::ingress::IngressLimits {
                    max_nodes: remaining.max_steps,
                    max_literal_bytes: remaining.max_bytes,
                    ..Default::default()
                })
                .map_err(|error| match error {
                    fln_comp::ingress::IngressError::ResourceLimit { .. } => {
                        ParserRegistrationError::Limit("parser implementation overlay")
                    }
                    _ => ParserRegistrationError::Description {
                        module: Name::anonymous(),
                        declaration: Name::anonymous(),
                        reason: "parser implementation overlay differs from its checked imports",
                    },
                })?;
                remaining.max_steps =
                    remaining
                        .max_steps
                        .checked_sub(work)
                        .ok_or(ParserRegistrationError::Limit(
                            "parser implementation overlay work",
                        ))?;
                remaining.max_bytes = remaining.max_bytes.checked_sub(bytes).ok_or(
                    ParserRegistrationError::Limit("parser implementation overlay bytes"),
                )?;
                Some(runtime)
            } else {
                None
            };
        let environment = runtime
            .as_ref()
            .map_or_else(|| engine.environment(), |runtime| &runtime.environment);
        let syntax =
            self.project_imports_in(ordered_imports, engine, environment, Some(&mut remaining))?;
        if ordered_imports.iter().all(|module| {
            self.modules[module].aliases.is_empty() && self.modules[module].rule_keys.is_empty()
        }) {
            return Ok(SourceParserProjection::from_syntax(syntax));
        }
        let meta = crate::source_check::modules::imported_meta_annotations(
            engine.environment(),
            remaining.max_steps,
            remaining.max_bytes,
        )
        .map_err(|error| match error {
            crate::EngineExecutionError::SourceScopeLimit { .. } => {
                ParserRegistrationError::Limit("parser abbreviation meta annotations")
            }
            _ => ParserRegistrationError::Description {
                module: Name::anonymous(),
                declaration: Name::anonymous(),
                reason: "invalid checked parser abbreviation meta annotations",
            },
        })?;
        debit_meta(&mut remaining, &meta)?;
        let mut aliases = BTreeMap::new();
        let mut rule_keys = BTreeMap::new();
        for module in ordered_imports {
            for (name, key) in &self.modules[module].rule_keys {
                charge(&mut remaining)?;
                match engine.environment().find(name) {
                    None => continue,
                    Some(ConstantInfo::Defn(actual)) if actual == key.owner() => {}
                    Some(ConstantInfo::Axiom(actual))
                        if !actual.is_unsafe && actual.base == key.owner().base => {}
                    _ => {
                        return Err(owner_error(
                            module,
                            name,
                            "source parser rule key differs from its checked owner",
                        ));
                    }
                }
                if !meta.names.contains(name) {
                    return Err(owner_error(
                        module,
                        name,
                        "source parser rule key lost its checked meta annotation",
                    ));
                }
                if rule_keys.insert(name.clone(), key.clone()).is_some() {
                    return Err(owner_error(
                        module,
                        name,
                        "duplicate projected source parser rule key",
                    ));
                }
            }
            for (name, prepared) in &self.modules[module].aliases {
                charge(&mut remaining)?;
                match engine.environment().find(name) {
                    None => continue,
                    Some(ConstantInfo::Defn(definition))
                        if definition == prepared.source.owner() => {}
                    Some(ConstantInfo::Axiom(axiom))
                        if !axiom.is_unsafe && axiom.base == prepared.source.owner().base => {}
                    Some(_) => {
                        return Err(owner_error(
                            module,
                            name,
                            "source parser abbreviation interface differs from its checked owner",
                        ));
                    }
                }
                if !meta.names.contains(name) {
                    return Err(owner_error(
                        module,
                        name,
                        "parser abbreviation lost its checked meta annotation",
                    ));
                }
                for (dependency, constant) in prepared.bindings.iter() {
                    charge(&mut remaining)?;
                    if environment.find(dependency) != Some(constant) {
                        return Err(owner_error(
                            module,
                            dependency,
                            "source engine differs from the checked parser abbreviation dependency",
                        ));
                    }
                }
                if aliases
                    .insert(name.clone(), prepared.source.clone())
                    .is_some()
                {
                    return Err(owner_error(
                        module,
                        name,
                        "duplicate projected parser abbreviation",
                    ));
                }
            }
        }
        let runtime_initializers = runtime
            .as_ref()
            .map_or(engine.runtime_initializers.as_ref(), |runtime| {
                runtime.runtime_initializers.as_ref()
            });
        aliases::validate_overrides(
            environment,
            aliases.values(),
            runtime_initializers,
            &mut remaining,
        )?;
        // The executable registry can contain scoped alternatives that are not
        // currently active. Even one matching registration anywhere in this
        // file's checked closure prevents seeding an empty native rule history.
        if let Some(macro_keys) = &self.macro_keys
            && !rule_keys.is_empty()
        {
            for module in ordered_imports {
                charge(&mut remaining)?;
                for kind in &macro_keys[module] {
                    charge(&mut remaining)?;
                    rule_keys.remove(kind);
                }
            }
        }
        Ok(SourceParserProjection::new(syntax, aliases, rule_keys))
    }

    /// Build the canonical per-closure syntax registry (extracted builtin baseline plus
    /// decoded `.olean` entries in replay order, with a deterministic BLAKE3 digest) for
    /// `ordered_imports`.
    pub fn closure_syntax_registry(
        &self,
        ordered_imports: &[Name],
        engine: &Engine,
    ) -> Result<ClosureSyntaxRegistry, ParserRegistrationError> {
        let imported = self.project_imports(ordered_imports, engine)?;
        Ok(ClosureSyntaxRegistry::from_imported(&imported))
    }
}

/// Read the importer's complete retained macroExt blocks, including records
/// belonging to scoped namespaces and modules not selected for parser grammar.
/// A missing module record is distinct from a captured empty journal.
fn checked_macro_keys(
    modules: &[ParserRegistrationModule<'_>],
    journals: &[(Name, Vec<OpaqueExtensionBlock>)],
    metadata: DecodeLimits,
    remaining: &mut data::DataLimits,
) -> Result<BTreeMap<Name, BTreeSet<Name>>, ParserRegistrationError> {
    if modules.len() != journals.len() {
        return Err(owner_error(
            &Name::anonymous(),
            &Name::anonymous(),
            "macro and parser receipts have different module counts",
        ));
    }
    let mut decoder = fln_olean::source_extensions::macros::Decoder::new(metadata);
    let mut keys = BTreeMap::new();
    for (input, (module, blocks)) in modules.iter().zip(journals) {
        charge(remaining)?;
        if &input.checked.name != module {
            return Err(owner_error(
                module,
                &Name::anonymous(),
                "macro receipt does not belong to the checked parser module",
            ));
        }
        let entries = decoder
            .decode(blocks)
            .map_err(|error| ParserRegistrationError::Decode {
                module: module.clone(),
                error,
            })?;
        let mut kinds = BTreeSet::new();
        for entry in entries {
            charge(remaining)?;
            kinds.insert(entry.key);
        }
        keys.insert(module.clone(), kinds);
    }
    Ok(keys)
}

fn debit_meta(
    remaining: &mut data::DataLimits,
    meta: &crate::source_check::modules::ImportedMetaAnnotations,
) -> Result<(), ParserRegistrationError> {
    remaining.max_steps =
        remaining
            .max_steps
            .checked_sub(meta.work)
            .ok_or(ParserRegistrationError::Limit(
                "parser abbreviation meta annotation work",
            ))?;
    remaining.max_bytes =
        remaining
            .max_bytes
            .checked_sub(meta.bytes)
            .ok_or(ParserRegistrationError::Limit(
                "parser abbreviation meta annotation bytes",
            ))?;
    Ok(())
}

fn charge(remaining: &mut data::DataLimits) -> Result<(), ParserRegistrationError> {
    remaining.max_steps =
        remaining
            .max_steps
            .checked_sub(1)
            .ok_or(ParserRegistrationError::Limit(
                "description preparation steps",
            ))?;
    Ok(())
}

/// `parserAttr` describes a category's attribute factory. Validate its data
/// against this module's complete category journal, without installing an
/// attribute handler or treating the builder name as executable authority.
/// `addParserCategory` can legitimately export a category without a companion.
fn validate_parser_attributes(
    module: &Name,
    parsers: &parsers::ModuleParsers,
    entries: &[ParserAttributeEntry],
    attributes: &mut BTreeSet<Name>,
    remaining: &mut data::DataLimits,
) -> Result<(), ParserRegistrationError> {
    if entries.is_empty() {
        return Ok(());
    }
    let mut categories = BTreeMap::new();
    for row in &parsers.entries {
        charge(remaining)?;
        if let parsers::ParserEntryKind::Category {
            category,
            declaration,
            ..
        } = &row.kind
            && categories
                .insert(category.clone(), (declaration, row.scope.is_some()))
                .is_some()
        {
            return Err(owner_error(
                module,
                declaration,
                "parser attribute category has multiple registrations",
            ));
        }
    }
    for entry in entries {
        charge(remaining)?;
        let Some(&(declaration, scoped)) = categories.get(&entry.category) else {
            return Err(owner_error(
                module,
                &entry.declaration,
                "parser attribute has no category registration in its owning module",
            ));
        };
        if declaration != &entry.declaration {
            return Err(owner_error(
                module,
                &entry.declaration,
                "parser attribute reference differs from its category owner",
            ));
        }
        if scoped {
            return Err(owner_error(
                module,
                declaration,
                "parser attribute requires a global category registration",
            ));
        }
        // Match Name.appendAfter, including escaped string components,
        // numeric prefixes and the original hygienic scope decoration.
        let mut view = extract_macro_scopes(&entry.category).map_err(|_| {
            owner_error(
                module,
                declaration,
                "parser attribute category has malformed macro scopes",
            )
        })?;
        view.name = match view.name.leaf_view() {
            LeafView::Str(leaf) => Name::str(view.name.parent(), format!("{leaf}_parser")),
            LeafView::Anonymous | LeafView::Num(_) => Name::str(view.name, "_parser"),
        };
        if entry.attribute != view.review() {
            return Err(owner_error(
                module,
                declaration,
                "parser attribute name differs from its category's structural suffix",
            ));
        }
        if !attributes.insert(entry.attribute.clone()) {
            return Err(owner_error(
                module,
                declaration,
                "duplicate parser attribute registration",
            ));
        }
    }
    // Every matched category proceeds through the ordinary checked-owner and
    // Category-interface validation below and becomes a projection binding.
    Ok(())
}

fn checked_owner<'a>(
    module: &Name,
    declaration: &Name,
    index: usize,
    owners: &BTreeMap<Name, (usize, &'a ConstantInfo)>,
    admitted: &Environment,
) -> Result<&'a ConstantInfo, ParserRegistrationError> {
    let Some(&(owner_index, owner)) = owners.get(declaration) else {
        return Err(owner_error(
            module,
            declaration,
            "registration has no checked declaration owner",
        ));
    };
    if owner_index != index {
        return Err(owner_error(
            module,
            declaration,
            "registration is not owned by this checked module",
        ));
    }
    if admitted.find(declaration) != Some(owner) {
        return Err(owner_error(
            module,
            declaration,
            "admitted declaration differs from checked owner",
        ));
    }
    Ok(owner)
}

fn description_body<'a>(
    module: &Name,
    declaration: &Name,
    owner: &'a ConstantInfo,
) -> Result<(bool, &'a Expr), ParserRegistrationError> {
    let ConstantInfo::Defn(definition) = owner else {
        return Err(owner_error(
            module,
            declaration,
            "parser description is not a safe definition",
        ));
    };
    if definition.safety != DefinitionSafety::Safe || !definition.base.level_params.is_empty() {
        return Err(owner_error(
            module,
            declaration,
            "parser description is unsafe, partial or polymorphic",
        ));
    }
    // The pin intentionally classifies by this spelling before unfolding the
    // TrailingParserDescr abbreviation. Normalizing it would reverse dispatch.
    let leading = match definition.base.type_.node() {
        ExprNode::Const { name: ty, levels }
            if levels.is_empty() && *ty == name(parsers::PARSER_DESCR_TYPE) =>
        {
            true
        }
        ExprNode::Const { name: ty, levels }
            if levels.is_empty() && *ty == name(parsers::TRAILING_PARSER_DESCR_TYPE) =>
        {
            false
        }
        _ => {
            return Err(owner_error(
                module,
                declaration,
                "owner is not of exact type ParserDescr or TrailingParserDescr; executable parsers are unsupported",
            ));
        }
    };
    Ok((leading, &definition.value))
}

fn checked_category(
    module: &Name,
    declaration: &Name,
    owner: &ConstantInfo,
) -> Result<(), ParserRegistrationError> {
    if matches!(owner, ConstantInfo::Defn(definition)
        if definition.safety == DefinitionSafety::Safe
            && definition.base.level_params.is_empty()
            && matches!(definition.base.type_.node(), ExprNode::Const { name: ty, levels }
                if levels.is_empty() && *ty == name("Lean.Parser.Category")))
    {
        Ok(())
    } else {
        Err(owner_error(
            module,
            declaration,
            "category owner is not a safe monomorphic Lean.Parser.Category definition",
        ))
    }
}
