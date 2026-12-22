//! Source executable attributes describe checked declarations; they never alter
//! logical bodies or authorize an unrecognised native symbol.
use super::*;
use crate::delaborator_tags::SourceTag;
use crate::externs::{ExternEntry, ExternTable};
use crate::implemented_by::ImplementedByTable;
use fln_env::constants::ConstantInfo;

const MAX_ATTRIBUTE_ITEMS: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Attribute {
    CSimp,
    ImplementedBy(Name),
    Extern(Vec<ExternEntry>),
    TaggedReturn,
    Unbox,
    NeverExtract,
    Delaborator(SourceTag),
    Coe,
    CoeDecl,
    MatchPattern,
    WeakSpecialize,
    NoSpecialize,
    Export(Name),
    SuggestFor(Vec<Name>),
    InheritDoc(Name),
    AppUnexpander(Name),
}

impl Attribute {
    /// Persistent plain tags do not replace or suppress a declaration's code.
    pub fn is_tag(&self) -> bool {
        matches!(
            self,
            Self::CSimp
                | Self::TaggedReturn
                | Self::Unbox
                | Self::NeverExtract
                | Self::Delaborator(_)
                | Self::Coe
                | Self::CoeDecl
                | Self::MatchPattern
                | Self::WeakSpecialize
                | Self::NoSpecialize
                | Self::Export(_)
                | Self::SuggestFor(_)
                | Self::InheritDoc(_)
                | Self::AppUnexpander(_)
        )
    }

    /// Unlike declaration-owned tags, the pin's coercion map permits registering
    /// an already imported function. The registration belongs to this module.
    pub fn permits_imported_target(&self) -> bool {
        matches!(self, Self::Coe)
    }
}

/// Mirror pinned `Lean/Compiler/ExportAttr.lean:15-22`: every component of an
/// `@[export ...]` symbol must be an ASCII identifier starting with an ASCII
/// letter (`Char.isAlpha`) followed by ASCII letters, digits, or `_`.
fn is_valid_cpp_id(segment: &str) -> bool {
    let mut chars = segment.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_alphabetic() && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

fn is_valid_cpp_name(name: &Name) -> bool {
    if name.is_anonymous() {
        return false;
    }
    let mut current = name.clone();
    for _ in 0..1024 {
        match current.leaf_view() {
            fln_core::name::LeafView::Anonymous => return true,
            fln_core::name::LeafView::Str(segment) if is_valid_cpp_id(segment) => {
                current = current.parent();
            }
            _ => return false,
        }
    }
    false
}

fn implemented_error(error: crate::implemented_by::ImplementedByError) -> NatDefinitionElabError {
    match error {
        crate::implemented_by::ImplementedByError::Limit => {
            failure(SourceInferenceError::ResourceLimit)
        }
        error => failure(SourceInferenceError::ImplementedByJournal(error)),
    }
}

fn extern_error(error: crate::externs::ExternError) -> NatDefinitionElabError {
    match error {
        crate::externs::ExternError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::ExternJournal(error)),
    }
}

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

fn invalid(reason: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::InvalidModifier { reason }
}

fn require_no_arguments(argument: &Syntax) -> Result<(), NatDefinitionElabError> {
    if !expect_null_args(argument, "attribute arguments")?.is_empty() {
        return Err(invalid("This attribute takes no arguments"));
    }
    Ok(())
}

fn tagged_return_error(error: crate::externs::tagged_return::Error) -> NatDefinitionElabError {
    match error {
        crate::externs::tagged_return::Error::Limit => failure(SourceInferenceError::ResourceLimit),
        crate::externs::tagged_return::Error::UnknownDeclaration(_) => {
            refused("tagged_return on an admitted declaration")
        }
        crate::externs::tagged_return::Error::Malformed => refused("a valid tagged_return journal"),
    }
}

pub(in crate::source) fn coe_decl_error(
    error: crate::coe_decl::CoeDeclError,
) -> NatDefinitionElabError {
    match error {
        crate::coe_decl::CoeDeclError::Limit => failure(SourceInferenceError::ResourceLimit),
        crate::coe_decl::CoeDeclError::UnknownDeclaration(_) => {
            refused("coe_decl on an admitted declaration")
        }
        crate::coe_decl::CoeDeclError::Malformed => refused("a valid coe_decl journal"),
    }
}

pub(in crate::source) fn match_pattern_error(
    error: crate::match_pattern::MatchPatternError,
) -> NatDefinitionElabError {
    use crate::match_pattern::MatchPatternError;
    match error {
        MatchPatternError::Limit => failure(SourceInferenceError::ResourceLimit),
        MatchPatternError::NotDefinition(_) => refused("match_pattern on an exposed definition"),
        MatchPatternError::UnknownDeclaration(_) => {
            refused("match_pattern on an admitted declaration")
        }
        MatchPatternError::Malformed => refused("a valid match_pattern journal"),
    }
}

/// Recognize only exact global attributes, retaining their source order.
pub(in crate::source) fn attribute(
    syntax: &Syntax,
) -> Result<Option<Attribute>, NatDefinitionElabError> {
    let instance = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let value = match &instance[1] {
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "simple"]) => {
            let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
                return Ok(None);
            };
            // Computed getters consume this tag inside the inductive's
            // with-block. It is invalid on an ordinary declaration.
            if val == &Name::from_components(["computed_field"]) {
                return Err(failure(SourceInferenceError::ComputedField(
                    crate::computed_fields::ComputedFieldError::MisplacedAttribute,
                )));
            }
            if val == &Name::from_components(["unbox"]) {
                require_no_arguments(argument)?;
                Attribute::Unbox
            } else if val == &Name::from_components(["tagged_return"]) {
                require_no_arguments(argument)?;
                Attribute::TaggedReturn
            } else if val == &Name::from_components(["never_extract"]) {
                expect_empty_null(argument, "never_extract without arguments")?;
                Attribute::NeverExtract
            } else if val == &Name::from_components(["match_pattern"]) {
                expect_empty_null(argument, "match_pattern without arguments")?;
                Attribute::MatchPattern
            } else if val == &Name::from_components(["coe"]) {
                // Before `Init.Notation` declares `syntax (name := Attr.coe) "coe" : attr`,
                // `fln-parse` emits `Attr.simple("coe", [])` (as in `Init/Data/Cast.lean`).
                expect_empty_null(argument, "coe without arguments")?;
                Attribute::Coe
            } else if val == &Name::from_components(["coe_decl"]) {
                expect_empty_null(argument, "coe_decl without arguments")?;
                Attribute::CoeDecl
            } else if val == &Name::from_components(["pp_using_anonymous_constructor"]) {
                require_no_arguments(argument)?;
                Attribute::Delaborator(SourceTag::AnonymousConstructor)
            } else if val == &Name::from_components(["pp_nodot"]) {
                require_no_arguments(argument)?;
                Attribute::Delaborator(SourceTag::NoDot)
            } else if val == &Name::from_components(["csimp"]) {
                expect_empty_null(argument, "csimp without arguments")?;
                Attribute::CSimp
            } else if val == &Name::from_components(["weak_specialize"]) {
                expect_empty_null(argument, "weak_specialize without arguments")?;
                Attribute::WeakSpecialize
            } else if val == &Name::from_components(["nospecialize"]) {
                expect_empty_null(argument, "nospecialize without arguments")?;
                Attribute::NoSpecialize
            } else if val == &Name::from_components(["inherit_doc"]) {
                let [Syntax::Ident { val, .. }] = expect_null_args(argument, "inherit_doc target")?
                else {
                    return Err(refused("one inherit_doc target declaration name"));
                };
                if val.is_anonymous() {
                    return Err(refused("a named inherit_doc target"));
                }
                Attribute::InheritDoc(val.clone())
            } else if val == &Name::from_components(["app_unexpander"]) {
                let [Syntax::Ident { val, .. }] =
                    expect_null_args(argument, "app_unexpander target")?
                else {
                    return Err(refused("one app_unexpander target declaration name"));
                };
                if val.is_anonymous() {
                    return Err(refused("a named app_unexpander target"));
                }
                Attribute::AppUnexpander(val.clone())
            } else if val == &Name::from_components(["suggest_for"]) {
                let [Syntax::Ident { val, .. }] = expect_null_args(argument, "suggest_for target")?
                else {
                    return Err(refused("one suggest_for target name"));
                };
                if val.is_anonymous() {
                    return Err(refused("a named suggest_for target"));
                }
                Attribute::SuggestFor(vec![val.clone()])
            } else if val == &Name::from_components(["implemented_by"]) {
                let [Syntax::Ident { val, .. }] =
                    expect_null_args(argument, "implemented_by target")?
                else {
                    return Err(refused("one implemented_by declaration name"));
                };
                if val.is_anonymous() {
                    return Err(refused("a named implemented_by target"));
                }
                Attribute::ImplementedBy(val.clone())
            } else {
                return Ok(None);
            }
        }
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "export"]) => {
            let [keyword, target] = args.as_slice() else {
                return Err(refused("export attribute"));
            };
            expect_atom(keyword, "export", "export attribute keyword")?;
            let Syntax::Ident { val, .. } = target else {
                return Err(refused("an export symbol name"));
            };
            if !is_valid_cpp_name(val) {
                return Err(refused("a valid C++ export symbol name"));
            }
            Attribute::Export(val.clone())
        }
        Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["Lean", "suggest_for"]) =>
        {
            let [keyword, targets] = args.as_slice() else {
                return Err(refused("suggest_for attribute"));
            };
            expect_atom(keyword, "suggest_for", "suggest_for attribute keyword")?;
            let targets = expect_null_args(targets, "suggest_for targets")?;
            if targets.is_empty() {
                return Err(refused("at least one suggest_for identifier"));
            }
            if targets.len() > MAX_ATTRIBUTE_ITEMS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let mut names = Vec::with_capacity(targets.len());
            for target in targets {
                let Syntax::Ident { val, .. } = target else {
                    return Err(refused("a suggest_for identifier"));
                };
                if val.is_anonymous() {
                    return Err(refused("a named suggest_for identifier"));
                }
                names.push(val.clone());
            }
            Attribute::SuggestFor(names)
        }
        Syntax::Node { kind, args, .. }
            if kind == &Name::from_components(["Lean", "Attr", "coe"]) =>
        {
            let [keyword] = args.as_slice() else {
                return Err(refused("coe without arguments"));
            };
            expect_atom(keyword, "coe", "coe attribute keyword")?;
            Attribute::Coe
        }
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "extern"]) => {
            let [keyword, entries] = args.as_slice() else {
                return Err(refused("extern attribute"));
            };
            expect_atom(keyword, "extern", "extern attribute keyword")?;
            let entries = expect_null_args(entries, "extern entries")?;
            if entries.len() > MAX_ATTRIBUTE_ITEMS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let mut values = Vec::new();
            if entries.is_empty() {
                values.push(ExternEntry::Adhoc {
                    backend: Name::from_components(["all"]),
                });
            }
            for entry in entries {
                let parts = expect_node(
                    entry,
                    &parser_kind(&["Attr", "externEntry"]),
                    3,
                    "extern entry",
                )?;
                let backend = match expect_null_args(&parts[0], "extern backend")? {
                    [] => Name::from_components(["all"]),
                    [Syntax::Ident { val, .. }] => val.clone(),
                    _ => return Err(refused("one extern backend")),
                };
                let inline = match expect_null_args(&parts[1], "extern entry kind")? {
                    [] => false,
                    [keyword] => {
                        expect_atom(keyword, "inline", "inline extern keyword")?;
                        true
                    }
                    _ => return Err(refused("an extern entry kind")),
                };
                let string = expect_node(
                    &parts[2],
                    &Name::from_components(["str"]),
                    1,
                    "extern string",
                )?;
                let [Syntax::Atom { val, .. }] = string else {
                    return Err(refused("an extern string literal"));
                };
                let Literal::Str(text) = decode_string(val)? else {
                    return Err(refused("an extern string literal"));
                };
                values.push(if inline {
                    ExternEntry::Inline {
                        backend,
                        pattern: text,
                    }
                } else {
                    ExternEntry::Standard {
                        backend,
                        symbol: text,
                    }
                });
            }
            Attribute::Extern(values)
        }
        _ => return Ok(None),
    };
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    if matches!(
        value,
        Attribute::Unbox
            | Attribute::TaggedReturn
            | Attribute::Delaborator(_)
            | Attribute::ImplementedBy(_)
            | Attribute::Extern(_)
    ) && let [kind] = expect_null_args(&scope[0], "attribute scope")?
        && ["local", "scoped"]
            .iter()
            .any(|key| kind.kind() == Some(&parser_kind(&["Term", key])))
    {
        return Err(invalid("This attribute must be global"));
    }
    expect_empty_null(&scope[0], "a global executable attribute")?;
    Ok(Some(value))
}

pub fn registrations(syntax: &Syntax) -> Result<Vec<Attribute>, NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(Vec::new());
    };
    if kind != &parser_kind(&["Command", "declaration"]) {
        return Ok(Vec::new());
    }
    let [modifiers, declaration] = args.as_slice() else {
        return Err(refused("a declaration"));
    };
    let modifiers = expect_node(
        modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    let mut rows = Vec::new();
    for syntax in visibility::attributes(&modifiers[1])? {
        if rows.len() >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if let Some(row) = attribute(syntax)? {
            rows.push(row);
        }
    }
    if !rows.is_empty()
        && ![
            "definition",
            "abbrev",
            "opaque",
            "axiom",
            "theorem",
            "instance",
        ]
        .iter()
        .any(|kind| declaration.kind() == Some(&parser_kind(&["Command", kind])))
        && !(rows.iter().all(Attribute::is_tag)
            && ["structure", "inductive", "classInductive"]
                .iter()
                .any(|kind| declaration.kind() == Some(&parser_kind(&["Command", kind]))))
    {
        return Err(refused("executable attributes on one admitted constant"));
    }
    Ok(rows)
}

/// Resolve a data declaration's own inline tags after its checked
/// inductive bundle has been admitted. Generated constructors and projections
/// do not acquire their type's tags.
pub fn data_registration(
    syntax: &Syntax,
    scope: &SourceScope,
) -> Result<Option<(Name, Vec<Attribute>)>, NatDefinitionElabError> {
    let rows = registrations(syntax)?;
    if rows.is_empty() {
        return Ok(None);
    }
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "data declaration",
    )?;
    let parts = if root[1].kind() == Some(&parser_kind(&["Command", "structure"])) {
        expect_node(
            &root[1],
            &parser_kind(&["Command", "structure"]),
            6,
            "data declaration",
        )?
    } else {
        super::super::inductive::command_parts(&root[1])?.1
    };
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "data declaration name",
    )?;
    let Syntax::Ident { val, .. } = &id[0] else {
        return Err(refused("a data declaration name"));
    };
    let name = scope
        .for_declaration(syntax)?
        .declaration_name(val)
        .map_err(|error| failure(SourceInferenceError::NameScope(error)))?;
    Ok(Some((name, rows)))
}

/// Parse standalone command attributes without weakening unknown-attribute refusal.
pub fn command(
    syntax: &Syntax,
    file_base: &Environment,
) -> Result<(Vec<Attribute>, Vec<Name>), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "attribute"]),
        5,
        "attribute command",
    )?;
    expect_atom(&parts[0], "attribute", "attribute keyword")?;
    expect_atom(&parts[1], "[", "attribute opener")?;
    expect_atom(&parts[3], "]", "attribute closer")?;
    let entries = expect_null_args(&parts[2], "attribute list")?;
    if entries.len() > MAX_ATTRIBUTE_ITEMS * 2 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if entries.is_empty() || entries.len() % 2 == 0 {
        return Err(refused("a nonempty attribute list"));
    }
    let mut rows = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if index % 2 == 0 {
            // Erasure has a separate parser node. Only a known persistent
            // tag can be rejected here. Other erasers may be implemented by
            // an extension and must stay outside this handler's capability.
            if let Syntax::Node { kind, args, .. } = entry
                && kind == &parser_kind(&["Command", "eraseAttr"])
                && let [minus, Syntax::Ident { val, .. }] = args.as_slice()
                && ["unbox", "pp_using_anonymous_constructor", "pp_nodot"]
                    .iter()
                    .any(|tag| val == &Name::from_components([*tag]))
            {
                expect_atom(minus, "-", "erase attribute")?;
                return Err(invalid("This attribute cannot be erased"));
            }
            let Some(row) = attribute(entry)? else {
                // Imported plugins can extend the registry. Only an empty
                // file base and a simple, argument-free name put a miss
                // within the seed census. A recognized but unsupported
                // attribute in the same list remains a capability stop.
                if file_base.is_empty()
                    && let Syntax::Node { args, .. } = entry
                    && let [_, Syntax::Node { kind, args, .. }] = args.as_slice()
                    && kind == &parser_kind(&["Attr", "simple"])
                    && let [Syntax::Ident { val, .. }, argument] = args.as_slice()
                    && expect_null_args(argument, "attribute arguments")?.is_empty()
                    && super::super::computed_fields::unknown_attribute(val)
                {
                    return Err(NatDefinitionElabError::UnknownAttribute(val.clone()));
                }
                return Err(refused("an executable attribute"));
            };
            rows.push(row);
        } else {
            expect_atom(entry, ",", "attribute separator")?;
        }
    }
    let names = expect_null_args(&parts[4], "attribute declarations")?;
    if names.len() > MAX_ATTRIBUTE_ITEMS {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let names = names
        .iter()
        .map(|name| {
            let Syntax::Ident { val, .. } = name else {
                return Err(refused("an attribute declaration name"));
            };
            Ok(val.clone())
        })
        .collect::<Result<Vec<_>, _>>()?;
    if names.is_empty() {
        return Err(refused("attribute declarations"));
    }
    Ok((rows, names))
}

/// Use the same namespace, private-name, alias and protected-name rules as
/// ordinary source elaboration, rather than guessing an exact global spelling.
pub fn resolve(
    environment: &Environment,
    scope: &SourceScope,
    requested: &Name,
) -> Result<Option<Name>, NatDefinitionElabError> {
    let aliases = AliasTable::read(environment).map_err(|error| match error {
        crate::aliases::AliasError::Limit => failure(SourceInferenceError::ResourceLimit),
        _ => failure(SourceInferenceError::Scope),
    })?;
    let protected = ProtectedNames::read(environment).map_err(|error| match error {
        crate::protected_names::ProtectedError::Limit => {
            failure(SourceInferenceError::ResourceLimit)
        }
        error => failure(SourceInferenceError::ProtectedJournal(error)),
    })?;
    scope
        .resolve_with_aliases(
            requested,
            |name| environment.contains(name),
            &aliases,
            &protected,
        )
        .map_err(|error| failure(SourceInferenceError::NameScope(error)))
}

/// Mirror pinned `Lean/Compiler/ExternAttr.lean:66-73`: standalone
/// `attribute [extern ...]` runs `compileDecls` on constructors and
/// non-theorem generated structure projections.
fn is_standalone_extern_target(
    environment: &Environment,
    declaration: &Name,
) -> Result<bool, NatDefinitionElabError> {
    match environment.find(declaration) {
        Some(ConstantInfo::Ctor(_)) => Ok(true),
        Some(ConstantInfo::Defn(definition)) => {
            let mut ticks = 0usize;
            crate::records::projection::generated_projection(environment, definition, || {
                ticks = ticks.saturating_add(1);
                if ticks > MAX_ATTRIBUTE_ITEMS {
                    Err(failure(SourceInferenceError::ResourceLimit))
                } else {
                    Ok(())
                }
            })
            .map(|projection| projection.is_some())
        }
        _ => Ok(false),
    }
}

pub fn apply(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    rows: &[Attribute],
    standalone: bool,
) -> Result<Environment, NatDefinitionElabError> {
    apply_inner(environment, scope, declaration, rows, standalone, None)
}

/// The pin's `implemented_by` attribute resolves its target `withoutExporting`.
/// The source world controls name visibility; the complete checked closure is
/// used only to validate exported metadata that may name hidden implementations.
pub struct PrivateImplementations<'a> {
    pub source: &'a Environment,
    pub complete: &'a Environment,
    pub scope: &'a SourceScope,
}

pub fn apply_with_private_implementations(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    rows: &[Attribute],
    implementations: PrivateImplementations<'_>,
) -> Result<Environment, NatDefinitionElabError> {
    apply_inner(
        environment,
        scope,
        declaration,
        rows,
        false,
        Some(implementations),
    )
}

fn apply_inner(
    environment: &Environment,
    scope: &SourceScope,
    declaration: &Name,
    rows: &[Attribute],
    standalone: bool,
    implementations: Option<PrivateImplementations<'_>>,
) -> Result<Environment, NatDefinitionElabError> {
    if standalone {
        let non_tag_count = rows.iter().filter(|row| !row.is_tag()).count();
        if non_tag_count > 0 {
            let already_bound = ExternTable::read(environment)
                .map_err(extern_error)?
                .get(declaration)
                .is_some()
                || ImplementedByTable::read(environment)
                    .map_err(implemented_error)?
                    .get(declaration)
                    .is_some();
            let valid_initial = non_tag_count == 1
                && !already_bound
                && rows
                    .iter()
                    .filter(|row| !row.is_tag())
                    .all(|row| match row {
                        Attribute::ImplementedBy(_) => {
                            matches!(environment.find(declaration), Some(ConstantInfo::Axiom(_)))
                        }
                        Attribute::Extern(_) => false,
                        _ => true,
                    });
            let valid_extern = non_tag_count == 1
                && !already_bound
                && rows
                    .iter()
                    .filter(|row| !row.is_tag())
                    .all(|row| matches!(row, Attribute::Extern(_)))
                && is_standalone_extern_target(environment, declaration)?;
            if !valid_initial && !valid_extern {
                // The pin has already generated a definition's IR before a standalone
                // update; a final journal cannot reconstruct that time-dependent state.
                return Err(refused(
                    "initial standalone implemented_by on a bodyless axiom or extern on a constructor/projection without an executable binding",
                ));
            }
        }
    }
    let mut result = environment.clone();
    for row in rows {
        result = match row {
            Attribute::CSimp => {
                if scope.private_module.is_some() && SourceScope::is_private_name(declaration) {
                    return Err(refused("a public csimp theorem in a module"));
                }
                crate::csimp::register(&result, declaration).map_err(|error| match error {
                    crate::csimp::Error::Limit => failure(SourceInferenceError::ResourceLimit),
                    crate::csimp::Error::InvalidEquation => refused(
                        "a csimp constant replacement theorem with matching universe parameters",
                    ),
                    crate::csimp::Error::Malformed => refused("a valid csimp journal"),
                })?
            }
            Attribute::ImplementedBy(requested) => {
                let (lookup, target_scope) = implementations
                    .as_ref()
                    .map_or((&result, scope), |private| (private.source, private.scope));
                let target = resolve(lookup, target_scope, requested)?.ok_or_else(|| {
                    failure(SourceInferenceError::ImplementedByJournal(
                        crate::implemented_by::ImplementedByError::UnknownDeclaration(
                            requested.clone(),
                        ),
                    ))
                })?;
                match &implementations {
                    Some(private) => crate::implemented_by::register_projected(
                        &result,
                        private.complete,
                        declaration,
                        &target,
                    ),
                    None => crate::implemented_by::register(&result, declaration, &target),
                }
                .map_err(implemented_error)?
            }
            Attribute::Extern(entries) => {
                let registered = crate::externs::register(&result, declaration, entries.clone())
                    .map_err(extern_error)?;
                if standalone {
                    // ExternAttr.afterSet compiles constructors/projections at
                    // this position in the attribute list, before later tags.
                    if crate::externs::tagged_return::read(&registered)
                        .map_err(tagged_return_error)?
                        .contains(declaration)
                        && is_scalar_return_type(&registered, declaration)?
                    {
                        return Err(invalid("tagged_return requires a non-scalar return type"));
                    }
                    crate::externs::tagged_return::record_compilation(&registered, declaration)
                        .map_err(tagged_return_error)?
                } else {
                    registered
                }
            }
            Attribute::Unbox => {
                crate::unbox::register(&result, declaration).map_err(|error| match error {
                    crate::unbox::UnboxError::Limit => failure(SourceInferenceError::ResourceLimit),
                    crate::unbox::UnboxError::NotInductive(_) => {
                        invalid("unbox can only be added to inductive types")
                    }
                    crate::unbox::UnboxError::RecursiveInductive(_) => {
                        invalid("unbox does not support recursive inductive types")
                    }
                    crate::unbox::UnboxError::UnknownDeclaration(_) => {
                        refused("unbox on an admitted declaration")
                    }
                    crate::unbox::UnboxError::Malformed => refused("a valid unbox journal"),
                })?
            }
            Attribute::NeverExtract => crate::never_extract::register(&result, declaration)
                .map_err(|error| match error {
                    crate::never_extract::NeverExtractError::Limit => {
                        failure(SourceInferenceError::ResourceLimit)
                    }
                    crate::never_extract::NeverExtractError::UnknownDeclaration(_) => {
                        refused("never_extract on an admitted declaration")
                    }
                    crate::never_extract::NeverExtractError::Malformed => {
                        refused("a valid never_extract journal")
                    }
                })?,
            Attribute::MatchPattern => {
                // Public validation uses the exporting view at the pin. The
                // implementation's access to a hidden public body cannot make
                // it an exported pattern rule.
                if !standalone && scope.exports_declaration() && !scope.expose_definitions {
                    return Err(refused("match_pattern on an exposed public definition"));
                }
                crate::match_pattern::register(&result, declaration).map_err(match_pattern_error)?
            }
            Attribute::Delaborator(kind) => {
                crate::delaborator_tags::register_source(&result, *kind, declaration).map_err(
                    |error| match error {
                        crate::delaborator_tags::DelaboratorTagError::Limit => {
                            failure(SourceInferenceError::ResourceLimit)
                        }
                        crate::delaborator_tags::DelaboratorTagError::UnknownDeclaration(_) => {
                            refused("a delaborator tag on an admitted declaration")
                        }
                        _ => refused("a valid delaborator tag journal"),
                    },
                )?
            }
            Attribute::Coe => {
                crate::delaborator_tags::coercions::register_source(&result, declaration).map_err(
                    |error| match error {
                        crate::delaborator_tags::DelaboratorTagError::Limit => {
                            failure(SourceInferenceError::ResourceLimit)
                        }
                        crate::delaborator_tags::DelaboratorTagError::UnknownDeclaration(_) => {
                            refused("coe on an admitted declaration")
                        }
                        crate::delaborator_tags::DelaboratorTagError::NoExplicitArgument(_) => {
                            refused("coe on a declaration with an explicit argument")
                        }
                        crate::delaborator_tags::DelaboratorTagError::UnsupportedTelescope(_) => {
                            refused("a supported coercion function telescope")
                        }
                        _ => refused("a valid coercion delaborator journal"),
                    },
                )?
            }
            Attribute::CoeDecl => {
                crate::coe_decl::register(&result, declaration).map_err(coe_decl_error)?
            }
            Attribute::TaggedReturn => {
                crate::externs::tagged_return::register(&result, declaration)
                    .map_err(tagged_return_error)?
            }
            Attribute::WeakSpecialize
            | Attribute::NoSpecialize
            | Attribute::Export(_)
            | Attribute::SuggestFor(_) => {
                if !result.contains(declaration) {
                    return Err(refused(
                        "an admitted declaration for compiler/hint attribute",
                    ));
                }
                result
            }
            Attribute::InheritDoc(target) => {
                if !result.contains(declaration) {
                    return Err(refused("an admitted declaration for inherit_doc"));
                }
                if resolve(&result, scope, target)?.is_none() {
                    return Err(refused("a known inherit_doc target declaration"));
                }
                result
            }
            Attribute::AppUnexpander(target) => {
                let Some(ConstantInfo::Defn(defn)) = result.find(declaration) else {
                    return Err(refused("a definition for app_unexpander"));
                };
                if defn.base.type_
                    != Expr::const_(
                        Name::from_components(["Lean", "PrettyPrinter", "Unexpander"]),
                        Vec::new(),
                    )
                {
                    return Err(refused("a Lean.PrettyPrinter.Unexpander definition"));
                }
                if resolve(&result, scope, target)?.is_none() {
                    return Err(refused("a known app_unexpander target declaration"));
                }
                result
            }
        };
    }
    // Every registration validates its signature/payload, including overwritten
    // rows. Cycles concern the final map after applying the complete list.
    ImplementedByTable::read(&result).map_err(implemented_error)?;
    let externs = ExternTable::read(&result).map_err(extern_error)?;
    if !standalone
        && rows
            .iter()
            .any(|row| matches!(row, Attribute::TaggedReturn))
        && matches!(
            result.find(declaration),
            Some(ConstantInfo::Defn(_) | ConstantInfo::Opaque(_))
        )
    {
        let noncomputable = crate::noncomputable::read(&result).map_err(|error| match error {
            crate::noncomputable::NoncomputableError::Limit => {
                failure(SourceInferenceError::ResourceLimit)
            }
            error => failure(SourceInferenceError::NoncomputableJournal(error)),
        })?;
        if !noncomputable.contains(declaration) {
            // Mirror pinned `Lean/Compiler/LCNF/ToImpure.lean:315-325`:
            // during compilation of computable `def`/`opaque` declarations,
            // `@[tagged_return]` requires `@[extern]` and a non-scalar lowered
            // return type.
            if externs.get(declaration).is_none() {
                return Err(invalid(
                    "tagged_return is only valid for extern declarations",
                ));
            }
            if is_scalar_return_type(&result, declaration)? {
                return Err(invalid("tagged_return requires a non-scalar return type"));
            }
        }
    }
    if !standalone
        && rows.iter().any(|row| matches!(row, Attribute::Extern(_)))
        && matches!(
            result.find(declaration),
            Some(ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) | ConstantInfo::Axiom(_))
        )
    {
        let noncomputable = crate::noncomputable::read(&result).map_err(|error| match error {
            crate::noncomputable::NoncomputableError::Limit => {
                failure(SourceInferenceError::ResourceLimit)
            }
            error => failure(SourceInferenceError::NoncomputableJournal(error)),
        })?;
        if !noncomputable.contains(declaration) {
            // Declaration attributes finish before the pin compiles its body;
            // later standalone tags cannot revise this frozen ABI contract.
            result = crate::externs::tagged_return::record_compilation(&result, declaration)
                .map_err(tagged_return_error)?;
        }
    }
    Ok(result)
}

fn is_prop_or_type_field(
    environment: &Environment,
    field: &Expr,
) -> Result<bool, NatDefinitionElabError> {
    let mut cursor = field;
    let mut steps = 0usize;
    loop {
        if steps >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        steps += 1;
        match cursor.node() {
            ExprNode::ForallE { body, .. } => cursor = body,
            ExprNode::MData { expr, .. } => cursor = expr,
            _ => break,
        }
    }
    if matches!(cursor.node(), ExprNode::Sort { .. }) {
        return Ok(true);
    }
    let mut head = cursor;
    steps = 0;
    loop {
        if steps >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        steps += 1;
        match head.node() {
            ExprNode::App { f, .. } => head = f,
            ExprNode::MData { expr, .. } => head = expr,
            _ => break,
        }
    }
    let ExprNode::Const { name, .. } = head.node() else {
        return Ok(false);
    };
    let Some(info) = environment.find(name) else {
        return Ok(false);
    };
    let mut result = &info.constant_val().type_;
    steps = 0;
    loop {
        if steps >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        steps += 1;
        match result.node() {
            ExprNode::ForallE { body, .. } => result = body,
            ExprNode::MData { expr, .. } => result = expr,
            _ => break,
        }
    }
    Ok(matches!(result.node(), ExprNode::Sort { level } if level.is_zero()))
}

fn is_scalar_return_type(
    environment: &Environment,
    declaration: &Name,
) -> Result<bool, NatDefinitionElabError> {
    const SCALAR_TYPES: &[&str] = &[
        "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize",
        "Float", "Float32", "Bool", "Char",
    ];
    let Some(info) = environment.find(declaration) else {
        return Ok(false);
    };
    let mut current = info.constant_val().type_.clone();
    let mut steps = 0usize;
    loop {
        if steps >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        steps += 1;
        match current.node() {
            ExprNode::ForallE { body, .. } => current = body.clone(),
            ExprNode::MData { expr, .. } => current = expr.clone(),
            _ => break,
        }
    }

    let mut visited = std::collections::BTreeSet::new();
    for _ in 0..64 {
        let mut head = &current;
        let mut args = Vec::new();
        steps = 0;
        loop {
            if steps >= MAX_ATTRIBUTE_ITEMS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            steps += 1;
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(a.clone());
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        args.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        if SCALAR_TYPES
            .iter()
            .any(|scalar| *name == Name::from_components([*scalar]))
        {
            return Ok(true);
        }
        if !visited.insert(name.clone()) {
            return Ok(false);
        }
        match environment.find(name) {
            Some(ConstantInfo::Defn(defn)) => {
                let mut body = &defn.value;
                let mut lams = 0usize;
                steps = 0;
                loop {
                    if steps >= MAX_ATTRIBUTE_ITEMS {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    steps += 1;
                    match body.node() {
                        ExprNode::Lam { body: inner, .. } => {
                            lams += 1;
                            body = inner;
                        }
                        ExprNode::MData { expr, .. } => body = expr,
                        _ => break,
                    }
                }
                if let ExprNode::BVar { idx } = body.node()
                    && let Ok(idx) = usize::try_from(*idx)
                    && idx < lams
                    && let Some(arg) = args.get(lams - 1 - idx)
                {
                    current = arg.clone();
                    continue;
                }
                if !body.has_loose_bvars() {
                    current = body.clone();
                    continue;
                }
                return Ok(false);
            }
            Some(ConstantInfo::Induct(inductive)) => {
                if inductive.num_params == 0
                    && inductive.num_indices == 0
                    && inductive.ctors.len() >= 2
                    && inductive.ctors.len() <= u32::MAX as usize
                    && inductive.ctors.iter().all(|ctor_name| {
                        matches!(
                            environment.find(ctor_name),
                            Some(ConstantInfo::Ctor(ctor)) if ctor.num_fields == 0
                        )
                    })
                {
                    return Ok(true);
                }
                // Mirror `Lean/Compiler/LCNF/ToImpureType.lean:152-158`:
                // a non-recursive 1-constructor structure with exactly one
                // relevant (non-Prop, non-Sort) field lowers to that field's type.
                if !inductive.is_rec
                    && inductive.num_indices == 0
                    && inductive.ctors.len() == 1
                    && let Some(ConstantInfo::Ctor(ctor)) = environment.find(&inductive.ctors[0])
                {
                    let num_params = usize::try_from(inductive.num_params).unwrap_or(usize::MAX);
                    let mut ctor_ty = &ctor.base.type_;
                    let mut binder_idx = 0usize;
                    let mut relevant_field: Option<(usize, Expr)> = None;
                    let mut relevant_count = 0usize;
                    steps = 0;
                    loop {
                        if steps >= MAX_ATTRIBUTE_ITEMS {
                            return Err(failure(SourceInferenceError::ResourceLimit));
                        }
                        steps += 1;
                        match ctor_ty.node() {
                            ExprNode::MData { expr, .. } => ctor_ty = expr,
                            ExprNode::ForallE {
                                binder_type, body, ..
                            } => {
                                if binder_idx >= num_params
                                    && !is_prop_or_type_field(environment, binder_type)?
                                {
                                    relevant_count += 1;
                                    if relevant_count > 1 {
                                        break;
                                    }
                                    relevant_field =
                                        Some((binder_idx - num_params, binder_type.clone()));
                                }
                                binder_idx += 1;
                                ctor_ty = body;
                            }
                            _ => break,
                        }
                    }
                    if relevant_count == 1
                        && let Some((field_pos, field_ty)) = relevant_field
                    {
                        if let ExprNode::BVar { idx } = field_ty.node()
                            && let Ok(idx) = usize::try_from(*idx)
                            && idx >= field_pos
                            && idx - field_pos < num_params
                            && let Some(arg) = args.get(num_params - 1 - (idx - field_pos))
                        {
                            current = arg.clone();
                            continue;
                        }
                        if !field_ty.has_loose_bvars() {
                            current = field_ty;
                            continue;
                        }
                    }
                }
                return Ok(false);
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}
