//! Receipt-bound source parser data for physical module publication.
//!
//! The append-only native journal or a live checked parser receipt supplies
//! imported descriptions, including aliases whose public declaration is an
//! axiom. The exact predecessor prefix and receipt interfaces are checked
//! before collecting that data. The owned suffix
//! additionally needs the source driver's complete-parser marker and the
//! independently admitted private definition/public signature pair.

use super::*;
use fln_core::expr::Expr;
use fln_core::name::LeafView;
use fln_env::constants::{ConstantInfo, ConstantVal, DefinitionSafety};
use fln_olean::source_extensions::parsers::{PARSER_DESCR_TYPE, TRAILING_PARSER_DESCR_TYPE};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::source_check) struct ArtifactCategory {
    pub category: Name,
    pub declaration: Name,
    pub behavior: IdentBehavior,
    pub quotation: Name,
}

#[derive(Debug, Default)]
pub(in crate::source_check) struct ArtifactParserData {
    pub own: NativeSyntaxModule,
    /// Exact checked MacroM producers, separately keyed from pure parser data.
    pub own_macros: Vec<super::super::SourceMacroDefinition>,
    /// Category commands in source order, identified by their checked quotation
    /// parser's position among the owned declarations. Journal category rows
    /// alone are sorted by name and cannot establish that chronology.
    pub own_categories: Vec<ArtifactCategory>,
    pub imported_descriptions: BTreeMap<Name, SyntaxDecl>,
    /// Static executable dependencies of flattened physical aliases. These
    /// edges survive data reduction so later source overrides cannot make
    /// inlining silently differ from the imported implementation.
    pub imported_code_dependencies: BTreeMap<Name, BTreeSet<Name>>,
    pub all_meta_names: BTreeSet<Name>,
    /// Work and bytes attributable to the owned suffix. The full scan, including
    /// predecessor comparisons and physical imports, is independently bounded.
    pub work: usize,
    pub bytes: usize,
}

#[derive(Clone, Copy)]
pub(in crate::source_check) struct ParserArtifactLimits {
    pub work: usize,
    pub bytes: usize,
}

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

struct Meter {
    work: usize,
    bytes: usize,
    max_work: usize,
    max_bytes: usize,
}

impl Meter {
    fn new(max_work: usize, max_bytes: usize) -> Self {
        Self {
            work: 0,
            bytes: 0,
            max_work,
            max_bytes: max_bytes.min(MAX_BYTES),
        }
    }

    fn charge(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.work = self
            .work
            .checked_add(amount)
            .filter(|work| *work <= self.max_work)
            .ok_or_else(|| limit("source parser artifact work", self.max_work))?;
        Ok(())
    }

    /// The owned suffix must fit both the rest of this scan and the remaining
    /// source graph budget. Never debit the graph for scanning imports again.
    fn owned_suffix(&self, remaining: ParserArtifactLimits) -> Self {
        Self::new(
            remaining.work.min(self.max_work - self.work),
            remaining.bytes.min(self.max_bytes - self.bytes),
        )
    }

    fn payload(&mut self, size: usize) -> Result<(), EngineExecutionError> {
        if size > MAX_ROW_BYTES {
            return Err(limit("native grammar journal entry bytes", MAX_ROW_BYTES));
        }
        self.bytes = self
            .bytes
            .checked_add(size)
            .filter(|bytes| *bytes <= self.max_bytes)
            .ok_or_else(|| limit("source parser artifact bytes", self.max_bytes))?;
        // Meter every input byte before invoking the lossless structural codec.
        self.charge(size.saturating_add(1))
    }

    fn macro_limits(&self) -> super::super::MacroDeclarationLimits {
        super::super::MacroDeclarationLimits {
            max_nodes: self.max_work.saturating_sub(self.work),
            max_depth: 64,
            max_bytes: self.max_bytes.saturating_sub(self.bytes),
        }
    }

    fn macro_usage(
        &mut self,
        usage: super::super::macros::Usage,
    ) -> Result<(), EngineExecutionError> {
        self.charge(usage.work)?;
        self.bytes = self
            .bytes
            .checked_add(usage.bytes)
            .filter(|bytes| *bytes <= self.max_bytes)
            .ok_or_else(|| limit("source macro artifact bytes", self.max_bytes))?;
        Ok(())
    }

    fn structural_name(&mut self, name: &Name) -> Result<(), EngineExecutionError> {
        let mut current = name.clone();
        let mut depth = 0;
        while !current.is_anonymous() {
            self.charge(1)?;
            if depth >= 64 {
                return Err(limit("source parser artifact name depth", 64));
            }
            if current.component_overflowed() {
                return Err(unsupported(
                    "an unrepresentable source parser artifact name",
                ));
            }
            if let LeafView::Str(text) = current.leaf_view() {
                self.charge(text.len())?;
            }
            current = current.parent();
            depth += 1;
        }
        Ok(())
    }

    fn description(
        &mut self,
        declaration: &SyntaxDecl,
    ) -> Result<BTreeSet<Name>, EngineExecutionError> {
        self.structural_name(&declaration.module)?;
        self.structural_name(&declaration.decl)?;
        let mut dependencies = BTreeSet::new();
        if let Some(category) = &declaration.category {
            self.category(category, &mut dependencies)?;
        }
        if let Some(scope) = &declaration.scope {
            self.structural_name(scope)?;
        }
        let mut pending = vec![(&declaration.descr, 0usize)];
        while let Some((descr, depth)) = pending.pop() {
            self.charge(1)?;
            if depth >= 64 {
                return Err(limit("source parser artifact description depth", 64));
            }
            match descr {
                Descr::Const(value) => self.structural_name(value)?,
                Descr::Cat(value, _) => self.category(value, &mut dependencies)?,
                Descr::Parser(target) => {
                    self.structural_name(target)?;
                    dependencies.insert(target.clone());
                }
                Descr::Unary(value, body) | Descr::NodeWithAntiquot(_, value, body) => {
                    self.structural_name(value)?;
                    pending.push((body, depth + 1));
                    if let Descr::NodeWithAntiquot(text, _, _) = descr {
                        self.charge(text.len())?;
                    }
                }
                Descr::Binary(value, left, right) => {
                    self.structural_name(value)?;
                    pending.push((right, depth + 1));
                    pending.push((left, depth + 1));
                }
                Descr::Node { kind, body, .. } | Descr::TrailingNode { kind, body, .. } => {
                    self.structural_name(kind)?;
                    pending.push((body, depth + 1));
                }
                Descr::Symbol(text) | Descr::NonReservedSymbol(text, _) => {
                    self.charge(text.len())?;
                }
                Descr::SepBy {
                    item,
                    separator,
                    parser,
                    ..
                } => {
                    self.charge(separator.len())?;
                    pending.push((parser, depth + 1));
                    pending.push((item, depth + 1));
                }
                Descr::UnicodeSymbol(text, ascii, _) => {
                    self.charge(text.len().saturating_add(ascii.len()))?;
                }
            }
        }
        Ok(dependencies)
    }

    fn category(
        &mut self,
        category: &Name,
        dependencies: &mut BTreeSet<Name>,
    ) -> Result<(), EngineExecutionError> {
        self.structural_name(category)?;
        if !fln_parse::builtin_table::reference_builtin_parser_table()
            .categories
            .contains_key(category)
        {
            let owner = super::super::categories::owner(category);
            self.structural_name(&owner)?;
            dependencies.insert(owner);
        }
        Ok(())
    }
}

enum Row {
    Usage {
        module: bool,
        complete: bool,
    },
    Parser {
        declaration: SyntaxDecl,
        module: bool,
        pure: bool,
    },
    Category {
        category: Name,
        behavior: IdentBehavior,
    },
    Macro(super::super::SourceMacroDefinition, u32),
    Other,
}

#[derive(Default)]
struct Categories {
    seen: BTreeSet<Name>,
    pending: BTreeMap<Name, IdentBehavior>,
}

impl Categories {
    fn register(
        &mut self,
        category: Name,
        behavior: IdentBehavior,
        meter: &mut Meter,
    ) -> Result<Name, EngineExecutionError> {
        meter.structural_name(&category)?;
        let declaration = super::super::categories::owner(&category);
        meter.structural_name(&declaration)?;
        if !matches!(category.leaf_view(), LeafView::Str(_)) || !self.seen.insert(category.clone())
        {
            return Err(unsupported(
                "duplicate or unnamed source parser artifact categories",
            ));
        }
        self.pending.insert(category, behavior);
        Ok(declaration)
    }

    fn quotation(
        &mut self,
        declaration: &SyntaxDecl,
    ) -> Result<Option<ArtifactCategory>, EngineExecutionError> {
        let Some(category) = super::super::categories::quotation_category(declaration) else {
            return Ok(None);
        };
        let behavior = self.pending.remove(&category).ok_or_else(|| {
            unsupported("a category quotation without its own earlier category journal row")
        })?;
        Ok(Some(ArtifactCategory {
            declaration: super::super::categories::owner(&category),
            category,
            behavior,
            quotation: declaration.decl.clone(),
        }))
    }

    fn complete(&self) -> Result<(), EngineExecutionError> {
        if self.pending.is_empty() {
            Ok(())
        } else {
            Err(unsupported(
                "a source parser artifact category without its exact quotation",
            ))
        }
    }
}

/// Decode one bounded journal row using the same codec, structural Names and
/// description ordinal checks as native source replay. This evaluates no code.
fn row(payload: &[u8], meter: &mut Meter) -> Result<Row, EngineExecutionError> {
    meter.payload(payload.len())?;
    let rest = payload.strip_prefix(MAGIC).ok_or_else(malformed)?;
    let (length, rest) = rest.split_at_checked(8).ok_or_else(malformed)?;
    let length = usize::try_from(u64::from_le_bytes(
        length.try_into().map_err(|_| malformed())?,
    ))
    .map_err(|_| malformed())?;
    let (source, dump) = rest.split_at_checked(length).ok_or_else(malformed)?;
    let trees = pin_syntax::read(std::str::from_utf8(dump).map_err(|_| malformed())?, source)
        .map_err(|_| malformed())?;
    if !trees.messages.is_empty() || !trees.commands.is_empty() {
        return Err(malformed());
    }
    if trees.header.kind() == Some(&Name::str(name(), "usage")) {
        let (module, complete) = match children(&trees.header, "usage")? {
            [module] => (as_bool(module)?, false),
            [module, complete] => (as_bool(module)?, as_bool(complete)?),
            _ => return Err(malformed()),
        };
        if complete && !module {
            return Err(malformed());
        }
        return Ok(Row::Usage { module, complete });
    }
    if trees.header.kind() == Some(&Name::str(name(), "moduleMacro")) {
        if !source.is_empty() {
            return Err(malformed());
        }
        let (definition, height) = decode_macro(&trees.header)?;
        let usage = super::super::macros::validate_shape(&definition, meter.macro_limits())?;
        meter.macro_usage(usage)?;
        return Ok(Row::Macro(definition, height));
    }
    let module = trees.header.kind() == Some(&Name::str(name(), "moduleParser"));
    if module || trees.header.kind() == Some(&Name::str(name(), "declaration")) {
        let [
            owner,
            declaration,
            category,
            leading,
            priority,
            scope,
            descr,
            rules,
        ] = children(
            &trees.header,
            if module {
                "moduleParser"
            } else {
                "declaration"
            },
        )?
        else {
            return Err(malformed());
        };
        let pure = children(rules, "rules")?.is_empty() && source.is_empty();
        if !pure {
            // Older/non-pure predecessor journals remain readable as data.
            // Their rule programs acquire no physical export authority here.
            let _ = decode_rules(rules)?;
        }
        return Ok(Row::Parser {
            declaration: SyntaxDecl {
                module: as_name(owner)?,
                decl: as_name(declaration)?,
                category: as_optional_name(category)?,
                leading: as_bool(leading)?,
                priority: as_u32(priority)?,
                scope: as_optional_name(scope)?,
                descr: descriptions::decode(descr)?,
            },
            module,
            pure,
        });
    }
    let module_category = trees.header.kind() == Some(&Name::str(name(), "moduleCategory"));
    if let Ok([category, behavior]) = children(
        &trees.header,
        if module_category {
            "moduleCategory"
        } else {
            "category"
        },
    ) {
        let category = as_name(category)?;
        let behavior = match as_u32(behavior)? {
            0 => IdentBehavior::Default,
            1 => IdentBehavior::Symbol,
            2 => IdentBehavior::Both,
            _ => return Err(malformed()),
        };
        if module_category {
            if !source.is_empty() {
                return Err(malformed());
            }
            return Ok(Row::Category { category, behavior });
        }
        return Ok(Row::Other);
    }
    if let Ok([kind, rules]) = children(&trees.header, "macroRules") {
        let _ = as_name(kind)?;
        let _ = decode_rules(rules)?;
        return Ok(Row::Other);
    }
    Err(malformed())
}

fn signature<'a>(
    environment: &'a Environment,
    declaration: &SyntaxDecl,
) -> Result<&'a ConstantVal, EngineExecutionError> {
    let base = match environment.find(&declaration.decl) {
        Some(ConstantInfo::Axiom(value)) if !value.is_unsafe => &value.base,
        Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Safe => &value.base,
        _ => {
            return Err(unsupported(
                "a native meta parser without an admitted safe signature",
            ));
        }
    };
    let expected = Expr::const_(
        Name::from_components(
            if declaration.leading {
                PARSER_DESCR_TYPE
            } else {
                TRAILING_PARSER_DESCR_TYPE
            }
            .split('.'),
        ),
        Vec::new(),
    );
    if base.name != declaration.decl || !base.level_params.is_empty() || base.type_ != expected {
        return Err(unsupported(
            "a native meta parser with an incompatible admitted signature",
        ));
    }
    Ok(base)
}

/// Imported syntax can be opaque in the public source world. The receipt
/// binds its parser identity and module; compare the visible checked interface
/// and any exposed body against the implementation used when parsing the rule.
pub(in crate::source_check::grammar) fn bind_public_macro_key(
    key: &SyntaxDecl,
    private: &Environment,
    public: &Environment,
) -> Result<(), EngineExecutionError> {
    let actual = signature(private, key)?;
    if !super::super::macros::registration_key(key)
        || signature(public, key)? != actual
        || matches!(public.find(&key.decl), Some(ConstantInfo::Defn(visible))
            if !matches!(private.find(&key.decl), Some(ConstantInfo::Defn(checked)) if checked == visible))
    {
        return Err(unsupported(
            "a source macro registration key unavailable through public imports",
        ));
    }
    Ok(())
}

fn root_is_valid(declaration: &SyntaxDecl) -> bool {
    if declaration.module.is_anonymous()
        || declaration.decl.is_anonymous()
        || declaration.scope.as_ref().is_some_and(Name::is_anonymous)
    {
        return false;
    }
    if super::super::categories::quotation_category(declaration).is_some() {
        return true;
    }
    match (
        &declaration.category,
        declaration.leading,
        &declaration.descr,
    ) {
        (Some(category), true, Descr::Node { kind, .. })
        | (Some(category), false, Descr::TrailingNode { kind, .. }) => {
            !category.is_anonymous() && kind == &declaration.decl
        }
        (None, true, Descr::NodeWithAntiquot(_, kind, _)) => {
            declaration.scope.is_none() && kind == &declaration.decl
        }
        (None, true, choice) => {
            declaration.scope.is_none()
                && (choice.is_parser_choice(false) || choice.is_parser_choice(true))
        }
        _ => false,
    }
}

fn category_signature<'a>(
    environment: &'a Environment,
    category: &Name,
) -> Result<&'a ConstantVal, EngineExecutionError> {
    let expected = super::super::categories::definition(
        category,
        environment,
        super::super::declarations::Limits::default(),
    )?;
    match environment.find(&expected.base.name) {
        Some(ConstantInfo::Axiom(value)) if !value.is_unsafe && value.base == expected.base => {
            Ok(&value.base)
        }
        Some(ConstantInfo::Defn(value)) if *value == expected => Ok(&value.base),
        _ => Err(unsupported(
            "a source artifact category without its exact checked marker interface",
        )),
    }
}

/// The caller obtains this complete projection from a live FileSession, whose
/// RegisteredParsers receipt checked import membership and every dependency
/// against the original engine. Rebind its category interfaces to this exact
/// predecessor; an environment containing same-named constants alone is not
/// sufficient. Parser aliases are bound separately below, with the static
/// executable dependencies retained by their checked receipt.
fn physical_categories(
    physical: Option<&fln_parse::extensions::ImportedSyntaxModule>,
    base: &Environment,
    private: &Environment,
    result: &mut ArtifactParserData,
    meter: &mut Meter,
) -> Result<(), EngineExecutionError> {
    use fln_parse::extensions::ImportedSyntaxEntry;
    let Some(physical) = physical else {
        return Ok(());
    };
    for entry in &physical.entries {
        meter.charge(1)?;
        let ImportedSyntaxEntry::Category {
            scope,
            category,
            declaration,
            ..
        } = entry
        else {
            continue;
        };
        meter.structural_name(category)?;
        meter.structural_name(declaration)?;
        if scope.is_some() || *declaration != super::super::categories::owner(category) {
            return Err(unsupported(
                "source category artifacts require global canonical imported category owners",
            ));
        }
        if category_signature(base, category)? != category_signature(private, category)? {
            return Err(malformed());
        }
        if !result.all_meta_names.insert(declaration.clone()) {
            return Err(unsupported("duplicate physical source category imports"));
        }
    }
    Ok(())
}

/// A receipt alias may be represented by its exact checked body or by the
/// independently admitted public signature. A different safe definition with
/// the same type is not the implementation that supplied the flattened value.
pub(in crate::source_check::grammar) fn bind_physical_alias<'a>(
    environment: &'a Environment,
    name: &Name,
    alias: &crate::imported_parsers::SourceParserAlias,
) -> Result<&'a ConstantVal, EngineExecutionError> {
    let declaration = alias.declaration().as_ref();
    let owner = alias.owner();
    if &declaration.decl != name
        || declaration.category.is_some()
        || !declaration.leading
        || declaration.scope.is_some()
        || !root_is_valid(declaration)
        || owner.safety != DefinitionSafety::Safe
    {
        return Err(unsupported(
            "a physical source parser alias without its exact identity",
        ));
    }
    let actual = signature(environment, declaration)?;
    if actual != &owner.base
        || matches!(environment.find(name), Some(ConstantInfo::Defn(value)) if value != owner)
    {
        return Err(unsupported(
            "a physical source parser alias differs from its checked implementation",
        ));
    }
    Ok(actual)
}

/// A physical parser key keeps the checked implementation in its receipt;
/// its public logical view can independently expose the matching safe axiom.
pub(in crate::source_check::grammar) fn bind_physical_rule_key<'a>(
    environment: &'a Environment,
    name: &Name,
    key: &crate::imported_parsers::SourceParserKey,
) -> Result<&'a ConstantVal, EngineExecutionError> {
    let parser = key.declaration();
    let owner = key.owner();
    if &parser.decl != name
        || !super::super::macros::registration_key(parser)
        || !root_is_valid(parser)
        || owner.safety != DefinitionSafety::Safe
    {
        return Err(unsupported(
            "a physical macro rule key without its checked parser registration",
        ));
    }
    let actual = signature(environment, parser)?;
    if actual != &owner.base
        || matches!(environment.find(name), Some(ConstantInfo::Defn(value)) if value != owner)
    {
        return Err(unsupported(
            "a physical macro rule key differs from its checked implementation",
        ));
    }
    Ok(actual)
}

fn physical_aliases(
    physical: Option<&crate::imported_parsers::SourceParserProjection>,
    base: &Environment,
    private: &Environment,
    result: &mut ArtifactParserData,
    meter: &mut Meter,
) -> Result<(), EngineExecutionError> {
    let Some(physical) = physical else {
        return Ok(());
    };
    for (name, alias) in physical.aliases() {
        meter.charge(1)?;
        if bind_physical_alias(base, name, alias)? != bind_physical_alias(private, name, alias)? {
            return Err(malformed());
        }
        let declaration = alias.declaration().as_ref();
        let dependencies = meter.description(declaration)?;
        if !dependencies.is_subset(&result.all_meta_names) {
            return Err(unsupported(
                "a physical source parser alias lacks checked category provenance",
            ));
        }
        if !result.all_meta_names.insert(name.clone()) {
            return Err(unsupported("duplicate physical source parser aliases"));
        }
        for dependency in alias.code_dependencies() {
            meter.structural_name(dependency)?;
        }
        result
            .imported_descriptions
            .insert(name.clone(), declaration.clone());
        result
            .imported_code_dependencies
            .insert(name.clone(), alias.code_dependencies().clone());
    }
    Ok(())
}

/// Structural permission for the replay/artifact support gate. This does not
/// bind declarations, prove their phase, or make a source environment checked.
/// Actual capture must call artifact_export on the admitted predecessor pair.
pub(in crate::source_check) fn supports_artifact_journal<'a>(
    observed: &ExtensionDescriptor,
    entries: impl IntoIterator<Item = &'a [u8]>,
) -> Result<bool, EngineExecutionError> {
    if observed.name != name() {
        return Ok(false);
    }
    if *observed != descriptor() {
        return Err(malformed());
    }
    let mut meter = Meter::new(MAX_BYTES.saturating_mul(4), MAX_BYTES);
    let mut complete = false;
    let mut seen = false;
    let mut owner = None;
    let mut own = NativeSyntaxModule::default();
    let mut categories = Categories::default();
    let mut registered_keys = BTreeSet::new();
    let mut imported_keys = BTreeSet::new();
    let mut names = BTreeSet::new();
    for (index, payload) in entries.into_iter().enumerate() {
        if index >= MAX_ROWS {
            return Err(limit("native grammar journal entries", MAX_ROWS));
        }
        seen = true;
        match row(payload, &mut meter)? {
            Row::Usage {
                module: true,
                complete: true,
            } => {
                categories.complete()?;
                complete = true;
            }
            Row::Category { category, behavior } if complete => {
                categories.register(category.clone(), behavior, &mut meter)?;
                own.categories.insert(category, behavior);
            }
            Row::Parser {
                declaration,
                module: true,
                pure: true,
            } if complete => {
                if !root_is_valid(&declaration)
                    || owner
                        .as_ref()
                        .is_some_and(|owner| owner != &declaration.module)
                {
                    return Ok(false);
                }
                meter.description(&declaration)?;
                categories.quotation(&declaration)?;
                owner = Some(declaration.module.clone());
                if !names.insert(declaration.decl.clone()) {
                    return Ok(false);
                }
                if super::super::macros::registration_key(&declaration) {
                    registered_keys.insert(declaration.decl.clone());
                }
                own.declarations.push(Arc::new(declaration));
            }
            Row::Macro(definition, _) if complete => {
                if owner
                    .as_ref()
                    .is_some_and(|owner| owner != &definition.module)
                    || !names.insert(definition.declaration)
                {
                    return Ok(false);
                }
                if definition.key_module == definition.module {
                    if !registered_keys.contains(&definition.key) {
                        return Ok(false);
                    }
                } else {
                    // A suffix contains no predecessor declarations. Actual capture
                    // must bind this key to that exact earlier module and public view.
                    imported_keys.insert(definition.key);
                }
                owner = Some(definition.module);
            }
            _ => return Ok(false),
        }
    }
    categories.complete()?;
    // The independent scanner enforces the same description/category subset
    // and duplicate-name bounds used by actual module parser admission.
    super::super::export::parser_dependencies(&own)?;
    Ok(seen && complete && names.is_disjoint(&imported_keys))
}

/// Collect a module's exact checked parser records and its imported data closure.
/// All work is read-only; any malformed, unsupported or exhausted batch returns
/// no usable prefix. An imported axiom is usable only with its existing
/// moduleParser journal or live physical alias receipt, and a checked phase
/// dependency chain. Imported alias ownership is never added to the own suffix.
pub(in crate::source_check) fn artifact_export(
    module: &Name,
    base: &Environment,
    private: &Environment,
    public: Option<&Environment>,
    physical_imports: Option<&crate::imported_parsers::SourceParserProjection>,
    scan: ParserArtifactLimits,
    remaining: ParserArtifactLimits,
) -> Result<ArtifactParserData, EngineExecutionError> {
    if module.is_anonymous() {
        return Err(unsupported("an unnamed source parser artifact module"));
    }
    let mut result = ArtifactParserData::default();
    let mut meter = Meter::new(scan.work, scan.bytes);
    physical_categories(
        physical_imports.map(crate::imported_parsers::SourceParserProjection::syntax),
        base,
        private,
        &mut result,
        &mut meter,
    )?;
    physical_aliases(physical_imports, base, private, &mut result, &mut meter)?;
    let base_state = base.extension(&name());
    let private_state = private.extension(&name());
    let Some(state) = private_state else {
        if base_state.is_some() {
            return Err(malformed());
        }
        return Ok(result);
    };
    if state.descriptor != descriptor()
        || base_state.is_some_and(|base| base.descriptor != descriptor())
    {
        return Err(malformed());
    }
    if state.len() > MAX_ROWS {
        return Err(limit("native grammar journal entries", MAX_ROWS));
    }
    let base_len = base_state.map_or(0, |base| base.len());
    if base_len > state.len() {
        return Err(malformed());
    }
    let mut previous = base_state.into_iter().flat_map(|base| base.entries());
    let mut module_phase = false;
    let mut complete = false;
    let mut categories = Categories::default();
    let mut journal_owner: Option<Name> = None;
    let mut parser_owners = BTreeMap::new();
    for (index, entry) in state.entries().enumerate() {
        let imported = index < base_len;
        if index == base_len {
            categories.complete()?;
            meter = meter.owned_suffix(remaining);
            // A predecessor marker cannot certify this module's own suffix.
            module_phase = false;
            complete = false;
            journal_owner = None;
        }
        if imported {
            let prior = previous.next().ok_or_else(malformed)?;
            meter.charge(entry.payload.len())?;
            if prior != entry {
                return Err(malformed());
            }
        }
        match row(entry.payload.as_ref(), &mut meter)? {
            Row::Usage {
                module,
                complete: certified,
            } => {
                categories.complete()?;
                module_phase = module;
                complete = certified;
                journal_owner = None;
                if !imported && (!module || !certified) {
                    return Err(unsupported(
                        "source parser artifact export without a complete module parser journal",
                    ));
                }
            }
            Row::Category { category, behavior } => {
                if !module_phase || (!imported && !complete) {
                    return Err(unsupported(
                        "a source artifact category outside its checked module journal",
                    ));
                }
                let actual = category_signature(private, &category)?;
                if imported && category_signature(base, &category)? != actual {
                    return Err(malformed());
                }
                categories.register(category.clone(), behavior, &mut meter)?;
                if !imported {
                    result.own.categories.insert(category, behavior);
                }
            }
            Row::Parser {
                declaration,
                module: true,
                pure,
            } => {
                if !module_phase || !root_is_valid(&declaration) {
                    return Err(malformed());
                }
                if journal_owner
                    .as_ref()
                    .is_some_and(|owner| owner != &declaration.module)
                {
                    return Err(malformed());
                }
                journal_owner = Some(declaration.module.clone());
                if !imported && (!complete || !pure || &declaration.module != module) {
                    return Err(unsupported(
                        "source parser artifact entries outside its complete owned suffix",
                    ));
                }
                let dependencies = meter.description(&declaration)?;
                if let Some(category) = categories.quotation(&declaration)? {
                    // The journal stores category rows before parser rows.
                    // Activate each category at its quotation's original
                    // declaration position, not before earlier source syntax.
                    if !result.all_meta_names.insert(category.declaration.clone()) {
                        return Err(unsupported(
                            "duplicate source parser artifact category owners",
                        ));
                    }
                    if !imported {
                        result.own_categories.push(category);
                    }
                }
                if !dependencies.is_subset(&result.all_meta_names) {
                    return Err(unsupported(
                        "a source parser artifact dependency without earlier checked meta provenance",
                    ));
                }
                let actual = signature(private, &declaration)?;
                if imported && signature(base, &declaration)? != actual {
                    return Err(malformed());
                }
                if !result.all_meta_names.insert(declaration.decl.clone()) {
                    return Err(unsupported("duplicate source parser artifact declarations"));
                }
                if super::super::macros::registration_key(&declaration) {
                    if physical_imports.is_some_and(|physical| {
                        physical.rule_keys().contains_key(&declaration.decl)
                    }) {
                        return Err(malformed());
                    }
                    parser_owners.insert(declaration.decl.clone(), declaration.module.clone());
                }
                if imported {
                    result
                        .imported_descriptions
                        .insert(declaration.decl.clone(), declaration);
                } else {
                    result.own.declarations.push(Arc::new(declaration));
                }
            }
            Row::Macro(definition, height) => {
                let physical_key =
                    physical_imports.and_then(|physical| physical.rule_keys().get(&definition.key));
                let key_owner = if let Some(key) = physical_key {
                    meter.charge(1)?;
                    if definition.module == definition.key_module
                        || bind_physical_rule_key(base, &definition.key, key)?
                            != bind_physical_rule_key(private, &definition.key, key)?
                    {
                        return Err(malformed());
                    }
                    Some(&key.declaration().module)
                } else {
                    parser_owners.get(&definition.key)
                };
                if !module_phase
                    || journal_owner
                        .as_ref()
                        .is_some_and(|owner| owner != &definition.module)
                    || key_owner != Some(&definition.key_module)
                    || (!imported
                        && (!complete
                            || &definition.module != module
                            || base.contains(&definition.declaration)))
                {
                    return Err(unsupported(
                        "a source macro artifact without its earlier registered parser and fresh owned producer",
                    ));
                }
                journal_owner = Some(definition.module.clone());
                if !imported && definition.key_module != definition.module {
                    let key = physical_key
                        .map(|key| key.declaration().as_ref())
                        .or_else(|| result.imported_descriptions.get(&definition.key))
                        .ok_or_else(malformed)?;
                    if let Some(public) = public {
                        bind_public_macro_key(key, private, public)?;
                    }
                }
                if imported {
                    let usage = super::super::macros::validate_imported(
                        &definition,
                        height,
                        base,
                        meter.macro_limits(),
                    )?;
                    meter.macro_usage(usage)?;
                    let usage = super::super::macros::validate_imported(
                        &definition,
                        height,
                        private,
                        meter.macro_limits(),
                    )?;
                    meter.macro_usage(usage)?;
                } else {
                    if super::super::macros::producer_height(private, &definition)? != height {
                        return Err(malformed());
                    }
                    let usage = super::super::validate_source_macro(
                        &definition,
                        private,
                        public,
                        meter.macro_limits(),
                    )?;
                    meter.macro_usage(usage)?;
                }
                if !result.all_meta_names.insert(definition.declaration.clone()) {
                    return Err(unsupported("duplicate source macro artifact declarations"));
                }
                if !imported {
                    result.own_macros.push(definition);
                }
            }
            Row::Parser { .. } | Row::Other if imported => {}
            _ => {
                return Err(unsupported(
                    "source parser artifact export with legacy grammar or executable macro rules",
                ));
            }
        }
    }
    categories.complete()?;
    // This binds every owned description to the independently checked logical
    // body and public signature, including public visibility of alias targets.
    super::super::export::validate_module_parsers(private, public, &result.own)?;
    if !result.own_macros.is_empty() {
        let usage = super::super::macros::validate_contracts(
            base,
            private,
            meter.max_work.saturating_sub(meter.work),
        )?;
        meter.charge(usage)?;
    }
    if state.len() > base_len {
        result.work = meter.work;
        result.bytes = meter.bytes;
    }
    Ok(result)
}

#[cfg(test)]
mod tests;
