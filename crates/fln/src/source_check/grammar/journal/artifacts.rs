//! Receipt-bound source parser data for physical module publication.
//!
//! The append-only native journal is the authority for imported descriptions,
//! including aliases whose public logical declaration is an axiom. The exact
//! predecessor prefix is checked before collecting that data. The owned suffix
//! additionally needs the source driver's complete-parser marker and the
//! independently admitted private definition/public signature pair.

use super::*;
use fln_core::expr::Expr;
use fln_core::name::LeafView;
use fln_env::constants::{ConstantInfo, ConstantVal, DefinitionSafety};
use fln_olean::source_extensions::parsers::{PARSER_DESCR_TYPE, TRAILING_PARSER_DESCR_TYPE};

#[derive(Debug, Default)]
pub(in crate::source_check) struct ArtifactParserData {
    pub own: NativeSyntaxModule,
    pub imported_descriptions: BTreeMap<Name, SyntaxDecl>,
    pub all_meta_names: BTreeSet<Name>,
    /// Journal byte visits, prefix comparisons and structural description work.
    pub work: usize,
    /// Complete retained journal payload bytes decoded by this collector.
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
        if let Some(category) = &declaration.category {
            self.structural_name(category)?;
        }
        if let Some(scope) = &declaration.scope {
            self.structural_name(scope)?;
        }
        let mut dependencies = BTreeSet::new();
        let mut pending = vec![(&declaration.descr, 0usize)];
        while let Some((descr, depth)) = pending.pop() {
            self.charge(1)?;
            if depth >= 64 {
                return Err(limit("source parser artifact description depth", 64));
            }
            match descr {
                Descr::Const(value) | Descr::Cat(value, _) => self.structural_name(value)?,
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
    Other,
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
    if let Ok([category, behavior]) = children(&trees.header, "category")
        .or_else(|_| children(&trees.header, "moduleCategory"))
    {
        let _ = as_name(category)?;
        if as_u32(behavior)? > 2 {
            return Err(malformed());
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

fn root_is_valid(declaration: &SyntaxDecl) -> bool {
    if declaration.module.is_anonymous()
        || declaration.decl.is_anonymous()
        || declaration.scope.as_ref().is_some_and(Name::is_anonymous)
    {
        return false;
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
        _ => false,
    }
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
    for (index, payload) in entries.into_iter().enumerate() {
        if index >= MAX_ROWS {
            return Err(limit("native grammar journal entries", MAX_ROWS));
        }
        seen = true;
        match row(payload, &mut meter)? {
            Row::Usage {
                module: true,
                complete: true,
            } => complete = true,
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
                owner = Some(declaration.module.clone());
                own.declarations.push(Arc::new(declaration));
            }
            _ => return Ok(false),
        }
    }
    // The independent scanner enforces the same description/category subset
    // and duplicate-name bounds used by actual module parser admission.
    super::super::export::parser_dependencies(&own)?;
    Ok(seen && complete)
}

/// Collect a module's exact checked parser records and its imported data closure.
/// All work is read-only; any malformed, unsupported or exhausted batch returns
/// no usable prefix. An imported axiom is usable only with its existing
/// moduleParser journal identity and an earlier checked phase dependency chain.
pub(in crate::source_check) fn artifact_export(
    module: &Name,
    base: &Environment,
    private: &Environment,
    public: Option<&Environment>,
    max_work: usize,
    max_bytes: usize,
) -> Result<ArtifactParserData, EngineExecutionError> {
    if module.is_anonymous() {
        return Err(unsupported("an unnamed source parser artifact module"));
    }
    let base_state = base.extension(&name());
    let private_state = private.extension(&name());
    let Some(state) = private_state else {
        if base_state.is_some() {
            return Err(malformed());
        }
        return Ok(ArtifactParserData::default());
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
    let mut result = ArtifactParserData::default();
    let mut meter = Meter::new(max_work, max_bytes);
    let mut module_phase = false;
    let mut complete = false;
    for (index, entry) in state.entries().enumerate() {
        let imported = index < base_len;
        if index == base_len {
            // A predecessor marker cannot certify this module's own suffix.
            module_phase = false;
            complete = false;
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
                module_phase = module;
                complete = certified;
                if !imported && (!module || !certified) {
                    return Err(unsupported(
                        "source parser artifact export without a complete module parser journal",
                    ));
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
                if !imported && (!complete || !pure || &declaration.module != module) {
                    return Err(unsupported(
                        "source parser artifact entries outside its complete owned suffix",
                    ));
                }
                let dependencies = meter.description(&declaration)?;
                if !dependencies.is_subset(&result.all_meta_names) {
                    return Err(unsupported(
                        "a source parser artifact alias without earlier checked meta provenance",
                    ));
                }
                let actual = signature(private, &declaration)?;
                if imported && signature(base, &declaration)? != actual {
                    return Err(malformed());
                }
                if !result.all_meta_names.insert(declaration.decl.clone()) {
                    return Err(unsupported("duplicate source parser artifact declarations"));
                }
                if imported {
                    result
                        .imported_descriptions
                        .insert(declaration.decl.clone(), declaration);
                } else {
                    result.own.declarations.push(Arc::new(declaration));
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
    // This binds every owned description to the independently checked logical
    // body and public signature, including public visibility of alias targets.
    super::super::export::validate_module_parsers(private, public, &result.own)?;
    result.work = meter.work;
    result.bytes = meter.bytes;
    Ok(result)
}

#[cfg(test)]
mod tests;
