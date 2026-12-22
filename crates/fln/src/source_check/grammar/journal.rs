//! Exact native source grammar journals. The payload is deliberately not a
//! Lean `.olean` extension: parser descriptions and quoted templates remain
//! native data until their generated parser/macro declarations can be emitted.
//! Reuse the lossless Syntax codec, including pre-resolution and source spans.
use super::*;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use fln_parse::extensions::{Descr, IdentBehavior, NativeSyntaxModule, SyntaxDecl};
use fln_syntax::pin_syntax::{self, PinTrees};
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};
use std::sync::Arc;

pub(super) mod artifacts;
mod descriptions;

const MAGIC: &[u8] = b"FLNSOURCEGRAMMAR\x09";
const MAX_ROWS: usize = 4096;
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_ROW_BYTES: usize = 4 * 1024 * 1024;

pub(in crate::source_check) fn name() -> Name {
    // Keep the extension identity stable: the payload version rejects stale
    // journals rather than silently ignoring an older extension's syntax.
    Name::from_components(["FrankenLean", "sourceGrammar", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

fn malformed() -> EngineExecutionError {
    EngineExecutionError::NotImplemented {
        feature: "malformed native source grammar journal",
    }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

fn ident(value: &Name) -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::empty_at(BytePos(0)).into(),
        val: value.clone(),
        preresolved: Vec::new(),
    }
}

fn atom(value: impl ToString) -> Syntax {
    Syntax::atom(SourceInfo::None, value.to_string())
}

fn node(kind: &str, args: Vec<Syntax>) -> Syntax {
    Syntax::node(Name::str(name(), kind), args)
}

fn optional_name(value: Option<&Name>) -> Syntax {
    node("optional", value.map(ident).into_iter().collect())
}

fn as_name(value: &Syntax) -> Result<Name, EngineExecutionError> {
    match value {
        Syntax::Ident { val, .. } => Ok(val.clone()),
        _ => Err(malformed()),
    }
}

fn as_text(value: &Syntax) -> Result<&str, EngineExecutionError> {
    match value {
        Syntax::Atom { val, .. } => Ok(val),
        _ => Err(malformed()),
    }
}

fn as_u32(value: &Syntax) -> Result<u32, EngineExecutionError> {
    as_text(value)?.parse().map_err(|_| malformed())
}

fn as_bool(value: &Syntax) -> Result<bool, EngineExecutionError> {
    match as_text(value)? {
        "false" => Ok(false),
        "true" => Ok(true),
        _ => Err(malformed()),
    }
}

fn children<'a>(value: &'a Syntax, suffix: &str) -> Result<&'a [Syntax], EngineExecutionError> {
    match value {
        Syntax::Node { kind, args, .. } if *kind == Name::str(name(), suffix) => Ok(args),
        _ => Err(malformed()),
    }
}

fn as_optional_name(value: &Syntax) -> Result<Option<Name>, EngineExecutionError> {
    match children(value, "optional")? {
        [] => Ok(None),
        [name] => as_name(name).map(Some),
        _ => Err(malformed()),
    }
}

fn encode(
    header: Syntax,
    trees: &[Syntax],
    source: &[u8],
) -> Result<Arc<[u8]>, EngineExecutionError> {
    if source.len() > MAX_ROW_BYTES {
        return Err(limit("native grammar source bytes", MAX_ROW_BYTES));
    }
    let dump = pin_syntax::print(
        &PinTrees {
            header,
            commands: trees.to_vec(),
            messages: Vec::new(),
        },
        source,
    )
    .map_err(|_| malformed())?;
    let size = MAGIC.len() + 8 + source.len() + dump.len();
    if size > MAX_ROW_BYTES {
        return Err(limit("native grammar journal entry bytes", MAX_ROW_BYTES));
    }
    let mut payload = Vec::new();
    payload
        .try_reserve_exact(size)
        .map_err(|_| EngineExecutionError::AllocationFailure {
            resource: "native grammar journal entry",
            requested: size,
        })?;
    payload.extend_from_slice(MAGIC);
    payload.extend_from_slice(&(source.len() as u64).to_le_bytes());
    payload.extend_from_slice(source);
    payload.extend_from_slice(dump.as_bytes());
    Ok(payload.into())
}

// Each clause has a separate lossless syntax codec and source buffer. Spans in
// older fallback templates never address the later registration's command text.
fn encode_case(
    rule: &NotationRule,
    source: &[u8],
) -> Result<(Syntax, usize), EngineExecutionError> {
    if source.len() > MAX_ROW_BYTES {
        return Err(limit("native grammar source bytes", MAX_ROW_BYTES));
    }
    let variables = rule
        .variables
        .iter()
        .map(|(path, name)| {
            node(
                "variable",
                vec![node("path", path.iter().map(atom).collect()), ident(name)],
            )
        })
        .collect();
    let dump = pin_syntax::print(
        &PinTrees {
            header: node(
                "template",
                vec![
                    node("variables", variables),
                    atom(rule.prechecked),
                    atom(rule.starts_registration),
                    atom(rule.throws_unsupported),
                ],
            ),
            commands: std::iter::once(rule.rhs.clone())
                .chain(rule.pattern.iter().cloned())
                .collect(),
            messages: Vec::new(),
        },
        source,
    )
    .map_err(|_| malformed())?;
    let bytes = source
        .len()
        .checked_add(dump.len())
        .filter(|bytes| *bytes <= MAX_ROW_BYTES)
        .ok_or_else(|| limit("native grammar rule bytes", MAX_ROW_BYTES))?;
    let source = std::str::from_utf8(source).map_err(|_| malformed())?;
    Ok((node("rule", vec![atom(source), atom(dump)]), bytes))
}

fn decode_case(row: &Syntax) -> Result<NotationRule, EngineExecutionError> {
    let [source, dump] = children(row, "rule")? else {
        return Err(malformed());
    };
    let source = as_text(source)?.as_bytes();
    let trees = pin_syntax::read(as_text(dump)?, source).map_err(|_| malformed())?;
    if !trees.messages.is_empty() {
        return Err(malformed());
    }
    let [
        variables,
        prechecked,
        starts_registration,
        throws_unsupported,
    ] = children(&trees.header, "template")?
    else {
        return Err(malformed());
    };
    let variables = children(variables, "variables")?
        .iter()
        .map(|value| {
            let [path, name] = children(value, "variable")? else {
                return Err(malformed());
            };
            let path = children(path, "path")?
                .iter()
                .map(|index| as_u32(index).map(|index| index as usize))
                .collect::<Result<Vec<_>, _>>()?;
            if path.is_empty() {
                return Err(malformed());
            }
            Ok((path, as_name(name)?))
        })
        .collect::<Result<Vec<_>, EngineExecutionError>>()?;
    let ([rhs] | [rhs, _]) = trees.commands.as_slice() else {
        return Err(malformed());
    };
    Ok(NotationRule {
        variables,
        rhs: rhs.clone(),
        throws_unsupported: as_bool(throws_unsupported)?,
        prechecked: as_bool(prechecked)?,
        pattern: trees.commands.get(1).cloned(),
        source: Some(Arc::from(source)),
        starts_registration: as_bool(starts_registration)?,
        fallbacks: Vec::new(),
    })
}

fn encode_macro_program(rule: &NotationRule) -> Result<Syntax, EngineExecutionError> {
    if !rule.starts_registration
        || rule
            .fallbacks
            .iter()
            .any(|case| case.starts_registration || !case.fallbacks.is_empty())
    {
        return Err(malformed());
    }
    let mut bytes = 0usize;
    let mut cases = Vec::new();
    for case in rule.cases() {
        if cases.len() >= MacroDeclarationLimits::default().max_depth {
            return Err(limit(
                "source macro journal clauses",
                MacroDeclarationLimits::default().max_depth,
            ));
        }
        let (encoded, used) = encode_case(case, case.source.as_deref().ok_or_else(malformed)?)?;
        bytes = bytes
            .checked_add(used)
            .filter(|bytes| *bytes <= MAX_ROW_BYTES)
            .ok_or_else(|| limit("source macro journal program bytes", MAX_ROW_BYTES))?;
        cases.push(encoded);
    }
    if cases.len() == 1 {
        Ok(cases.pop().expect("a registration has a head"))
    } else {
        Ok(node("macroProgram", cases))
    }
}

fn decode_macro_program(row: &Syntax) -> Result<NotationRule, EngineExecutionError> {
    // Preserve the previous single-clause encoding and its exact meaning.
    let rows = if row.kind() == Some(&Name::str(name(), "rule")) {
        std::slice::from_ref(row)
    } else {
        children(row, "macroProgram")?
    };
    if rows.is_empty() || rows.len() > MacroDeclarationLimits::default().max_depth {
        return Err(malformed());
    }
    let mut cases = rows.iter().map(decode_case);
    let mut head = cases.next().ok_or_else(malformed)??;
    if !head.starts_registration {
        return Err(malformed());
    }
    for case in cases {
        let case = case?;
        if case.starts_registration {
            return Err(malformed());
        }
        head.fallbacks.push(case);
    }
    Ok(head)
}

fn decode_macro(
    header: &Syntax,
) -> Result<(super::SourceMacroDefinition, u32), EngineExecutionError> {
    let [height, fields @ ..] = children(header, "moduleMacro")? else {
        return Err(malformed());
    };
    let height = as_u32(height)?;
    if height == 0 {
        return Err(malformed());
    }
    let (module, declaration, key, scope, coercions, raw, rule, key_module) = match fields {
        [
            module,
            declaration,
            key,
            scope,
            coercions,
            raw,
            rule,
            key_module,
        ] => (
            module,
            declaration,
            key,
            scope,
            coercions,
            Some(raw),
            rule,
            Some(key_module),
        ),
        [module, declaration, key, scope, coercions, raw, rule] => (
            module,
            declaration,
            key,
            scope,
            coercions,
            Some(raw),
            rule,
            None,
        ),
        // Earlier direct registrations targeted syntax owned by the same module.
        [module, declaration, key, scope, coercions, rule] => {
            (module, declaration, key, scope, coercions, None, rule, None)
        }
        _ => return Err(malformed()),
    };
    let module = as_name(module)?;
    let key_module = match key_module {
        Some(value) => {
            let owner = as_name(value)?;
            if owner.is_anonymous() || owner == module {
                return Err(malformed());
            }
            owner
        }
        None => module.clone(),
    };
    let definition = super::SourceMacroDefinition {
        module,
        key_module,
        declaration: as_name(declaration)?,
        key: as_name(key)?,
        scope: as_optional_name(scope)?,
        uses_scalar_coercions: as_bool(coercions)?,
        uses_raw_coercions: raw.map(as_bool).transpose()?.unwrap_or(false),
        rule: Arc::new(decode_macro_program(rule)?),
    };
    Ok((definition, height))
}

fn macro_payload(
    definition: &super::SourceMacroDefinition,
    height: u32,
) -> Result<Arc<[u8]>, EngineExecutionError> {
    let mut fields = vec![
        atom(height),
        ident(&definition.module),
        ident(&definition.declaration),
        ident(&definition.key),
        optional_name(definition.scope.as_ref()),
        atom(definition.uses_scalar_coercions),
        atom(definition.uses_raw_coercions),
        encode_macro_program(&definition.rule)?,
    ];
    if definition.key_module != definition.module {
        fields.push(ident(&definition.key_module));
    }
    encode(node("moduleMacro", fields), &[], &[])
}

/// Append checked executable producers after this module's pure parser rows.
/// The complete normalized program is part of the journal, so replay cannot
/// replace it with an unrelated same-typed implementation.
pub(super) fn publish_macros(
    environment: &Environment,
    private: &Environment,
    definitions: &[super::SourceMacroDefinition],
) -> Result<Environment, EngineExecutionError> {
    if definitions.is_empty() {
        return Ok(environment.clone());
    }
    let state = environment.extension(&name()).ok_or_else(malformed)?;
    if state.descriptor != descriptor() || state.len().saturating_add(definitions.len()) > MAX_ROWS
    {
        return Err(limit("native grammar journal entries", MAX_ROWS));
    }
    let mut bytes = 0usize;
    for entry in state.entries() {
        bytes = bytes
            .checked_add(entry.payload.len())
            .filter(|bytes| *bytes <= MAX_BYTES)
            .ok_or_else(|| limit("native grammar journal bytes", MAX_BYTES))?;
    }
    let mut payloads = Vec::new();
    for definition in definitions {
        let height = super::macros::producer_height(private, definition)?;
        let payload = macro_payload(definition, height)?;
        bytes = bytes
            .checked_add(payload.len())
            .filter(|bytes| *bytes <= MAX_BYTES)
            .ok_or_else(|| limit("native grammar journal bytes", MAX_BYTES))?;
        payloads.push(payload);
    }
    let mut result = environment.clone();
    for payload in payloads {
        result = result
            .push_extension_entry(&name(), payload)
            .map_err(|_| malformed())?;
    }
    Ok(result)
}

fn encode_rules(
    rule: Option<&Arc<NotationRule>>,
    source: Option<&Arc<[u8]>>,
    scopes: Option<&Vec<Option<Name>>>,
) -> Result<Syntax, EngineExecutionError> {
    let mut rules = Vec::new();
    let mut total = 0usize;
    if scopes.is_some_and(|scopes| scopes.len() != rule.map_or(0, |rule| rule.cases().count())) {
        return Err(malformed());
    }
    if let Some(rule) = rule {
        if !rule.starts_registration {
            return Err(malformed());
        }
        let mut previous_scope = None;
        for (index, case) in rule.cases().enumerate() {
            let scope = scopes.and_then(|scopes| scopes[index].as_ref());
            if !case.starts_registration && scope != previous_scope {
                return Err(malformed());
            }
            previous_scope = scope;
            let source = case
                .source
                .as_deref()
                .or_else(|| source.map(AsRef::as_ref))
                .unwrap_or(&[]);
            let (row, bytes) = encode_case(case, source)?;
            total = total
                .checked_add(bytes)
                .filter(|bytes| *bytes <= MAX_ROW_BYTES)
                .ok_or_else(|| limit("native grammar rule bytes", MAX_ROW_BYTES))?;
            rules.push(node("scopedRule", vec![optional_name(scope), row]));
        }
    }
    Ok(node("rules", rules))
}

type DecodedRules = (Option<Arc<NotationRule>>, Vec<Option<Name>>);

fn decode_rules(rules: &Syntax) -> Result<DecodedRules, EngineExecutionError> {
    let mut cases = Vec::new();
    let mut scopes = Vec::new();
    for row in children(rules, "rules")? {
        let [scope, rule] = children(row, "scopedRule")? else {
            return Err(malformed());
        };
        let scope = as_optional_name(scope)?;
        let rule = decode_case(rule)?;
        if !rule.starts_registration && (cases.is_empty() || scopes.last() != Some(&scope)) {
            return Err(malformed());
        }
        scopes.push(scope);
        cases.push(rule);
    }
    if cases.is_empty() {
        return Ok((None, scopes));
    }
    let mut head = cases.remove(0);
    head.fallbacks = cases;
    Ok((Some(Arc::new(head)), scopes))
}

pub(super) fn publish(
    environment: &Environment,
    module: &NativeSyntaxModule,
    sources: &BTreeMap<Name, Arc<[u8]>>,
    declared_syntax: bool,
    module_system: bool,
) -> Result<Environment, EngineExecutionError> {
    publish_with_completeness(
        environment,
        module,
        sources,
        declared_syntax,
        module_system,
        None,
    )
}

/// Only the source driver can certify that every generated companion in this
/// module is checked parser data. A local declaration keeps the native journal
/// usable, but prevents physical publication until its companions are emitted.
pub(in crate::source_check) fn publish_module(
    environment: &Environment,
    module: &NativeSyntaxModule,
    sources: &BTreeMap<Name, Arc<[u8]>>,
    declared_syntax: bool,
    complete_parser_data: bool,
) -> Result<Environment, EngineExecutionError> {
    publish_with_completeness(
        environment,
        module,
        sources,
        declared_syntax,
        true,
        Some(complete_parser_data),
    )
}

fn publish_with_completeness(
    environment: &Environment,
    module: &NativeSyntaxModule,
    sources: &BTreeMap<Name, Arc<[u8]>>,
    declared_syntax: bool,
    module_system: bool,
    complete_parser_data: Option<bool>,
) -> Result<Environment, EngineExecutionError> {
    if !declared_syntax {
        return Ok(environment.clone());
    }
    let mut payloads = Vec::new();
    let rows = module
        .categories
        .len()
        .saturating_add(module.declarations.len())
        .saturating_add(
            module
                .rules
                .keys()
                .filter(|kind| !module.declarations.iter().any(|decl| decl.decl == **kind))
                .count(),
        )
        .saturating_add(1);
    if environment
        .extension(&name())
        .map_or(0, |state| state.len())
        .saturating_add(rows)
        > MAX_ROWS
    {
        return Err(limit("native grammar journal entries", MAX_ROWS));
    }
    // Even local-only syntax creates parser/macro declarations in the pin.
    // Keep its use visible to the artifact-support gate without exporting any
    // local parser or macro activation to downstream modules.
    // Module parser rows have their own origin tag. A local-only usage marker
    // never authorizes legacy declarations or executable macro companions.
    if module_system {
        SourceGrammar::check_module_export(module)?;
    }
    let mut usage = vec![atom(module_system)];
    if let Some(complete) = complete_parser_data {
        usage.push(atom(complete));
    }
    payloads.push(encode(node("usage", usage), &[], &[])?);
    for (category, behavior) in &module.categories {
        payloads.push(encode(
            node(
                if module_system {
                    "moduleCategory"
                } else {
                    "category"
                },
                vec![ident(category), atom(*behavior as u8)],
            ),
            &[],
            &[],
        )?);
    }
    for decl in &module.declarations {
        let descr = descriptions::encode(&decl.descr)?;
        let rules = encode_rules(
            module.rules.get(&decl.decl),
            sources.get(&decl.decl),
            module.rule_scopes.get(&decl.decl),
        )?;
        let header = node(
            if module_system {
                "moduleParser"
            } else {
                "declaration"
            },
            vec![
                ident(&decl.module),
                ident(&decl.decl),
                optional_name(decl.category.as_ref()),
                atom(decl.leading),
                atom(decl.priority),
                optional_name(decl.scope.as_ref()),
                descr,
                rules,
            ],
        );
        payloads.push(encode(header, &[], &[])?);
    }
    // Rule-only modules are real grammar effects. Emit their own clauses, not
    // declarations or fallback rules copied from their predecessor modules.
    for (kind, rule) in &module.rules {
        if module.declarations.iter().any(|decl| decl.decl == *kind) {
            continue;
        }
        let rules = encode_rules(Some(rule), sources.get(kind), module.rule_scopes.get(kind))?;
        payloads.push(encode(
            node("macroRules", vec![ident(kind), rules]),
            &[],
            &[],
        )?);
    }
    let mut result = environment.clone();
    if result.extension(&name()).is_none() {
        result = result
            .register_extension(descriptor())
            .map_err(|_| malformed())?;
    }
    let state = result.extension(&name()).ok_or_else(malformed)?;
    if state.descriptor != descriptor() {
        return Err(malformed());
    }
    if state.len().saturating_add(payloads.len()) > MAX_ROWS {
        return Err(limit("native grammar journal entries", MAX_ROWS));
    }
    let mut total = 0usize;
    for payload in state
        .entries()
        .map(|entry| entry.payload.as_ref())
        .chain(payloads.iter().map(AsRef::as_ref))
    {
        total = total
            .checked_add(payload.len())
            .filter(|total| *total <= MAX_BYTES)
            .ok_or_else(|| limit("native grammar journal bytes", MAX_BYTES))?;
    }
    for payload in payloads {
        result = result
            .push_extension_entry(&name(), payload)
            .map_err(|_| malformed())?;
    }
    Ok(result)
}

pub(super) fn load(
    environment: &Environment,
    file: &mut FileGrammar,
    module_system: bool,
) -> Result<BTreeSet<Name>, EngineExecutionError> {
    load_with_meta(environment, file, module_system, BTreeSet::new(), None)
}

/// The initial names are canonical category owners from the caller's verified
/// artifact projection. They are dependency authority for native rows, never
/// owned source exports or a substitute for complete artifact installation.
pub(super) fn load_with_meta(
    environment: &Environment,
    file: &mut FileGrammar,
    module_system: bool,
    mut meta_parsers: BTreeSet<Name>,
    physical: Option<&crate::imported_parsers::SourceParserProjection>,
) -> Result<BTreeSet<Name>, EngineExecutionError> {
    let Some(state) = environment.extension(&name()) else {
        return Ok(meta_parsers);
    };
    if state.descriptor != descriptor() {
        return Err(malformed());
    }
    if state.len() > MAX_ROWS {
        return Err(limit("native grammar journal entries", MAX_ROWS));
    }
    let mut total = 0usize;
    let mut parser_owners = BTreeMap::new();
    // Category rows are sorted ahead of parser rows and carry no module
    // name. Replay each with its own checked quotation, in source order.
    let mut pending_categories = BTreeMap::new();
    let mut segment_owner = None;
    let mut module_marker = false;
    let mut macro_limits = super::MacroDeclarationLimits::default();
    for entry in state.entries() {
        let payload = entry.payload.as_ref();
        total = total
            .checked_add(payload.len())
            .filter(|total| *total <= MAX_BYTES)
            .ok_or_else(|| limit("native grammar journal bytes", MAX_BYTES))?;
        if payload.len() > MAX_ROW_BYTES {
            return Err(limit("native grammar journal entry bytes", MAX_ROW_BYTES));
        }
        let rest = payload.strip_prefix(MAGIC).ok_or_else(malformed)?;
        let (length, rest) = rest.split_at_checked(8).ok_or_else(malformed)?;
        let length = usize::try_from(u64::from_le_bytes(
            length.try_into().map_err(|_| malformed())?,
        ))
        .map_err(|_| malformed())?;
        let (source, dump) = rest.split_at_checked(length).ok_or_else(malformed)?;
        let dump = std::str::from_utf8(dump).map_err(|_| malformed())?;
        let trees = pin_syntax::read(dump, source).map_err(|_| malformed())?;
        if !trees.messages.is_empty() {
            return Err(malformed());
        }
        if let Ok(usage) = children(&trees.header, "usage") {
            if !trees.commands.is_empty() || !pending_categories.is_empty() {
                return Err(malformed());
            }
            let (local_meta, complete) = match usage {
                [local_meta] => (as_bool(local_meta)?, None),
                [local_meta, complete] => (as_bool(local_meta)?, Some(as_bool(complete)?)),
                _ => return Err(malformed()),
            };
            module_marker = local_meta;
            segment_owner = None;
            if complete.is_some() && !local_meta {
                return Err(malformed());
            }
            if module_system && !local_meta {
                return Err(SourceGrammar::module_phase_refusal());
            }
            continue;
        }
        // A usage marker grants no parser or macro activation. It must survive
        // imports (and keep artifact export unsupported), but cannot make an
        // otherwise ordinary module depend on unimplemented grammar phases.
        // A module parser row comes only from a checked public meta definition;
        // legacy grammar rows cannot acquire that phase through an importer.
        let module_parser = trees.header.kind() == Some(&Name::str(name(), "moduleParser"));
        let module_category = trees.header.kind() == Some(&Name::str(name(), "moduleCategory"));
        let module_macro = trees.header.kind() == Some(&Name::str(name(), "moduleMacro"));
        if module_system && !module_parser && !module_category && !module_macro {
            return Err(SourceGrammar::module_phase_refusal());
        }
        let mut module = NativeSyntaxModule::default();
        if module_macro {
            if !source.is_empty() || !trees.commands.is_empty() {
                return Err(malformed());
            }
            let (definition, height) = decode_macro(&trees.header)?;
            let physical_key =
                physical.and_then(|projection| projection.rule_keys().get(&definition.key));
            let key_owner = if let Some(key) = physical_key {
                artifacts::bind_physical_rule_key(environment, &definition.key, key)?;
                if definition.key_module == definition.module {
                    return Err(malformed());
                }
                Some(&key.declaration().module)
            } else {
                parser_owners.get(&definition.key)
            };
            if key_owner != Some(&definition.key_module)
                || segment_owner
                    .as_ref()
                    .is_some_and(|owner| owner != &definition.module)
                || (definition.module != definition.key_module && !module_marker)
                || !meta_parsers.insert(definition.declaration.clone())
            {
                return Err(malformed());
            }
            segment_owner = Some(definition.module.clone());
            let usage =
                super::macros::validate_imported(&definition, height, environment, macro_limits)?;
            macro_limits.max_nodes = macro_limits
                .max_nodes
                .checked_sub(usage.work)
                .ok_or_else(|| limit("source macro import work", 0))?;
            macro_limits.max_bytes = macro_limits
                .max_bytes
                .checked_sub(usage.bytes)
                .ok_or_else(|| limit("source macro import bytes", 0))?;
            let clause_count = definition.rule.cases().count();
            module.rules.insert(definition.key.clone(), definition.rule);
            if definition.scope.is_some() {
                module
                    .rule_scopes
                    .insert(definition.key, vec![definition.scope; clause_count]);
            }
            file.import_native(&module)
                .map_err(SourceGrammar::parser_data_error)?;
            continue;
        }
        if let Ok([category, behavior]) = children(
            &trees.header,
            if module_category {
                "moduleCategory"
            } else {
                "category"
            },
        ) {
            if !trees.commands.is_empty() {
                return Err(malformed());
            }
            let behavior = match as_u32(behavior)? {
                0 => IdentBehavior::Default,
                1 => IdentBehavior::Symbol,
                2 => IdentBehavior::Both,
                _ => return Err(malformed()),
            };
            let category = as_name(category)?;
            if module_category {
                let expected = super::categories::definition(
                    &category,
                    environment,
                    super::declarations::Limits::default(),
                )?;
                let valid = match environment.find(&expected.base.name) {
                    Some(fln_env::constants::ConstantInfo::Axiom(value)) => {
                        !value.is_unsafe && value.base == expected.base
                    }
                    Some(fln_env::constants::ConstantInfo::Defn(value)) => *value == expected,
                    _ => false,
                };
                if !valid
                    || !module_marker
                    || pending_categories.insert(category, behavior).is_some()
                {
                    return Err(malformed());
                }
                continue;
            }
            module.categories.insert(category, behavior);
        } else if let Ok([kind, rules]) = children(&trees.header, "macroRules") {
            if !trees.commands.is_empty() {
                return Err(malformed());
            }
            let (rule, scopes) = decode_rules(rules)?;
            let kind = as_name(kind)?;
            module
                .rules
                .insert(kind.clone(), rule.ok_or_else(malformed)?);
            if scopes.iter().any(Option::is_some) {
                module.rule_scopes.insert(kind, scopes);
            }
        } else {
            let [
                owner,
                name,
                category,
                leading,
                priority,
                scope,
                descr,
                rules,
            ] = children(
                &trees.header,
                if module_parser {
                    "moduleParser"
                } else {
                    "declaration"
                },
            )?
            else {
                return Err(malformed());
            };
            let name = as_name(name)?;
            module.declarations.push(Arc::new(SyntaxDecl {
                module: as_name(owner)?,
                decl: name.clone(),
                category: as_optional_name(category)?,
                leading: as_bool(leading)?,
                priority: as_u32(priority)?,
                scope: as_optional_name(scope)?,
                descr: descriptions::decode(descr)?,
            }));
            if !trees.commands.is_empty() {
                return Err(malformed());
            }
            let (rule, scopes) = decode_rules(rules)?;
            if let Some(rule) = rule {
                module.rules.insert(name.clone(), rule);
            }
            if scopes.iter().any(Option::is_some) {
                module.rule_scopes.insert(name, scopes);
            }
        }
        if module_parser {
            SourceGrammar::check_module_export(&module)?;
            for declaration in &module.declarations {
                if let Some(category) = super::categories::quotation_category(declaration) {
                    let behavior = pending_categories.remove(&category).ok_or_else(malformed)?;
                    if !meta_parsers.insert(super::categories::owner(&category)) {
                        return Err(malformed());
                    }
                    module.categories.insert(category, behavior);
                }
            }
            if !export::parser_dependencies(&module)?.is_subset(&meta_parsers) {
                return Err(malformed());
            }
            for declaration in &module.declarations {
                use fln_env::constants::{ConstantInfo, DefinitionSafety};
                let base = match environment.find(&declaration.decl) {
                    Some(ConstantInfo::Axiom(value)) if !value.is_unsafe => &value.base,
                    Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Safe => {
                        &value.base
                    }
                    _ => return Err(malformed()),
                };
                let expected = crate::Expr::const_(
                    Name::from_components([
                        "Lean",
                        if declaration.leading {
                            "ParserDescr"
                        } else {
                            "TrailingParserDescr"
                        },
                    ]),
                    Vec::new(),
                );
                if !base.level_params.is_empty()
                    || base.type_ != expected
                    || !meta_parsers.insert(declaration.decl.clone())
                {
                    return Err(malformed());
                }
                if segment_owner
                    .as_ref()
                    .is_some_and(|owner| owner != &declaration.module)
                {
                    return Err(malformed());
                }
                segment_owner = Some(declaration.module.clone());
                if super::macros::registration_key(declaration) {
                    if physical.is_some_and(|projection| {
                        projection.rule_keys().contains_key(&declaration.decl)
                    }) {
                        return Err(malformed());
                    }
                    parser_owners.insert(declaration.decl.clone(), declaration.module.clone());
                }
            }
        }
        file.import_native(&module)
            .map_err(SourceGrammar::parser_data_error)?;
    }
    if !pending_categories.is_empty() {
        return Err(malformed());
    }
    Ok(meta_parsers)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_syntax::tree::Preresolved;

    fn grammar() -> FileGrammar {
        FileGrammar::new(false, &[], Some(Name::from_components(["Consumer"])))
            .unwrap()
            .own_syntax_only()
    }

    #[test]
    fn native_journal_retains_exact_names_hygiene_sources_and_descriptions() {
        let owner = Name::from_components(["Lib"]);
        let kind = Name::str(Name::num(owner.clone(), 7), "quoted.name");
        let source: Arc<[u8]> = Arc::from(" α ".as_bytes());
        let value =
            fln_syntax::hygiene::add_macro_scope(&owner, &Name::from_components(["value"]), 9)
                .unwrap();
        let rhs = Syntax::Ident {
            info: SourceInfo::Original {
                leading: ByteSpan::new(BytePos(0), BytePos(1)).unwrap(),
                pos: BytePos(1),
                trailing: ByteSpan::new(BytePos(3), BytePos(4)).unwrap(),
                end_pos: BytePos(3),
            },
            raw_val: ByteSpan::new(BytePos(1), BytePos(3)).unwrap().into(),
            val: value.clone(),
            preresolved: vec![
                Preresolved::Namespace { ns: owner.clone() },
                Preresolved::Decl {
                    name: value,
                    fields: vec!["field.with.dot".into()],
                },
            ],
        };
        let rule = Arc::new(NotationRule {
            variables: vec![(vec![1], Name::num(Name::anonymous(), 3))],
            rhs,
            throws_unsupported: false,
            prechecked: true,
            pattern: None,
            source: Some(Arc::clone(&source)),
            starts_registration: true,
            fallbacks: Vec::new(),
        });
        let declaration = Arc::new(SyntaxDecl {
            module: owner.clone(),
            decl: kind.clone(),
            category: Some(Name::from_components(["term"])),
            leading: true,
            priority: 173,
            scope: Some(owner),
            descr: Descr::Node {
                kind: kind.clone(),
                prec: 900,
                body: Box::new(Descr::Symbol("α".into())),
            },
        });
        let module = NativeSyntaxModule {
            declarations: vec![declaration.clone()],
            categories: BTreeMap::new(),
            rules: BTreeMap::from([(kind.clone(), rule.clone())]),
            rule_scopes: BTreeMap::new(),
        };
        let base = Environment::new();
        let recorded = publish(
            &base,
            &module,
            &BTreeMap::from([(kind.clone(), source)]),
            true,
            false,
        )
        .unwrap();
        assert!(base.extension(&name()).is_none());
        assert!(!recorded.extension(&name()).unwrap().is_empty());
        let mut loaded = grammar();
        load(&recorded, &mut loaded, false).unwrap();
        assert_eq!(
            loaded.native_namespace_anchors(),
            std::slice::from_ref(&declaration.decl)
        );
        assert_eq!(
            loaded.rules().find(|(name, _)| **name == kind).unwrap().1,
            rule.as_ref()
        );
        assert!(
            loaded.export_native().unwrap().is_empty(),
            "imports are not recaptured as new entries"
        );
        assert!(matches!(
            SourceGrammar::for_environment(&recorded, None, true),
            Err(EngineExecutionError::NotImplemented { .. })
        ));
    }

    #[test]
    fn local_usage_is_recorded_without_activating_or_exporting_syntax() {
        let base = Environment::new();
        let recorded = publish(
            &base,
            &NativeSyntaxModule::default(),
            &BTreeMap::new(),
            true,
            false,
        )
        .unwrap();
        assert_eq!(recorded.extension(&name()).unwrap().len(), 1);
        let mut loaded = grammar();
        load(&recorded, &mut loaded, false).unwrap();
        assert!(loaded.export_native().unwrap().is_empty());
        assert!(loaded.native_namespace_anchors().is_empty());
        assert!(matches!(
            SourceGrammar::for_environment(&recorded, None, true),
            Err(EngineExecutionError::NotImplemented { .. })
        ));
    }

    #[test]
    fn module_local_usage_retains_its_phase_without_activating_grammar() {
        let recorded = publish(
            &Environment::new(),
            &NativeSyntaxModule::default(),
            &BTreeMap::new(),
            true,
            true,
        )
        .unwrap();
        assert_eq!(recorded.extension(&name()).unwrap().len(), 1);
        for module_system in [false, true] {
            let mut loaded = grammar();
            load(&recorded, &mut loaded, module_system).unwrap();
            assert!(loaded.export_native().unwrap().is_empty());
            assert!(loaded.native_namespace_anchors().is_empty());
            assert!(SourceGrammar::for_environment(&recorded, None, module_system).is_ok());
        }
    }

    #[test]
    fn multiline_crlf_templates_keep_the_source_view_their_unicode_spans_address() {
        let mut library =
            SourceGrammar::for_header(Some(&Name::from_components(["Lib"])), false, false, &[]);
        assert!(
            library
                .declare(
                    "notation \"quoted\" =>\r\n  α".as_bytes(),
                    |_| Resolution::Unchecked,
                    |_| false,
                )
                .unwrap()
        );
        let expected: Vec<_> = library
            .file
            .rules()
            .map(|(kind, rule)| (kind.clone(), rule.clone()))
            .collect();
        let recorded = library.record(&Environment::new()).unwrap();
        let mut loaded = grammar();
        load(&recorded, &mut loaded, false).unwrap();
        let actual: Vec<_> = loaded
            .rules()
            .map(|(kind, rule)| (kind.clone(), rule.clone()))
            .collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn registration_boundaries_survive_journals_and_scoped_replay() {
        let mut library =
            SourceGrammar::for_header(Some(&Name::from_components(["Lib"])), false, false, &[]);
        for command in [
            "syntax (name := picked) \"picked! \" num : term",
            "macro_rules | `(picked! $n:num) => `($n)",
            "namespace Choice",
            "scoped macro_rules | `(picked! 0) => `(40) | `(picked! 1) => `(41)",
            "end Choice",
        ] {
            if let Some(control) = fln_parse::command_scope::parse(command.as_bytes()).unwrap() {
                library.observe(&control);
            } else {
                assert!(
                    library
                        .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
                        .unwrap()
                );
            }
        }
        let kind = Name::from_components(["picked"]);
        let exported = library.export_native().unwrap();
        let recorded = library.record(&Environment::new()).unwrap();
        let mut loaded = grammar();
        load(&recorded, &mut loaded, false).unwrap();
        assert_eq!(
            loaded.rules().find(|(name, _)| **name == kind).unwrap().1,
            exported.rules[&kind].as_ref()
        );
        let markers = |file: &FileGrammar| {
            file.active_template_rules()[&kind]
                .cases()
                .map(|rule| rule.starts_registration)
                .collect::<Vec<_>>()
        };
        assert_eq!(markers(&loaded), [true]);
        loaded.apply(
            &fln_parse::command_scope::parse(b"open scoped Choice")
                .unwrap()
                .unwrap(),
        );
        assert_eq!(markers(&loaded), [true, false, true]);
    }

    #[test]
    fn incomplete_and_scope_split_journal_registrations_are_refused() {
        let first = NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Missing,
            throws_unsupported: false,
            prechecked: false,
            pattern: None,
            source: None,
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        let continuation = NotationRule {
            starts_registration: false,
            ..first.clone()
        };
        let row = |rule: &NotationRule, scope: Option<&Name>| {
            let (encoded, _) = encode_case(rule, &[]).unwrap();
            node("scopedRule", vec![optional_name(scope), encoded])
        };
        let first_scope = Name::from_components(["First"]);
        let second_scope = Name::from_components(["Second"]);
        for rows in [
            vec![row(&continuation, None)],
            vec![
                row(&first, Some(&first_scope)),
                row(&continuation, Some(&second_scope)),
            ],
        ] {
            assert!(decode_rules(&node("rules", rows)).is_err());
        }
        assert!(encode_rules(Some(&Arc::new(continuation.clone())), None, None).is_err());
        let complete = Arc::new(NotationRule {
            fallbacks: vec![continuation],
            ..first
        });
        assert!(
            encode_rules(
                Some(&complete),
                None,
                Some(&vec![Some(first_scope), Some(second_scope)]),
            )
            .is_err()
        );
        assert!(decode_rules(&encode_rules(Some(&complete), None, None).unwrap()).is_ok());
    }

    #[test]
    fn unsupported_macro_outcomes_roundtrip_without_becoming_missing_syntax() {
        let throwing = NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Missing,
            throws_unsupported: true,
            prechecked: false,
            pattern: None,
            source: Some(Arc::from(&b""[..])),
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        let (encoded, _) = encode_case(&throwing, &[]).unwrap();
        let decoded = decode_case(&encoded).unwrap();
        assert_eq!(decoded, throwing);
        let input = Syntax::node(Name::from_components(["decliningMacro"]), Vec::new());
        assert_eq!(
            decoded.expand_root(&input, &Name::anonymous(), 1, SourceInfo::None),
            Ok(None)
        );
    }

    #[test]
    fn checked_macro_programs_preserve_clause_sources_and_registration_boundaries() {
        let head = NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Ident {
                info: SourceInfo::None,
                raw_val: ByteSpan::new(BytePos(6), BytePos(8)).unwrap().into(),
                val: Name::from_components(["β"]),
                preresolved: Vec::new(),
            },
            throws_unsupported: false,
            prechecked: false,
            pattern: Some(Syntax::node(
                Name::from_components(["ownedKind"]),
                Vec::new(),
            )),
            source: Some(Arc::from("first β".as_bytes())),
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        let tail = NotationRule {
            rhs: Syntax::Missing,
            throws_unsupported: true,
            pattern: None,
            source: Some(Arc::from("second clause source".as_bytes())),
            starts_registration: false,
            ..head.clone()
        };
        let complete = NotationRule {
            fallbacks: vec![tail.clone()],
            ..head.clone()
        };
        let encoded = encode_macro_program(&complete).unwrap();
        assert_eq!(decode_macro_program(&encoded).unwrap(), complete);
        let legacy = encode_macro_program(&head).unwrap();
        assert_eq!(legacy.kind(), Some(&Name::str(name(), "rule")));
        assert_eq!(decode_macro_program(&legacy).unwrap(), head);
        let legacy_header = node(
            "moduleMacro",
            vec![
                atom(7),
                ident(&Name::from_components(["Provider"])),
                ident(&Name::from_components(["Provider", "macro"])),
                ident(&Name::from_components(["ownedKind"])),
                optional_name(None),
                atom(false),
                legacy.clone(),
            ],
        );
        let (restored, height) = decode_macro(&legacy_header).unwrap();
        assert_eq!(height, 7);
        assert_eq!(restored.key_module, restored.module);
        assert!(!restored.uses_raw_coercions);
        assert_eq!(*restored.rule, head);
        assert!(decode_macro_program(&node("macroProgram", vec![legacy.clone(), legacy])).is_err());
        let invalid = NotationRule {
            fallbacks: vec![head.clone()],
            ..head
        };
        assert!(encode_macro_program(&invalid).is_err());
        assert!(encode_macro_program(&tail).is_err());
    }

    #[test]
    fn a_complete_older_journal_cannot_guess_macro_outcomes() {
        let mut payload = encode(node("usage", vec![atom(false)]), &[], &[])
            .unwrap()
            .to_vec();
        payload[MAGIC.len() - 1] = 7;
        let environment = Environment::new()
            .register_extension(descriptor())
            .unwrap()
            .push_extension_entry(&name(), payload)
            .unwrap();
        assert!(SourceGrammar::for_environment(&environment, None, false).is_err());
    }

    #[test]
    fn damaged_and_oversized_native_journals_fail_before_returning_a_grammar() {
        for payload in [
            Arc::<[u8]>::from(&MAGIC[..MAGIC.len() - 1]),
            Arc::from([MAGIC, &[255; 8]].concat()),
            Arc::from(b"FLNSOURCEGRAMMAR\x01".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x02".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x03".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x04".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x05".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x06".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x07".as_slice()),
            Arc::from(b"FLNSOURCEGRAMMAR\x08".as_slice()),
        ] {
            let env = Environment::new()
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&name(), payload)
                .unwrap();
            for module_system in [false, true] {
                assert!(SourceGrammar::for_environment(&env, None, module_system).is_err());
            }
        }
        let source = vec![0; MAX_ROW_BYTES + 1];
        assert!(matches!(
            encode(node("usage", vec![atom(false)]), &[], &source),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
        let mut descr =
            descriptions::encode(&Descr::Const(Name::from_components(["term"]))).unwrap();
        let Syntax::Node { args, .. } = &mut descr else {
            unreachable!()
        };
        args[0] = atom("(const \"1\")");
        assert!(
            descriptions::decode(&descr).is_err(),
            "a name ordinal must match its exact table position"
        );
    }
}
