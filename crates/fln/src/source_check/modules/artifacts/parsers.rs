//! Pinned parser registration metadata and executable data for source modules.
//!
//! ParserInfo collectors are part of the artifact contract. Token rows retain
//! duplicates and source order, while kind rows follow the pin's persistent
//! hash-map traversal and are global even for a scoped parser registration.
//! Unclassified aliases refuse the artifact rather than inventing registrations.
use super::*;
use crate::source_check::grammar::ArtifactCategory;
use fln_core::name::LeafView;
use fln_olean::ir::IrDecl;
use fln_olean::source_extensions::ParserAttributeEntry;
use fln_olean::source_extensions::macros::MacroEntry;
use fln_olean::source_extensions::parsers::{LeadingIdentBehavior, ParserEntry, ParserEntryKind};
use fln_parse::extensions::{Descr, IdentBehavior, NativeSyntaxModule, SyntaxDecl};

const MAX_DEPTH: usize = 64;

pub(super) struct ParserArtifacts {
    entries: Vec<ParserEntry>,
    attributes: Vec<ParserAttributeEntry>,
    macros: Vec<MacroEntry>,
    meta: Vec<Name>,
    phase_only: Vec<Name>,
    signatures: Vec<CompilerSignature>,
    declarations: Vec<IrDecl>,
    pub all_meta_names: BTreeSet<Name>,
}

impl ParserArtifacts {
    pub fn install(&self, metadata: &mut SourceMetadata, private: bool) {
        metadata.parsers.extend(self.entries.iter().cloned());
        metadata
            .parser_attributes
            .extend(self.attributes.iter().cloned());
        metadata.macros.extend(self.macros.iter().cloned());
        metadata.meta.extend(self.meta.iter().cloned());
        if !self.phase_only.is_empty() {
            metadata.meta.extend(self.phase_only.iter().cloned());
            metadata.meta.sort_by(Name::quick_cmp);
        }
        if private {
            metadata.decl_meta.extend(self.meta.iter().cloned());
        }
        metadata
            .compiler_signatures
            .extend(self.signatures.iter().cloned());
        metadata.meta_ir.extend(self.declarations.iter().cloned());
    }
}

fn error(module: &Name, error: crate::EngineExecutionError) -> SourceModuleCheckError {
    SourceModuleCheckError::Replay {
        module: module.clone(),
        error: Box::new(error),
    }
}

fn unsupported(module: &Name, feature: &'static str) -> SourceModuleCheckError {
    error(
        module,
        crate::EngineExecutionError::NotImplemented { feature },
    )
}

pub(super) fn capture(
    name: &Name,
    base: &Environment,
    checked: &Engine,
    public: Option<&Environment>,
    physical_imports: Option<&crate::imported_parsers::SourceParserProjection>,
    local_meta: &[Name],
    meter: &mut Meter,
) -> Result<ParserArtifacts, SourceModuleCheckError> {
    let private = checked.environment();
    // Bound every full scan, including inherited parser data. Only the
    // module's new records consume the aggregate SourceModuleCheckLimits.
    let data = crate::source_check::grammar::artifact_export(
        name,
        base,
        private,
        public,
        physical_imports,
        grammar::ParserArtifactLimits {
            work: meter.limits.max_work,
            bytes: meter.limits.max_extension_bytes,
        },
        grammar::ParserArtifactLimits {
            work: meter.limits.max_work.saturating_sub(meter.work),
            bytes: meter.limits.max_extension_bytes.saturating_sub(meter.bytes),
        },
    )
    .map_err(|cause| error(name, cause))?;
    meter.work(data.work)?;
    meter.bytes(data.bytes)?;
    let entries = registrations(
        name,
        &data.own,
        &data.own_categories,
        &data.imported_descriptions,
        meter,
    )?;
    let attributes = category_attributes(name, &data.own_categories, meter)?;
    let mut producers = code_producers(
        name,
        &data.own,
        &data.imported_descriptions,
        &data.imported_code_dependencies,
        meter,
    )?;
    for category in &data.own_categories {
        meter.work(1)?;
        producers.insert(category.declaration.clone());
    }
    for definition in &data.own_macros {
        meter.work(1)?;
        producers.insert(definition.declaration.clone());
    }
    // Only definitions with the exact checked nullary constructor body have
    // executable data. The family, constructor and any generated index
    // carry phase tags alone.
    let mut phase_only = Vec::new();
    let mut marker_types = BTreeSet::new();
    let mut marker_values = Vec::new();
    for owner in local_meta {
        meter.work(1)?;
        if !public.is_some_and(|env| env.contains(owner)) || !producers.insert(owner.clone()) {
            return Err(unsupported(
                name,
                "source meta marker without a unique public owner",
            ));
        }
        match private.find(owner) {
            Some(ConstantInfo::Induct(ty)) if matches!(ty.ctors.as_slice(), [ctor] if grammar::is_marker_type(private, owner, ctor)) =>
            {
                marker_types.insert(owner.clone());
                phase_only.push(owner.clone());
            }
            Some(ConstantInfo::Ctor(ctor)) if marker_types.contains(&ctor.induct) => {
                phase_only.push(owner.clone());
            }
            Some(ConstantInfo::Defn(value))
                if marker_types.contains(&owner.parent())
                    && phase::is_marker_index(value, &owner.parent()) =>
            {
                phase_only.push(owner.clone());
            }
            Some(ConstantInfo::Defn(value)) => {
                if let Some(ctor) = phase::marker_constructor(private, value) {
                    producers.insert(ctor.clone());
                    marker_values.push((owner.clone(), ctor));
                } else if phase::is_unexpander_def(value) {
                    phase_only.push(owner.clone());
                } else {
                    return Err(unsupported(
                        name,
                        "source meta marker is not a constructor value",
                    ));
                }
            }
            _ => return Err(unsupported(name, "unsupported checked source meta marker")),
        }
    }
    reject_executable_overrides(
        name,
        checked,
        &producers,
        !data.own_macros.is_empty(),
        data.own_macros
            .iter()
            .any(|definition| definition.uses_scalar_coercions),
        data.own_macros
            .iter()
            .any(|definition| definition.uses_raw_coercions),
        meter,
    )?;
    let mut declarations = if data.own.declarations.is_empty() && data.own_categories.is_empty() {
        Vec::new()
    } else {
        let defaults = crate::source_check::grammar::ParserIrLimits::default();
        let compiled = crate::source_check::grammar::compile_module_parser_ir(
            private,
            public,
            &data.own,
            &data.imported_descriptions,
            crate::source_check::grammar::ParserIrLimits {
                max_nodes: defaults
                    .max_nodes
                    .min(meter.limits.max_work.saturating_sub(meter.work)),
                max_depth: defaults.max_depth,
                max_bytes: defaults
                    .max_bytes
                    .min(meter.limits.max_extension_bytes.saturating_sub(meter.bytes)),
            },
        )
        .map_err(|cause| error(name, cause))?;
        meter.work(compiled.work)?;
        meter.bytes(compiled.bytes)?;
        compiled.declarations
    };
    let mut macros = Vec::new();
    for definition in &data.own_macros {
        let defaults = crate::source_check::grammar::MacroDeclarationLimits::default();
        let usage = crate::source_check::grammar::validate_source_macro(
            definition,
            private,
            public,
            crate::source_check::grammar::MacroDeclarationLimits {
                max_nodes: defaults
                    .max_nodes
                    .min(meter.limits.max_work.saturating_sub(meter.work)),
                max_bytes: defaults
                    .max_bytes
                    .min(meter.limits.max_extension_bytes.saturating_sub(meter.bytes)),
                ..defaults
            },
        )
        .map_err(|cause| error(name, cause))?;
        meter.work(usage.work)?;
        meter.bytes(usage.bytes)?;
        let defaults = crate::ir::source_macros::Limits::default();
        let compiled = crate::ir::source_macros::compile(
            definition,
            crate::ir::source_macros::Limits {
                max_nodes: defaults
                    .max_nodes
                    .min(meter.limits.max_work.saturating_sub(meter.work)),
                max_bytes: defaults
                    .max_bytes
                    .min(meter.limits.max_extension_bytes.saturating_sub(meter.bytes)),
                ..defaults
            },
        )
        .map_err(|cause| error(name, cause))?;
        meter.work(compiled.work)?;
        meter.bytes(compiled.bytes)?;
        declarations.extend(compiled.module.decls);
        macros.push(MacroEntry {
            key: definition.key.clone(),
            declaration: definition.declaration.clone(),
            scope: definition.scope.clone(),
        });
    }
    declarations.extend(
        marker_values
            .iter()
            .map(|(owner, ctor)| grammar::marker_ir(owner.clone(), ctor.clone())),
    );
    let mut meta: Vec<_> = data
        .own
        .declarations
        .iter()
        .map(|declaration| declaration.decl.clone())
        .chain(
            data.own_categories
                .iter()
                .map(|category| category.declaration.clone()),
        )
        .chain(
            data.own_macros
                .iter()
                .map(|definition| definition.declaration.clone()),
        )
        .chain(marker_values.into_iter().map(|(owner, _)| owner))
        .collect();
    meta.sort_by(Name::quick_cmp);
    let signatures = declarations
        .iter()
        .map(|declaration| CompilerSignature::from_ir(declaration, false))
        .collect();
    Ok(ParserArtifacts {
        entries,
        attributes,
        macros,
        meta,
        phase_only,
        signatures,
        declarations,
        all_meta_names: data.all_meta_names,
    })
}

/// `registerParserCategory` registers the category's parser attribute separately
/// from its parser-extension entry. Only exact source category receipts confer
/// that authority; a generic category entry need not have an attribute builder.
fn category_attributes(
    module: &Name,
    categories: &[ArtifactCategory],
    meter: &mut Meter,
) -> Result<Vec<ParserAttributeEntry>, SourceModuleCheckError> {
    let mut attributes = Vec::new();
    for category in categories {
        meter.work(1)?;
        let LeafView::Str(leaf) = category.category.leaf_view() else {
            return Err(unsupported(
                module,
                "source category lacks an attribute name",
            ));
        };
        let attribute = Name::str(category.category.parent(), format!("{leaf}_parser"));
        for entry in [&attribute, &category.category, &category.declaration] {
            meter.bytes(entry.to_canonical_bytes().len())?;
        }
        attributes.push(ParserAttributeEntry {
            attribute,
            category: category.category.clone(),
            declaration: category.declaration.clone(),
        });
    }
    Ok(attributes)
}

/// Inlining a saved alias description is valid only while its actual executable
/// definition has no overriding extern/replacement/noncomputable registration.
/// Inspect just the transitive aliases used by this module's emitted producers.
fn code_producers(
    module: &Name,
    own: &NativeSyntaxModule,
    imported: &BTreeMap<Name, SyntaxDecl>,
    imported_code_dependencies: &BTreeMap<Name, BTreeSet<Name>>,
    meter: &mut Meter,
) -> Result<BTreeSet<Name>, SourceModuleCheckError> {
    meter.work(imported.len().saturating_add(own.declarations.len()))?;
    let mut descriptions: BTreeMap<_, _> = imported
        .iter()
        .map(|(name, declaration)| (name.clone(), declaration))
        .collect();
    for declaration in &own.declarations {
        if descriptions
            .insert(declaration.decl.clone(), declaration)
            .is_some()
        {
            return Err(unsupported(module, "duplicate checked parser description"));
        }
    }
    let mut producers = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut pending: Vec<_> = own
        .declarations
        .iter()
        .map(|decl| decl.decl.clone())
        .collect();
    while let Some(producer) = pending.pop() {
        meter.work(1)?;
        if !visited.insert(producer.clone()) {
            continue;
        }
        producers.insert(producer.clone());
        let declaration = descriptions
            .get(&producer)
            .ok_or_else(|| unsupported(module, "parser code lacks a checked alias description"))?;
        if let Some(dependencies) = imported_code_dependencies.get(&producer) {
            meter.work(dependencies.len())?;
            producers.extend(dependencies.iter().cloned());
        }
        let mut stack = vec![&declaration.descr];
        while let Some(descr) = stack.pop() {
            meter.work(1)?;
            match descr {
                Descr::Parser(alias) => pending.push(alias.clone()),
                Descr::Unary(_, body)
                | Descr::Node { body, .. }
                | Descr::TrailingNode { body, .. }
                | Descr::NodeWithAntiquot(_, _, body) => stack.push(body),
                Descr::Binary(_, left, right) => {
                    stack.push(left);
                    stack.push(right);
                }
                Descr::SepBy { item, parser, .. } => {
                    stack.push(item);
                    stack.push(parser);
                }
                _ => {}
            }
        }
    }
    Ok(producers)
}

fn reject_executable_overrides(
    module: &Name,
    checked: &Engine,
    producers: &BTreeSet<Name>,
    has_macros: bool,
    has_scalar_coercions: bool,
    has_raw_coercions: bool,
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    if producers.is_empty() {
        return Ok(());
    }
    let private = checked.environment();
    // The exact executable view supplies hidden Name-model bodies and the
    // initialization set for all transitive helpers. Source lookup continues
    // to use the public logical environment throughout this validation.
    let runtime = if checked.has_checked_runtime_imports() {
        let (runtime, work, bytes) = checked
            .runtime_environment_with_usage(crate::IngressLimits {
                max_nodes: meter.limits.max_work.saturating_sub(meter.work),
                max_literal_bytes: meter.limits.max_extension_bytes.saturating_sub(meter.bytes),
                ..Default::default()
            })
            .map_err(|cause| error(module, crate::EngineExecutionError::Ingress(cause)))?;
        meter.work(work)?;
        meter.bytes(bytes)?;
        Some(runtime)
    } else {
        None
    };
    let environment = runtime
        .as_ref()
        .map_or(private, |runtime| &runtime.environment);
    let runtime_initializers = runtime
        .as_ref()
        .map_or(checked.runtime_initializers.as_ref(), |runtime| {
            runtime.runtime_initializers.as_ref()
        });
    if has_macros {
        let work = crate::source_check::grammar::validate_source_macro_model(
            environment,
            runtime_initializers,
            meter.limits.max_work.saturating_sub(meter.work),
        )
        .map_err(|cause| error(module, cause))?;
        meter.work(work)?;
    }
    if has_scalar_coercions {
        let work = crate::source_check::grammar::validate_source_macro_coercions_model(
            environment,
            runtime_initializers,
            meter.limits.max_work.saturating_sub(meter.work),
        )
        .map_err(|cause| error(module, cause))?;
        meter.work(work)?;
    }
    if has_raw_coercions {
        let work = crate::source_check::grammar::validate_source_macro_raw_coercions_model(
            environment,
            runtime_initializers,
            meter.limits.max_work.saturating_sub(meter.work),
        )
        .map_err(|cause| error(module, cause))?;
        meter.work(work)?;
    }
    let (work, bytes) = crate::imported_parsers::check_parser_code_dependencies(
        environment,
        module,
        producers,
        runtime_initializers,
        meter.limits.max_work.saturating_sub(meter.work),
        meter.limits.max_extension_bytes.saturating_sub(meter.bytes),
    )
    .map_err(|cause| {
        if cause.is_resource() {
            SourceModuleCheckError::Limit {
                resource: "parser executable dependencies",
                limit: meter.limits.max_work,
            }
        } else {
            unsupported(module, "source parser data has an executable override")
        }
    })?;
    meter.work(work)?;
    meter.bytes(bytes)?;
    Ok(())
}

#[derive(Default)]
struct Info {
    tokens: Vec<String>,
    /// Insertion order within each collision bucket, before final traversal.
    kinds: Vec<Name>,
}

struct AliasCollector {
    tokens: &'static str,
    kinds: &'static str,
}

fn alias_collectors() -> Option<&'static BTreeMap<&'static str, AliasCollector>> {
    static TABLE: std::sync::OnceLock<Option<BTreeMap<&str, AliasCollector>>> =
        std::sync::OnceLock::new();
    TABLE
        .get_or_init(|| {
            let mut rows = include_str!("parsers/collectors.tsv").lines();
            let (_, commit) = rows.next()?.rsplit_once(' ')?;
            let pin = include_str!("../../../../../../SUITE.lock")
                .lines()
                .find(|line| line.starts_with("reference leanprover/lean4 "))?
                .split_whitespace()
                .find_map(|field| field.strip_prefix("commit="))?;
            if commit != pin {
                return None;
            }
            let mut table = BTreeMap::new();
            for row in rows {
                let (key, data) = row.split_once("\ttokens=")?;
                let (tokens, kinds) = data.split_once("\tkinds=")?;
                if key.is_empty()
                    || table
                        .insert(key, AliasCollector { tokens, kinds })
                        .is_some()
                {
                    return None;
                }
            }
            Some(table)
        })
        .as_ref()
}

struct Collector<'a> {
    module: &'a Name,
    descriptions: BTreeMap<Name, &'a SyntaxDecl>,
    active: BTreeSet<Name>,
    meter: &'a mut Meter,
}

fn simple_name(name: &Name) -> Option<&str> {
    if !name.parent().is_anonymous() {
        return None;
    }
    match name.leaf_view() {
        LeafView::Str(value) => Some(value),
        _ => None,
    }
}

fn name(value: &str) -> Name {
    Name::from_components([value])
}

/// The pin's Char.isWhitespace deliberately excludes vertical tab, form feed
/// and Unicode whitespace. Rust's trim or trim_ascii would change these tokens.
fn trim_symbol(value: &str) -> &str {
    value.trim_matches([' ', '\t', '\r', '\n'])
}

impl Collector<'_> {
    fn constant(&mut self, alias: &Name) -> Result<Info, SourceModuleCheckError> {
        let row = simple_name(alias)
            .and_then(|key| alias_collectors()?.get(key))
            .ok_or_else(|| unsupported(self.module, "source parser alias registration metadata"))?;
        let mut info = Info::default();
        for token in row.tokens.split_ascii_whitespace() {
            info.tokens.extend(self.token(token)?.tokens);
        }
        // A parser's traversal preserves insertion order within each
        // unsplit collision bucket. Composing collectors can only split
        // buckets further, so replaying this order gives the same union.
        for kind in row.kinds.split_ascii_whitespace() {
            self.kind(&mut info, Name::from_components(kind.split('.')))?;
        }
        Ok(info)
    }

    fn token(&mut self, value: &str) -> Result<Info, SourceModuleCheckError> {
        let value = trim_symbol(value);
        if value.is_empty() {
            return Err(unsupported(self.module, "empty source parser token"));
        }
        self.meter.work(1)?;
        self.meter.bytes(value.len())?;
        Ok(Info {
            tokens: vec![value.to_owned()],
            kinds: Vec::new(),
        })
    }

    fn kind(&mut self, info: &mut Info, kind: Name) -> Result<(), SourceModuleCheckError> {
        if kind.is_anonymous() {
            return Err(unsupported(
                self.module,
                "anonymous source parser node kind",
            ));
        }
        self.meter.work(1)?;
        self.meter.bytes(kind.to_canonical_bytes().len())?;
        info.kinds.push(kind);
        Ok(())
    }

    /// collectTokens prepends, whereas collectKinds inserts into a set. Function
    /// composition consequently visits token lists left-to-right and kinds in
    /// the opposite order. Neither sequence is sorted or deduplicated here.
    fn sequence(
        &mut self,
        mut left: Info,
        mut right: Info,
    ) -> Result<Info, SourceModuleCheckError> {
        self.meter
            .work(right.tokens.len().saturating_add(left.kinds.len()))?;
        left.tokens.append(&mut right.tokens);
        right.kinds.append(&mut left.kinds);
        left.kinds = right.kinds;
        Ok(left)
    }

    fn antiquot(&mut self, kind: &Name) -> Result<Info, SourceModuleCheckError> {
        let mut info = Info::default();
        // mkAntiquot -> antiquotExpr and the optional named antiquotation.
        for token in ["$", "$", "_", "(", ")", ":"] {
            info.tokens.extend(self.token(token)?.tokens);
        }
        self.kind(&mut info, name("antiquotName"))?;
        self.kind(&mut info, name("antiquotNestedExpr"))?;
        self.kind(&mut info, Name::str(kind.clone(), "antiquot"))?;
        Ok(info)
    }

    fn splice(
        &mut self,
        kind: &str,
        mut body: Info,
        suffix: &str,
    ) -> Result<Info, SourceModuleCheckError> {
        let mut prefix = Info::default();
        // withoutInfo suppresses body collectors in the bracketed alternative.
        for token in ["$", "$", "[", "]", suffix] {
            prefix.tokens.extend(self.token(token)?.tokens);
        }
        self.kind(&mut prefix, name("null"))?;
        self.kind(&mut prefix, Name::str(name(kind), "antiquot_scope"))?;
        body.tokens.extend(self.token(suffix)?.tokens);
        self.sequence(prefix, body)
    }

    fn descr(&mut self, descr: &Descr, depth: usize) -> Result<Info, SourceModuleCheckError> {
        self.meter.work(1)?;
        if depth > MAX_DEPTH {
            return Err(SourceModuleCheckError::Limit {
                resource: "parser registration depth",
                limit: MAX_DEPTH,
            });
        }
        match descr {
            Descr::Symbol(symbol) => self.token(symbol),
            Descr::UnicodeSymbol(unicode, ascii, _) => {
                let unicode = self.token(unicode)?;
                let ascii = self.token(ascii)?;
                self.sequence(unicode, ascii)
            }
            Descr::NonReservedSymbol(_, _) | Descr::Cat(_, _) => Ok(Info::default()),
            Descr::Node { kind, body, .. } | Descr::TrailingNode { kind, body, .. } => {
                let mut info = self.descr(body, depth + 1)?;
                self.kind(&mut info, kind.clone())?;
                Ok(info)
            }
            Descr::NodeWithAntiquot(_, kind, body) => {
                let antiquot = self.antiquot(kind)?;
                let mut body = self.descr(body, depth + 1)?;
                self.kind(&mut body, kind.clone())?;
                self.sequence(antiquot, body)
            }
            Descr::Parser(parser) => {
                if !self.active.insert(parser.clone()) {
                    return Err(unsupported(self.module, "cyclic source parser alias"));
                }
                let declaration = self.descriptions.get(parser).copied().ok_or_else(|| {
                    unsupported(
                        self.module,
                        "parser registration lacks checked alias description",
                    )
                })?;
                let result = self.descr(&declaration.descr, depth + 1);
                self.active.remove(parser);
                result
            }
            Descr::Binary(alias, left, right)
                if matches!(simple_name(alias), Some("andthen" | "orelse")) =>
            {
                let left = self.descr(left, depth + 1)?;
                let right = self.descr(right, depth + 1)?;
                self.sequence(left, right)
            }
            Descr::Const(alias) if simple_name(alias) == Some("hygieneInfo") => {
                // Preserve the ordinary node before the antiquotation in
                // the pre-traversal event stream as well.
                let antiquot = self.antiquot(alias)?;
                let mut ordinary = Info::default();
                self.kind(&mut ordinary, alias.clone())?;
                self.sequence(antiquot, ordinary)
            }
            Descr::Const(alias) => self.constant(alias),
            Descr::Unary(alias, body) => {
                let mut body = self.descr(body, depth + 1)?;
                match simple_name(alias) {
                    Some("optional") => self.splice("optional", body, "?"),
                    Some("many" | "many1" | "manyIndent" | "many1Indent") => {
                        self.splice("many", body, "*")
                    }
                    Some("group") => {
                        self.kind(&mut body, name("group"))?;
                        Ok(body)
                    }
                    Some("patternIgnore") => {
                        self.kind(&mut body, name("patternIgnore"))?;
                        Ok(body)
                    }
                    Some(
                        "atomic" | "lookahead" | "withPosition" | "withoutPosition" | "ppRealFill"
                        | "ppRealGroup" | "ppIndent" | "ppGroup" | "ppDedent" | "ppDedentIfGrouped",
                    ) => Ok(body),
                    Some("notFollowedBy") => Ok(Info::default()),
                    _ => Err(unsupported(
                        self.module,
                        "source parser combinator registration metadata",
                    )),
                }
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                ..
            } => {
                let body = self.descr(item, depth + 1)?;
                let suffix = format!("{}*", trim_symbol(separator));
                let body = self.splice("sepBy", body, &suffix)?;
                let separator = self.descr(parser, depth + 1)?;
                self.sequence(body, separator)
            }
            Descr::Binary(_, _, _) => Err(unsupported(
                self.module,
                "source binary parser combinator registration metadata",
            )),
        }
    }
}

/// The pin's SyntaxNodeKindSet is PersistentHashMap Name Unit: five hash bits per
/// branch, collision vectors until four distinct keys, and at most seven levels.
/// Duplicates replace in place. A Name ordering or full-hash sort is different.
fn ordered_kinds(
    events: Vec<Name>,
    meter: &mut Meter,
) -> Result<Vec<Name>, SourceModuleCheckError> {
    let mut seen = BTreeSet::new();
    let mut unique = Vec::new();
    for kind in events {
        meter.work(1)?;
        if seen.insert(kind.clone()) {
            unique.push(kind);
        }
    }
    fn partition(
        names: Vec<Name>,
        shift: u32,
        child_depth: usize,
        meter: &mut Meter,
        out: &mut Vec<Name>,
    ) -> Result<(), SourceModuleCheckError> {
        meter.work(names.len().saturating_add(32))?;
        let mut buckets: [Vec<Name>; 32] = std::array::from_fn(|_| Vec::new());
        for kind in names {
            buckets[((kind.hash() >> shift) & 31) as usize].push(kind);
        }
        for bucket in buckets {
            if bucket.len() >= 4 && child_depth < 7 {
                partition(bucket, shift + 5, child_depth + 1, meter, out)?;
            } else {
                out.extend(bucket);
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    partition(unique, 0, 2, meter, &mut out)?;
    Ok(out)
}

fn registrations(
    module: &Name,
    own: &NativeSyntaxModule,
    categories: &[ArtifactCategory],
    imported: &BTreeMap<Name, SyntaxDecl>,
    meter: &mut Meter,
) -> Result<Vec<ParserEntry>, SourceModuleCheckError> {
    meter.work(imported.len().saturating_add(own.declarations.len()))?;
    let mut descriptions: BTreeMap<_, _> = imported
        .iter()
        .map(|(name, declaration)| (name.clone(), declaration))
        .collect();
    for declaration in &own.declarations {
        if descriptions
            .insert(declaration.decl.clone(), declaration)
            .is_some()
        {
            return Err(unsupported(module, "duplicate checked parser description"));
        }
    }
    let mut collector = Collector {
        module,
        descriptions,
        active: BTreeSet::new(),
        meter,
    };
    let mut entries = Vec::new();
    let mut categories = categories.iter().peekable();
    for declaration in &own.declarations {
        // The category command installs its dispatch table before registering
        // its generated quotation parser. Interleaving these entries preserves
        // the original command order even when categories sort differently.
        if categories
            .peek()
            .is_some_and(|category| category.quotation == declaration.decl)
        {
            let category = categories.next().expect("the category was just inspected");
            collector.meter.work(1)?;
            entries.push(ParserEntry {
                scope: None,
                kind: ParserEntryKind::Category {
                    category: category.category.clone(),
                    declaration: category.declaration.clone(),
                    behavior: match category.behavior {
                        IdentBehavior::Default => LeadingIdentBehavior::Default,
                        IdentBehavior::Symbol => LeadingIdentBehavior::Symbol,
                        IdentBehavior::Both => LeadingIdentBehavior::Both,
                    },
                },
            });
        }
        let Some(category) = &declaration.category else {
            continue; // Syntax abbreviations are meta definitions, not registrations.
        };
        let info = collector.descr(&declaration.descr, 0)?;
        for token in info.tokens {
            collector.meter.work(1)?;
            entries.push(ParserEntry {
                scope: declaration.scope.clone(),
                kind: ParserEntryKind::Token(token),
            });
        }
        for kind in ordered_kinds(info.kinds, collector.meter)? {
            collector.meter.work(1)?;
            entries.push(ParserEntry {
                scope: None,
                kind: ParserEntryKind::Kind(kind),
            });
        }
        collector.meter.work(1)?;
        entries.push(ParserEntry {
            scope: declaration.scope.clone(),
            kind: ParserEntryKind::Parser {
                category: category.clone(),
                declaration: declaration.decl.clone(),
                priority: declaration.priority,
            },
        });
    }
    if categories.next().is_some() {
        return Err(unsupported(
            module,
            "source category lacks its ordered quotation registration",
        ));
    }
    Ok(entries)
}

#[cfg(test)]
mod alias_source_tests;
#[cfg(test)]
mod category_source_tests;
#[cfg(test)]
mod macro_source_tests;
#[cfg(test)]
fn macro_fixture_partition() -> crate::imported_ir::VerifiedPartition {
    crate::imported_ir::VerifiedPartition::user_fixture()
}
#[cfg(test)]
mod tests;
