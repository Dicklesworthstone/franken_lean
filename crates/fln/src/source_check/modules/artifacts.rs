//! Per-module, checked declaration products for the native Lake `.olean` facet.
use super::*;
use fln_olean::write::FreshSourceModule;
use fln_olean::write::source::{CompilerData, CompilerSignature, SourceMetadata};
use std::sync::Arc;

mod computed;
mod computed_fields;
mod ir;
mod original_kinds;
mod parsers;
pub use ir::{SourceModuleIrError, SourceModuleIrLimits, empty_ir_sig_bytes};

/// The local journal records branch arities but no Overlaps map. An empty
/// map is justified when a single discriminant separates all alternatives
/// by distinct constructors of the same family. Read the patterns from the
/// checked alternative types, without reducing the body or guessing by name.
fn disjoint_matcher(
    checked: &Environment,
    row: &fln_elab::source::matcher::journal::Row,
    mut ty: &fln_core::expr::Expr,
    meter: &mut Meter,
) -> Result<bool, SourceModuleCheckError> {
    use fln_core::expr::ExprNode;
    use std::collections::{BTreeMap, BTreeSet};

    if row.num_discrs == 0 || row.alt_fields.is_empty() {
        return Ok(false);
    }
    for _ in 0..row.prefix() {
        meter.work(1)?;
        let ExprNode::ForallE { body, .. } = ty.node() else {
            return Ok(false);
        };
        ty = body;
    }
    let mut columns = BTreeMap::new();
    for (index, fields) in row.alt_fields.iter().enumerate() {
        meter.work(1)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = ty.node()
        else {
            return Ok(false);
        };
        ty = body;
        let mut result = binder_type;
        let binders = (*fields).max(1);
        for _ in 0..binders {
            meter.work(1)?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Ok(false);
            };
            result = body;
        }
        for position in 0..row.num_discrs {
            meter.work(1)?;
            let ExprNode::App { f, a } = result.node() else {
                return Ok(false);
            };
            result = f;
            if index != 0 && !columns.contains_key(&position) {
                continue;
            }
            let mut head = a;
            while let ExprNode::App { f, .. } = head.node() {
                meter.work(1)?;
                head = f;
            }
            if let ExprNode::Const { name, .. } = head.node()
                && let Some(ConstantInfo::Ctor(ctor)) = checked.find(name)
            {
                let (family, seen) = columns
                    .entry(position)
                    .or_insert_with(|| (ctor.induct.clone(), BTreeSet::new()));
                if *family == ctor.induct && seen.insert(name.clone()) {
                    continue;
                }
            }
            columns.remove(&position);
        }
        // The motive precedes the discriminants, earlier alternatives and
        // this branch's fields (or its one Unit argument).
        if columns.is_empty()
            || !matches!(result.node(), ExprNode::BVar { idx }
                if *idx as usize == row.num_discrs + index + binders)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn append_matchers(
    module: &Name,
    base: &Environment,
    checked: &Environment,
    metadata: &mut SourceMetadata,
    meter: &mut Meter,
) -> Result<BTreeSet<Name>, SourceModuleCheckError> {
    use fln_elab::source::matcher::journal;
    use fln_env::constants::{DefinitionSafety, ReducibilityHints};
    use fln_olean::source_extensions::{MatcherAltParamInfo, MatcherInfoEntry};

    let mut local = BTreeSet::new();
    let Some(state) = checked.extension(&journal::journal_name()) else {
        return Ok(local);
    };
    for entry in state.entries() {
        meter.work(1)?;
        meter.bytes(entry.payload.len())?;
    }
    let rows = journal::read(checked).map_err(|_| SourceModuleCheckError::Extension {
        module: module.clone(),
        extension: journal::journal_name(),
        reason: "invalid matcher journal",
    })?;
    let count = |value| {
        u32::try_from(value).map_err(|_| SourceModuleCheckError::Limit {
            resource: "matcher arity",
            limit: u32::MAX as usize,
        })
    };
    let imported = journal::imported_key();
    for row in rows {
        meter.work(1)?;
        if base.contains(&row.matcher) || row.key == imported {
            continue;
        }
        let Some(ConstantInfo::Defn(def)) = checked.find(&row.matcher) else {
            continue;
        };
        if def.safety != DefinitionSafety::Safe {
            continue;
        }
        // LCNF/Main.lean shouldGenerateCode uses the registered matcher
        // even when we cannot serialize its overlap information. Only
        // locally generated abbreviations can suppress an executable entry.
        if def.hints == ReducibilityHints::Abbrev
            && journal::matcher_shaped(&row.matcher)
            && journal::find(base, &row.matcher)
                .map_err(|_| SourceModuleCheckError::Extension {
                    module: module.clone(),
                    extension: journal::journal_name(),
                    reason: "invalid inherited matcher journal",
                })?
                .is_none()
        {
            local.insert(row.matcher.clone());
        }
        if !disjoint_matcher(checked, &row, &def.base.type_, meter)? {
            continue;
        }
        let mut alt_infos = Vec::with_capacity(row.alt_fields.len());
        for fields in row.alt_fields {
            alt_infos.push(MatcherAltParamInfo {
                num_fields: count(fields)?,
                num_overlaps: 0,
                has_unit_thunk: fields == 0,
            });
        }
        metadata.matcher_infos.push(MatcherInfoEntry {
            matcher: row.matcher,
            num_params: count(row.num_params)?,
            num_discrs: count(row.num_discrs)?,
            alt_infos,
            u_elim_pos: row.u_elim_pos.map(count).transpose()?,
            discr_h_names: vec![None; row.num_discrs],
        });
    }
    Ok(local)
}

/// Export only the local generator's checked definitions. In particular a user
/// definition with the same final name, or a tag decoded from an imported
/// module, cannot cause a local compiler annotation.
fn append_no_confusion(
    module: &Name,
    base: &Environment,
    checked: &Environment,
    metadata: &mut SourceMetadata,
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    use fln_core::expr::ExprNode;
    use fln_elab::aux_recursors::{AuxRecursorError, AuxRecursors, no_confusion_journal_name};
    use fln_olean::source_extensions::{NoConfusionEntry, NoConfusionInfo};

    let invalid = || SourceModuleCheckError::Extension {
        module: module.clone(),
        extension: no_confusion_journal_name(),
        reason: "invalid or nonlocal generated no-confusion declaration",
    };
    let limit = || SourceModuleCheckError::Limit {
        resource: "no-confusion arity",
        limit: u32::MAX as usize,
    };
    let read = |env: &Environment, meter: &mut Meter| {
        if let Some(journal) = env.extension(&no_confusion_journal_name()) {
            for entry in journal.entries() {
                meter.work(1)?;
                meter.bytes(entry.payload.len())?;
            }
        }
        AuxRecursors::read_no_confusion(env).map_err(|error| match error {
            AuxRecursorError::Limit => SourceModuleCheckError::Limit {
                resource: "no-confusion journal",
                limit: meter.limits.max_extension_bytes,
            },
            _ => invalid(),
        })
    };
    let inherited = read(base, meter)?;
    for helper in read(checked, meter)?.iter() {
        meter.work(1)?;
        if inherited.contains(helper) {
            continue;
        }
        let parent = helper.parent();
        if base.contains(helper)
            || base.contains(&parent)
            || *helper != Name::str(parent.clone(), "noConfusion")
        {
            return Err(invalid());
        }
        let mut ty = &checked
            .find(helper)
            .ok_or_else(invalid)?
            .constant_val()
            .type_;
        let mut last = None;
        let mut binders = 0u32;
        while let ExprNode::ForallE {
            binder_type, body, ..
        } = ty.node()
        {
            meter.work(1)?;
            binders = binders.checked_add(1).ok_or_else(limit)?;
            last = Some(binder_type);
            ty = body;
        }
        let info = match checked.find(&parent) {
            Some(ConstantInfo::Induct(ind)) => {
                // Motive, two copies of (parameters, indices, major), then
                // one equality per pair. The positions are zero-based.
                let lhs = ind
                    .num_params
                    .checked_add(ind.num_indices)
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(limit)?;
                let rhs = lhs.checked_mul(2).ok_or_else(limit)?;
                let arity = rhs
                    .checked_add(lhs)
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(limit)?;
                if binders != arity {
                    return Err(invalid());
                }
                NoConfusionInfo::Regular { arity, lhs, rhs }
            }
            Some(ConstantInfo::Ctor(ctor)) if ctor.num_fields > 0 => {
                // The pin omits reflexive index equations and proof fields.
                // Read the actual telescope, excluding the final continuation
                // from arity and counting only its head foralls as fields.
                let mut continuation = last.ok_or_else(invalid)?;
                let arity = binders.checked_sub(1).ok_or_else(invalid)?;
                let mut fields = 0u32;
                while let ExprNode::ForallE { body, .. } = continuation.node() {
                    meter.work(1)?;
                    fields = fields.checked_add(1).ok_or_else(limit)?;
                    continuation = body;
                }
                let minimum = ctor
                    .num_fields
                    .checked_mul(2)
                    .and_then(|n| n.checked_add(ctor.num_params))
                    .and_then(|n| n.checked_add(2))
                    .ok_or_else(limit)?;
                if fields > ctor.num_fields || arity < minimum {
                    return Err(invalid());
                }
                NoConfusionInfo::PerCtor { arity, fields }
            }
            _ => return Err(invalid()),
        };
        metadata.no_confusion.push(NoConfusionEntry {
            declaration: helper.clone(),
            info,
        });
    }
    Ok(())
}

fn artifact_discrimination_key(
    key: fln_elab::instances::discr_tree::Key,
) -> fln_olean::source_extensions::DiscrTreeKey {
    use fln_elab::instances::discr_tree::Key;
    use fln_olean::source_extensions::DiscrTreeKey;
    match key {
        Key::Star => DiscrTreeKey::Star,
        Key::Other => DiscrTreeKey::Other,
        Key::Lit(value) => DiscrTreeKey::Lit(value),
        Key::FVar(id, arity) => DiscrTreeKey::FVar(id.0, arity),
        Key::Const(name, arity) => DiscrTreeKey::Const(name, arity),
        Key::Arrow => DiscrTreeKey::Arrow,
        Key::Proj(name, index, arity) => DiscrTreeKey::Proj(name, index, arity),
    }
}

fn artifact_simp_entry(
    row: fln_elab::source::scope::simp::export::Kind,
    scope: Option<Name>,
    meter: &mut Meter,
) -> Result<fln_olean::source_extensions::SimpEntry, SourceModuleCheckError> {
    use fln_elab::source::scope::simp::export::Kind;
    use fln_olean::source_extensions::{DiscrTreeKey, SimpEntry, SimpKind, SimpTheorem};
    meter.work(1)?;
    let kind = match row {
        Kind::Unfold(declaration) => SimpKind::Unfold(declaration),
        Kind::UnfoldTheorems {
            declaration,
            theorems,
        } => {
            meter.work(theorems.len())?;
            for theorem in &theorems {
                meter.bytes(theorem.to_canonical_bytes().len())?;
            }
            SimpKind::UnfoldTheorems {
                declaration,
                theorems,
            }
        }
        Kind::Theorem(theorem) => {
            meter.work(
                theorem
                    .keys
                    .len()
                    .saturating_add(theorem.level_params.len()),
            )?;
            meter.bytes(
                theorem
                    .keys
                    .len()
                    .saturating_mul(std::mem::size_of::<DiscrTreeKey>()),
            )?;
            SimpKind::Theorem(SimpTheorem {
                proof: theorem.proof,
                level_params: theorem.level_params,
                origin: theorem.origin,
                origin_reverse: theorem.origin_reverse,
                priority: theorem.priority,
                post: theorem.post,
                permutation: theorem.permutation,
                reflexive: theorem.reflexive,
                backward_reflexive: theorem.backward_reflexive,
                keys: theorem
                    .keys
                    .into_iter()
                    .map(artifact_discrimination_key)
                    .collect(),
            })
        }
    };
    Ok(SimpEntry { scope, kind })
}

/// One module's checked `.olean` facet, containing only its own constants.
#[derive(Debug, Clone)]
pub struct SourceModuleArtifact {
    pub name: Name,
    pub bytes: Vec<u8>,
    pub report: OleanModuleWriteReport,
    /// Module-system companion regions, present together. The public region
    /// exports interfaces; the private region retains checked implementations.
    /// These are source artifacts; executable IR is a separate compiler facet.
    pub companions: Option<SourceModuleCompanions>,
    /// The compiler consumes this private checked snapshot, never the caller-
    /// editable artifact bytes or the final environment of a sibling module.
    compiler: Arc<ir::CompilerInput>,
}

/// The source metadata and implementation companions of one module-system image.
#[derive(Debug, Clone)]
pub struct SourceModuleCompanions {
    pub server: Vec<u8>,
    pub private: Vec<u8>,
    pub server_report: OleanModuleWriteReport,
    pub private_report: OleanModuleWriteReport,
}

/// All products of a successfully checked import closure. No filesystem writes
/// occur here, and no partial products escape a failed check or encoding.
#[derive(Debug)]
pub struct SourceModuleBuild {
    pub checked: SourceModuleCheck,
    pub artifacts: Vec<SourceModuleArtifact>,
    /// Module snapshots reused from this process's checked build session.
    /// All returned regions are charged against this call's writer budget.
    pub reused_modules: usize,
    pub elaborated_modules: usize,
    /// Modules re-admitted from persisted records rather than elaborated.
    pub persisted_modules: usize,
    /// Each module of the closure, in build order, and how it was obtained.
    pub modules: Vec<super::persisted::ModuleProvenance>,
}

#[derive(Debug)]
pub enum SourceModuleBuildError {
    /// An ambient seed or caller-created environment has no import identity.
    UnboundBase,
    Check(SourceModuleCheckError),
    Encode {
        module: Name,
        error: OleanWriteError,
    },
}

impl std::fmt::Display for SourceModuleBuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnboundBase => f.write_str(
                "module artifacts require an empty base or rechecked .olean imports; an ambient source seed cannot be exported as a library",
            ),
            Self::Check(error) => error.fmt(f),
            Self::Encode { module, error } => write!(
                f,
                "encoding module `{}`: {error}",
                module.to_display_string()
            ),
        }
    }
}
impl std::error::Error for SourceModuleBuildError {}
impl SourceModuleBuildError {
    pub fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::UnboundBase => ("input", false, 1),
            Self::Check(error) => error.disposition(),
            Self::Encode { error, .. } => match error {
                OleanWriteError::Budget { .. } => ("resource", false, 3),
                OleanWriteError::Unsupported { .. } => ("unsupported", false, 3),
                OleanWriteError::Contract { .. } | OleanWriteError::Region(_) => {
                    ("internal-fault", false, 4)
                }
            },
        }
    }
}

pub(super) struct PendingArtifact {
    public: Arc<ArtifactData>,
    private: Option<Arc<ArtifactData>>,
    compiler: Arc<ir::CompilerInput>,
}

pub(super) struct ArtifactImports<'a> {
    pub environment: &'a Environment,
    pub parsers: Option<&'a crate::imported_parsers::SourceParserProjection>,
}

#[derive(Debug)]
struct ArtifactData {
    name: Name,
    imports: Vec<OleanModuleImport>,
    constants: Vec<ConstantInfo>,
    metadata: SourceMetadata,
}

/// Every artifact must name its entire external base, directly or through local
/// dependencies. Import receipts project that base per module; legacy explicit
/// Engine callers must supply the exact world themselves. Neither path may
/// let an unrelated external sibling leak names into a module's declarations.
pub(super) fn validate_import_scope(
    base: &Engine,
    index: usize,
    dependencies: &[usize],
    plan: &graph::Plan,
    modules: &[SourceModuleInput<'_>],
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    meter.work(modules.len())?;
    let local: BTreeSet<_> = modules.iter().map(|module| module.name).collect();
    let mut work = Vec::new();
    for source in dependencies.iter().copied().chain(std::iter::once(index)) {
        for import in &plan.headers[source].imports {
            meter.work(1)?;
            if !local.contains(import) {
                work.push(import.clone());
            }
        }
    }
    let mut visible = BTreeSet::new();
    while let Some(import) = work.pop() {
        meter.work(1)?;
        if visible.insert(import.clone())
            && let Some(dependencies) = base.imported_module_dependencies.get(&import)
        {
            meter.work(dependencies.len())?;
            work.extend(dependencies.iter().cloned());
        }
    }
    for import in base.imported_modules() {
        meter.work(1)?;
        if !visible.contains(import) {
            return Err(SourceModuleCheckError::AmbientImport {
                module: modules[index].name.clone(),
                import: import.clone(),
            });
        }
    }
    Ok(())
}

impl ArtifactData {
    fn capture(
        name: &Name,
        header: &SourceHeader,
        base: &Environment,
        checked: &Environment,
        computed: &[computed::Family],
        meter: &mut Meter,
    ) -> Result<(Self, BTreeSet<Name>), SourceModuleCheckError> {
        // The pin reconstructs equation provenance from the checked theorems.
        // Its persistent eqnOptionsExt stores only nondefault definition-time choices.
        if let Some(journal) =
            checked.extension(&fln_elab::source::scope::simp::equations::journal_name())
        {
            for entry in journal.entries() {
                meter.bytes(entry.payload.len())?;
            }
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let (equation_options, work) =
            fln_elab::source::scope::simp::equations::export_options(base, checked, remaining)
                .map_err(|error| match error {
                    fln_elab::source::scope::simp::SimpSetError::Limit => {
                        SourceModuleCheckError::Limit {
                            resource: "module work",
                            limit: meter.limits.max_work,
                        }
                    }
                    _ => SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::source::scope::simp::equations::journal_name(),
                        reason: "invalid equation-generation provenance",
                    },
                })?;
        meter.work(work)?;
        let mut constants = Vec::new();
        for (_, constant) in checked.constants_added_since(base) {
            meter.work(1)?;
            constants.push(constant.clone());
        }
        validate_source_header(name, header)?;
        let imports = contexts::source_imports(header);
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let exported = fln_elab::instances::export::registrations(base, checked, remaining)
            .map_err(|error| match error {
                fln_elab::instances::InstanceRegistryError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::instances::export::journal_name(),
                    reason: "invalid class or instance metadata export",
                },
            })?;
        let (registrations, work) = exported.ok_or_else(|| SourceModuleCheckError::Extension {
            module: name.clone(),
            extension: fln_elab::instances::export::journal_name(),
            reason: "instance registration ownership, scope, or exact indexing is unsupported",
        })?;
        meter.work(work)?;
        meter.bytes(registrations.bytes_examined)?;
        let mut metadata = SourceMetadata {
            equation_options,
            ..SourceMetadata::default()
        };
        for class in registrations.classes {
            meter.bytes(
                4 * (class.parameters.out_params.len() + class.parameters.out_level_params.len()),
            )?;
            metadata
                .classes
                .push(fln_olean::source_extensions::ClassEntry {
                    name: class.name,
                    out_params: class.parameters.out_params,
                    out_level_params: class.parameters.out_level_params,
                });
        }
        for instance in registrations.instances {
            use fln_olean::source_extensions::{DiscrTreeKey, InstanceEntry};
            meter.work(1)?;
            meter.bytes(instance.synth_order.len().saturating_mul(4))?;
            meter.bytes(
                instance
                    .keys
                    .len()
                    .saturating_mul(std::mem::size_of::<DiscrTreeKey>()),
            )?;
            let keys = instance
                .keys
                .into_iter()
                .map(artifact_discrimination_key)
                .collect();
            metadata.instances.push(InstanceEntry {
                declaration: instance.declaration,
                value: instance.value,
                priority: instance.priority,
                synth_order: instance.synth_order,
                scope: instance.scope,
                keys,
            });
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let simps = fln_elab::source::scope::simp::export::registrations(base, checked, remaining)
            .map_err(|error| match error {
                fln_elab::source::scope::simp::SimpSetError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: meter.limits.max_work,
                    }
                }
                fln_elab::source::scope::simp::SimpSetError::UnsupportedDeclaration(_) => {
                    SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::source::scope::simp::export::journal_name(),
                        reason: "simp export requires registration-time metadata for supported equality proofs, checked equation theorems, or reducible definitions",
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::source::scope::simp::export::journal_name(),
                    reason: "invalid simp metadata export",
                },
            })?;
        meter.work(simps.work)?;
        meter.bytes(simps.bytes_examined)?;
        for row in simps.entries {
            metadata.simp.push(artifact_simp_entry(row, None, meter)?);
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let named_simps =
            fln_elab::source::scope::simp::named::export::registrations(base, checked, remaining)
                .map_err(|error| match error {
                    fln_elab::source::scope::simp::SimpSetError::Limit => {
                        SourceModuleCheckError::Limit {
                            resource: "module work",
                            limit: meter.limits.max_work,
                        }
                    }
                    fln_elab::source::scope::simp::SimpSetError::UnsupportedDeclaration(_) => {
                        SourceModuleCheckError::Extension {
                            module: name.clone(),
                            extension: fln_elab::source::scope::simp::named::journal_name(),
                            reason: "named simp export requires registration-time metadata for supported equality proofs, checked equation theorems, or reducible definitions",
                        }
                    }
                    _ => SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::source::scope::simp::named::journal_name(),
                        reason: "invalid named simp metadata export",
                    },
                })?;
        meter.work(named_simps.work)?;
        meter.bytes(named_simps.bytes_examined)?;
        for row in named_simps.entries {
            if row.set == Name::from_components(["method_specs_simp"]) {
                metadata
                    .method_specs_simp
                    .push(artifact_simp_entry(row.kind, row.scope, meter)?);
            }
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let defaults = fln_elab::instances::defaults::registrations(base, checked, remaining)
            .map_err(|error| match error {
                fln_elab::instances::InstanceRegistryError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::instances::defaults::journal_name(),
                    reason: "invalid default instance metadata export",
                },
            })?;
        meter.work(defaults.work)?;
        meter.bytes(defaults.bytes_examined)?;
        for row in defaults.entries {
            meter.work(1)?;
            metadata
                .defaults
                .push(fln_olean::source_extensions::DefaultEntry {
                    class: row.class,
                    declaration: row.candidate.declaration,
                    priority: row.candidate.priority,
                });
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let exported = fln_elab::implemented_by::export::registrations(base, checked, remaining)
            .map_err(|error| match error {
                fln_elab::implemented_by::ImplementedByError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::implemented_by::journal_name(),
                    reason: "invalid executable attribute metadata export",
                },
            })?;
        let rows = exported.ok_or_else(|| SourceModuleCheckError::Extension {
            module: name.clone(),
            extension: fln_elab::implemented_by::journal_name(),
            reason: "executable attributes must belong to declarations defined in this module",
        })?;
        meter.work(rows.work)?;
        meter.bytes(rows.bytes_examined)?;
        for (declaration, implementation) in rows.entries {
            meter.work(1)?;
            metadata
                .implemented_by
                .push(fln_olean::source_extensions::ImplementedByEntry {
                    declaration,
                    implementation,
                });
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let exported = fln_elab::externs::export::registrations(base, checked, remaining).map_err(
            |error| match error {
                fln_elab::externs::ExternError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::externs::journal_name(),
                    reason: "invalid executable attribute metadata export",
                },
            },
        )?;
        let rows = exported.ok_or_else(|| SourceModuleCheckError::Extension {
            module: name.clone(),
            extension: fln_elab::externs::journal_name(),
            reason: "executable attributes must belong to declarations defined in this module",
        })?;
        meter.work(rows.work)?;
        meter.bytes(rows.bytes_examined)?;
        for (declaration, entries) in rows.entries {
            use fln_elab::externs::ExternEntry as Native;
            use fln_olean::source_extensions::{ExternAttribute, ExternEntry as Wire};
            meter.work(entries.len().saturating_add(1))?;
            metadata.externs.push(ExternAttribute {
                declaration,
                entries: entries
                    .into_iter()
                    .map(|entry| match entry {
                        Native::Adhoc { backend } => Wire::Adhoc { backend },
                        Native::Inline { backend, pattern } => Wire::Inline { backend, pattern },
                        Native::Standard { backend, symbol } => Wire::Standard { backend, symbol },
                        Native::Opaque => Wire::Opaque,
                    })
                    .collect(),
            });
        }
        use fln_elab::macro_inline::{Kind, MacroInlineError};
        use fln_olean::source_extensions::{InlineEntry, InlineKind};
        let mut tagged = BTreeSet::new();
        for kind in Kind::ALL {
            let invalid = |reason| SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: kind.journal_name(),
                reason,
            };
            let remaining = meter.limits.max_work.saturating_sub(meter.work);
            let inline = fln_elab::macro_inline::export::registrations(
                base, checked, kind, remaining,
            )
            .map_err(|error| match error {
                MacroInlineError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => invalid("invalid inline metadata export"),
            })?
            .ok_or_else(|| {
                invalid("inlining attributes must belong to declarations defined in this module")
            })?;
            meter.work(inline.work)?;
            meter.bytes(inline.bytes_examined)?;
            let wire = match kind {
                Kind::MacroInline => InlineKind::MacroInline,
                Kind::AlwaysInline => InlineKind::AlwaysInline,
                Kind::Inline => InlineKind::Inline,
                Kind::NoInline => InlineKind::NoInline,
                Kind::InlineIfReduce => InlineKind::InlineIfReduce,
            };
            for declaration in inline.declarations {
                meter.work(1)?;
                if !tagged.insert(declaration.clone()) {
                    return Err(invalid(
                        "conflicting inlining attributes on one declaration",
                    ));
                }
                metadata.inline.push(InlineEntry {
                    declaration,
                    kind: wire,
                });
            }
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let exported = fln_elab::reducibility::export::statuses(base, checked, remaining).map_err(
            |error| match error {
                fln_elab::reducibility::ReducibilityError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::reducibility::export::journal_name(),
                    reason: "invalid reducibility metadata export",
                },
            },
        )?;
        meter.work(exported.work)?;
        let status = |status| {
            use fln_elab::reducibility::Reducibility;
            use fln_olean::source_extensions::ReducibilityStatus;
            match status {
                Reducibility::Reducible => ReducibilityStatus::Reducible,
                Reducibility::Semireducible => ReducibilityStatus::Semireducible,
                Reducibility::Irreducible => ReducibilityStatus::Irreducible,
                Reducibility::ImplicitReducible => ReducibilityStatus::ImplicitReducible,
                Reducibility::InstanceReducible => ReducibilityStatus::InstanceReducible,
            }
        };
        let mut explicit_statuses = std::collections::BTreeSet::new();
        for declaration in exported.default_semireducible {
            meter.work(1)?;
            explicit_statuses.insert(declaration);
        }
        for row in exported.owned {
            use fln_olean::source_extensions::ReducibilityEntry;
            meter.work(1)?;
            explicit_statuses.insert(row.declaration.clone());
            metadata.reducibility.push(ReducibilityEntry {
                declaration: row.declaration,
                status: status(row.status),
            });
        }
        for row in exported.imported {
            meter.work(1)?;
            metadata.reducibility_extra.push(
                fln_olean::source_extensions::ReducibilityExtraEntry {
                    scope: None,
                    declaration: row.declaration,
                    status: status(row.status),
                },
            );
        }
        // Native instances have this default in ReducibilityTable::effective.
        // Once imported, their status must come from reducibilityCore instead;
        // An explicit owned status always wins, including later overrides.
        // Known semireducible defaults (such as proof instances) deliberately
        // have no wire row and must not acquire this data-instance fallback.
        // Retagging an imported declaration preserves its original policy;
        // imported overrides belong only to reducibilityExtra above.
        for instance in &metadata.instances {
            meter.work(1)?;
            if !base.contains(&instance.declaration)
                && explicit_statuses.insert(instance.declaration.clone())
            {
                metadata
                    .reducibility
                    .push(fln_olean::source_extensions::ReducibilityEntry {
                        declaration: instance.declaration.clone(),
                        status: fln_olean::source_extensions::ReducibilityStatus::InstanceReducible,
                    });
            }
        }
        // The module's own `protected` tags: those the checked environment
        // records beyond its import base. The pin tags a declaration only in the
        // module that declares it, and writes them into that module's olean.
        let protected = |env: &Environment| {
            fln_elab::protected_names::ProtectedNames::read(env).map_err(|_| {
                SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::protected_names::journal_name(),
                    reason: "invalid protected-declaration journal",
                }
            })
        };
        let inherited = protected(base)?;
        for tagged in protected(checked)?.iter() {
            meter.work(1)?;
            if !inherited.contains(tagged) {
                metadata.protected.push(tagged.clone());
            }
        }
        // Deprecation parameters belong to the declaration's defining module.
        // Generated enum aliases use the same native journal as source attributes.
        let deprecations = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::deprecations::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::deprecations::Deprecations::read(env).map_err(|error| match error {
                fln_elab::deprecations::DeprecationError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::deprecations::journal_name(),
                    reason: "invalid deprecation journal",
                },
            })
        };
        let inherited = deprecations(base, meter)?;
        for row in deprecations(checked, meter)?.iter() {
            meter.work(1)?;
            if let Some(previous) = inherited.get(&row.declaration) {
                if previous != row {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::deprecations::journal_name(),
                        reason: "a module cannot change an imported deprecation parameter",
                    });
                }
                continue;
            }
            if base.contains(&row.declaration) {
                return Err(SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::deprecations::journal_name(),
                    reason: "a module cannot deprecate an imported declaration",
                });
            }
            metadata
                .deprecations
                .push(fln_olean::source_extensions::DeprecationEntry {
                    declaration: row.declaration.clone(),
                    new_name: row.new_name.clone(),
                    text: row.text.clone(),
                    since: row.since.clone(),
                });
        }
        // A simple persistent extension may update an imported syntax kind.
        // Export only this module's suffix, including repeated writes.
        let syntax_journal = fln_elab::deprecations::syntax_descriptor().name;
        let syntax_entries = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&syntax_journal) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::deprecations::read_syntax(env).map_err(|error| match error {
                fln_elab::deprecations::DeprecationError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: syntax_journal.clone(),
                    reason: "invalid syntax deprecation journal",
                },
            })
        };
        let inherited = syntax_entries(base, meter)?;
        let current = syntax_entries(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: syntax_journal,
                reason: "module changed inherited syntax deprecation history",
            });
        }
        for row in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            metadata.syntax_deprecations.push(
                fln_olean::source_extensions::SyntaxDeprecationEntry {
                    kind: row.kind,
                    text: row.text,
                    since: row.since,
                },
            );
        }
        // Auxiliary tags belong to the module that generated the definition;
        // dependencies' tags stay in their own artifacts, including diamonds.
        let auxiliaries = |env: &Environment| {
            fln_elab::aux_recursors::AuxRecursors::read(env).map_err(|_| {
                SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::aux_recursors::journal_name(),
                    reason: "invalid auxiliary-recursor journal",
                }
            })
        };
        let inherited = auxiliaries(base)?;
        for tagged in auxiliaries(checked)?.iter() {
            meter.work(1)?;
            if !inherited.contains(tagged) {
                if base.contains(tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::aux_recursors::journal_name(),
                        reason: "a module cannot tag an imported auxiliary recursor",
                    });
                }
                metadata.aux_recursors.push(tagged.clone());
            }
        }
        append_no_confusion(name, base, checked, &mut metadata, meter)?;
        // Compilation effects belong only to their declaring module. Preserve
        // explicit tags and generated partial-companion tags without copying
        // dependencies' journals or changing their executable interpretation.
        let noncomputable = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::noncomputable::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::noncomputable::read(env).map_err(|error| match error {
                fln_elab::noncomputable::NoncomputableError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "native noncomputable tags",
                        limit: fln_elab::noncomputable::MAX_ROWS,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::noncomputable::journal_name(),
                    reason: "invalid noncomputable-declaration journal",
                },
            })
        };
        let inherited = noncomputable(base, meter)?;
        for tagged in noncomputable(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::noncomputable::journal_name(),
                        reason: "a module cannot tag an imported noncomputable declaration",
                    });
                }
                metadata.noncomputable.push(tagged);
            }
        }
        let unbox = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::unbox::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::unbox::read(env).map_err(|error| match error {
                fln_elab::unbox::UnboxError::Limit => SourceModuleCheckError::Limit {
                    resource: "native unbox tags",
                    limit: fln_elab::unbox::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::unbox::journal_name(),
                    reason: "invalid unbox journal",
                },
            })
        };
        let inherited = unbox(base, meter)?;
        for tagged in unbox(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::unbox::journal_name(),
                        reason: "a module cannot tag an imported unbox declaration",
                    });
                }
                metadata.unbox.push(tagged);
            }
        }
        let never_extract = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::never_extract::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::never_extract::read(env).map_err(|error| match error {
                fln_elab::never_extract::NeverExtractError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "native never_extract tags",
                        limit: fln_elab::never_extract::MAX_ROWS,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::never_extract::journal_name(),
                    reason: "invalid never_extract journal",
                },
            })
        };
        let inherited = never_extract(base, meter)?;
        for tagged in never_extract(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::never_extract::journal_name(),
                        reason: "a module cannot tag an imported never_extract declaration",
                    });
                }
                metadata.never_extract.push(tagged);
            }
        }
        let coe_decls = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::coe_decl::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::coe_decl::read(env).map_err(|error| match error {
                fln_elab::coe_decl::CoeDeclError::Limit => SourceModuleCheckError::Limit {
                    resource: "native coe_decl tags",
                    limit: fln_elab::coe_decl::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::coe_decl::journal_name(),
                    reason: "invalid coe_decl journal",
                },
            })
        };
        let inherited = coe_decls(base, meter)?;
        for tagged in coe_decls(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::coe_decl::journal_name(),
                        reason: "a module cannot tag an imported coe_decl declaration",
                    });
                }
                metadata.coe_decls.push(tagged);
            }
        }
        let tagged_returns = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::externs::tagged_return::journal_name())
            {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::externs::tagged_return::read(env).map_err(|error| match error {
                fln_elab::externs::tagged_return::Error::Limit => SourceModuleCheckError::Limit {
                    resource: "native tagged_return tags",
                    limit: fln_elab::externs::tagged_return::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::externs::tagged_return::journal_name(),
                    reason: "invalid tagged_return journal",
                },
            })
        };
        let inherited = tagged_returns(base, meter)?;
        for tagged in tagged_returns(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::externs::tagged_return::journal_name(),
                        reason: "a module cannot tag an imported tagged_return declaration",
                    });
                }
                metadata.tagged_returns.push(tagged);
            }
        }
        let inherited = computed::inert_tags(name, base, meter)?;
        for tagged in computed::inert_tags(name, checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::computed_fields::tags::journal_name(),
                        reason: "a module cannot tag an imported computed-field declaration",
                    });
                }
                metadata.computed_fields.push(tagged);
            }
        }
        let matchers = append_matchers(name, base, checked, &mut metadata, meter)?;
        let match_patterns = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::match_pattern::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::match_pattern::read(env).map_err(|error| match error {
                fln_elab::match_pattern::MatchPatternError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "native match-pattern tags",
                        limit: fln_elab::match_pattern::MAX_ROWS,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::match_pattern::journal_name(),
                    reason: "invalid match-pattern journal",
                },
            })
        };
        let inherited = match_patterns(base, meter)?;
        for tagged in match_patterns(checked, meter)? {
            meter.work(1)?;
            if !inherited.contains(&tagged) {
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::match_pattern::journal_name(),
                        reason: "a module cannot tag an imported match-pattern definition",
                    });
                }
                metadata.match_patterns.push(tagged);
            }
        }
        let symms = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::symm::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::symm::read(env).map_err(|error| match error {
                fln_elab::symm::SymmRegistryError::Limit => SourceModuleCheckError::Limit {
                    resource: "native symmetry registrations",
                    limit: fln_elab::symm::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::symm::journal_name(),
                    reason: "invalid symmetry journal",
                },
            })
        };
        let inherited = symms(base, meter)?;
        let current = symms(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::symm::journal_name(),
                reason: "symmetry registrations do not extend the checked predecessor journal",
            });
        }
        for entry in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            if !checked.contains(&entry.lemma.declaration) {
                return Err(SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::symm::journal_name(),
                    reason: "a symmetry registration names a hidden declaration",
                });
            }
            metadata
                .symms
                .push(fln_olean::source_extensions::SymmEntry {
                    declaration: entry.lemma.declaration,
                    keys: entry
                        .lemma
                        .keys
                        .into_iter()
                        .map(artifact_discrimination_key)
                        .collect(),
                    scope: entry.namespace,
                });
        }
        let exts = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::ext::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::ext::read(env).map_err(|error| match error {
                fln_elab::ext::ExtRegistryError::Limit => SourceModuleCheckError::Limit {
                    resource: "native extensionality registrations",
                    limit: fln_elab::ext::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::ext::journal_name(),
                    reason: "invalid extensionality journal",
                },
            })
        };
        let inherited = exts(base, meter)?;
        let current = exts(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::ext::journal_name(),
                reason: "extensionality registrations do not extend the checked predecessor journal",
            });
        }
        for entry in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            if !checked.contains(&entry.lemma.declaration) {
                return Err(SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::ext::journal_name(),
                    reason: "an extensionality registration names a hidden declaration",
                });
            }
            metadata.exts.push(fln_olean::source_extensions::ExtEntry {
                declaration: entry.lemma.declaration,
                priority: entry.lemma.priority,
                keys: entry
                    .lemma
                    .keys
                    .into_iter()
                    .map(artifact_discrimination_key)
                    .collect(),
                scope: entry.namespace,
            });
        }
        let congrs = |env: &Environment, meter: &mut Meter| {
            if let Some(journal) = env.extension(&fln_elab::congr::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::congr::read(env).map_err(|error| match error {
                fln_elab::congr::CongrRegistryError::Limit => SourceModuleCheckError::Limit {
                    resource: "native congruence registrations",
                    limit: fln_elab::congr::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::congr::journal_name(),
                    reason: "invalid congruence journal",
                },
            })
        };
        let inherited = congrs(base, meter)?;
        let current = congrs(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::congr::journal_name(),
                reason: "congruence registrations do not extend the checked predecessor journal",
            });
        }
        for stored in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            if !checked.contains(&stored.entry.theorem)
                || !checked.contains(&stored.entry.target_fn)
            {
                return Err(SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::congr::journal_name(),
                    reason: "a congruence registration names a hidden declaration",
                });
            }
            metadata
                .congrs
                .push(fln_olean::source_extensions::CongrEntry {
                    theorem_name: stored.entry.theorem,
                    fun_name: stored.entry.target_fn,
                    hypotheses_pos: stored.entry.hypotheses_pos,
                    priority: stored.entry.priority,
                    scope: stored.namespace,
                });
        }
        let custom_eliminators = |env: &Environment, meter: &mut Meter| {
            use fln_elab::custom_eliminators::{self, CustomEliminatorError};
            if let Some(journal) = env.extension(&custom_eliminators::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            custom_eliminators::read(env).map_err(|error| match error {
                CustomEliminatorError::Limit => SourceModuleCheckError::Limit {
                    resource: "native custom-eliminator registrations",
                    limit: custom_eliminators::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: custom_eliminators::journal_name(),
                    reason: "invalid custom-eliminator journal",
                },
            })
        };
        let inherited = custom_eliminators(base, meter)?;
        let current = custom_eliminators(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::custom_eliminators::journal_name(),
                reason: "custom eliminators do not extend the checked predecessor journal",
            });
        }
        for entry in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            if !checked.contains(&entry.eliminator.elim_name)
                || entry
                    .eliminator
                    .type_names
                    .iter()
                    .any(|type_name| !checked.contains(type_name))
            {
                return Err(SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::custom_eliminators::journal_name(),
                    reason: "a custom-eliminator registration names a hidden declaration",
                });
            }
            metadata
                .custom_eliminators
                .push(fln_olean::source_extensions::CustomEliminatorEntry {
                    induction: entry.eliminator.induction,
                    type_names: entry.eliminator.type_names,
                    elim_name: entry.eliminator.elim_name,
                    scope: entry.namespace,
                });
        }
        let grind_patterns = |env: &Environment, meter: &mut Meter| {
            use fln_elab::grind_patterns::{self, GrindPatternError};
            if let Some(journal) = env.extension(&grind_patterns::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            grind_patterns::read(env).map_err(|error| match error {
                GrindPatternError::Limit => SourceModuleCheckError::Limit {
                    resource: "native grind-pattern registrations",
                    limit: grind_patterns::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: grind_patterns::journal_name(),
                    reason: "invalid grind-pattern journal",
                },
            })
        };
        let inherited = grind_patterns(base, meter)?;
        let current = grind_patterns(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::grind_patterns::journal_name(),
                reason: "grind patterns do not extend the checked predecessor journal",
            });
        }
        for entry in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            let captured = entry.captured.ok_or_else(|| SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::grind_patterns::journal_name(),
                reason: "a legacy grind pattern has no registration-time normalization snapshot",
            })?;
            let declaration = checked.find(&entry.declaration).ok_or_else(|| {
                SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::grind_patterns::journal_name(),
                    reason: "a grind-pattern registration names a hidden declaration",
                }
            })?;
            let levels = declaration
                .constant_val()
                .level_params
                .iter()
                .cloned()
                .map(fln_core::level::Level::param)
                .collect();
            metadata
                .grind_patterns
                .push(fln_olean::source_extensions::GrindPatternEntry {
                    proof: Expr::const_(entry.declaration.clone(), levels),
                    declaration: entry.declaration,
                    num_params: entry.num_params,
                    patterns: captured.patterns,
                    symbols: captured.symbols,
                });
        }
        let eliminator_tags = |env: &Environment, kind, meter: &mut Meter| {
            let extension = fln_elab::eliminator_tags::journal_name(kind);
            if let Some(journal) = env.extension(&extension) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            fln_elab::eliminator_tags::read(env, kind).map_err(|error| match error {
                fln_elab::eliminator_tags::EliminatorTagError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "native eliminator tag journal",
                        limit: fln_elab::eliminator_tags::MAX_ROWS,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension,
                    reason: "invalid or unsupported eliminator tag journal",
                },
            })
        };
        for (kind, tags) in [
            (
                fln_elab::eliminator_tags::TagKind::ElabAsElim,
                &mut metadata.elab_as_elim,
            ),
            (
                fln_elab::eliminator_tags::TagKind::SparseCasesOn,
                &mut metadata.sparse_cases_on,
            ),
        ] {
            let inherited = eliminator_tags(base, kind, meter)?;
            for tagged in eliminator_tags(checked, kind, meter)? {
                meter.work(1)?;
                if !inherited.contains(&tagged) {
                    if base.contains(&tagged) {
                        return Err(SourceModuleCheckError::Extension {
                            module: name.clone(),
                            extension: fln_elab::eliminator_tags::journal_name(kind),
                            reason: "a module cannot tag an imported eliminator declaration",
                        });
                    }
                    tags.push(tagged);
                }
            }
        }
        use fln_elab::delaborator_tags::{self, SourceTag};
        let source_tags = |env: &Environment, meter: &mut Meter, kind: SourceTag| {
            if let Some(journal) = env.extension(&kind.journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            delaborator_tags::source_names(env, kind).map_err(|error| match error {
                delaborator_tags::DelaboratorTagError::Limit => SourceModuleCheckError::Limit {
                    resource: "native delaborator tags",
                    limit: delaborator_tags::MAX_SOURCE_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: kind.journal_name(),
                    reason: "invalid delaborator tag journal",
                },
            })
        };
        for (kind, output) in [
            (
                SourceTag::AnonymousConstructor,
                &mut metadata.pp_anonymous_constructor,
            ),
            (SourceTag::NoDot, &mut metadata.pp_nodot),
        ] {
            let inherited = source_tags(base, meter, kind)?;
            for tagged in source_tags(checked, meter, kind)? {
                meter.work(1)?;
                if inherited.contains(&tagged) {
                    continue;
                }
                if base.contains(&tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: kind.journal_name(),
                        reason: "a module cannot add a delaborator tag to an imported declaration",
                    });
                }
                output.push(tagged);
            }
        }
        let coercions = |env: &Environment, meter: &mut Meter| {
            use fln_elab::delaborator_tags::{DelaboratorTagError, coercions};
            if let Some(journal) = env.extension(&coercions::journal_name()) {
                for entry in journal.entries() {
                    meter.work(1)?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            coercions::read(env).map_err(|error| match error {
                DelaboratorTagError::Limit => SourceModuleCheckError::Limit {
                    resource: "native coercion registrations",
                    limit: coercions::MAX_ROWS,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: coercions::journal_name(),
                    reason: "invalid coercion journal",
                },
            })
        };
        let inherited = coercions(base, meter)?;
        let current = coercions(checked, meter)?;
        if !current.starts_with(&inherited) {
            return Err(SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::delaborator_tags::coercions::journal_name(),
                reason: "coercion registrations do not extend the checked predecessor journal",
            });
        }
        for (declaration, info) in current.into_iter().skip(inherited.len()) {
            meter.work(1)?;
            use fln_elab::delaborator_tags::CoeFnKind;
            use fln_olean::source_extensions as metadata_types;
            metadata.coercions.push(metadata_types::CoeEntry {
                declaration,
                num_args: info.num_args,
                coercee: info.coercee,
                kind: match info.kind {
                    CoeFnKind::Coe => metadata_types::CoeFnKind::Coe,
                    CoeFnKind::CoeFun => metadata_types::CoeFnKind::CoeFun,
                    CoeFnKind::CoeSort => metadata_types::CoeFnKind::CoeSort,
                },
            });
        }
        // Reflexivity tags are selection metadata owned by the module that
        // declared the theorem. The codec already emits both pinned tag sets;
        // export the journal delta rather than silently losing it at this edge.
        let defeq = |env: &Environment, meter: &mut Meter| {
            use fln_elab::source::scope::simp::{SimpSetError, defeq};
            if let Some(journal) = env.extension(&defeq::journal_name()) {
                for entry in journal.entries() {
                    meter.work(2 * (1 + entry.payload.len().div_ceil(64)))?;
                    meter.bytes(entry.payload.len())?;
                }
            }
            defeq::read(env, || Ok(()))
                .and_then(|strict| {
                    defeq::read_backward(env, || Ok(())).map(|backward| (strict, backward))
                })
                .map_err(|error| match error {
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::SimpSet(SimpSetError::Limit),
                    ) => SourceModuleCheckError::Limit {
                        resource: "native reflexivity tags",
                        limit: defeq::MAX_ROWS,
                    },
                    _ => SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: defeq::journal_name(),
                        reason: "invalid reflexivity-declaration journal",
                    },
                })
        };
        let (inherited, inherited_backward) = defeq(base, meter)?;
        let (strict, backward) = defeq(checked, meter)?;
        for tagged in &strict {
            meter.work(1)?;
            if !inherited.contains(tagged) {
                if base.contains(tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::source::scope::simp::defeq::journal_name(),
                        reason: "a module cannot tag an imported reflexivity theorem",
                    });
                }
                metadata.defeq.push(tagged.clone());
            }
        }
        for tagged in backward.iter().filter(|tagged| !strict.contains(tagged)) {
            meter.work(1)?;
            if !inherited_backward.contains(tagged) {
                if base.contains(tagged) {
                    return Err(SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::source::scope::simp::defeq::journal_name(),
                        reason: "a module cannot tag an imported backward-reflexivity theorem",
                    });
                }
                metadata.backward_defeq.push(tagged.clone());
            }
        }
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let aliases = fln_elab::aliases::export::registrations(base, checked, remaining).map_err(
            |error| match error {
                fln_elab::aliases::AliasError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: name.clone(),
                    extension: fln_elab::aliases::export::journal_name(),
                    reason: "invalid alias metadata export",
                },
            },
        )?;
        meter.work(aliases.work)?;
        meter.bytes(aliases.bytes_examined)?;
        metadata
            .aliases
            .extend(aliases.entries.into_iter().map(|(alias, declaration)| {
                fln_olean::source_extensions::AliasEntry { alias, declaration }
            }));
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let namespaces =
            fln_elab::namespaces::registrations(base, checked, remaining).map_err(|error| {
                match error {
                    fln_elab::instances::InstanceRegistryError::Limit => {
                        SourceModuleCheckError::Limit {
                            resource: "module work",
                            limit: meter.limits.max_work,
                        }
                    }
                    _ => SourceModuleCheckError::Extension {
                        module: name.clone(),
                        extension: fln_elab::namespaces::journal_name(),
                        reason: "invalid namespace metadata export",
                    },
                }
            })?;
        meter.work(namespaces.work)?;
        meter.bytes(namespaces.bytes_examined)?;
        metadata.namespaces.extend(namespaces.names);
        let remaining = meter.limits.max_work.saturating_sub(meter.work);
        let structures = fln_elab::records::imported::export::registrations(
            base, checked, remaining,
        )
        .map_err(|error| match error {
            fln_elab::records::RecordError::ResourceLimit => SourceModuleCheckError::Limit {
                resource: "module work",
                limit: meter.limits.max_work,
            },
            _ => SourceModuleCheckError::Extension {
                module: name.clone(),
                extension: fln_elab::records::imported::export::journal_name(),
                reason: "invalid structure interface metadata export",
            },
        })?;
        meter.work(structures.work)?;
        meter.bytes(structures.bytes_examined)?;
        meter.work(structures.projections.len())?;
        metadata
            .projections
            .extend(structures.projections.into_iter().map(|row| {
                fln_olean::source_extensions::ProjectionEntry {
                    declaration: row.declaration,
                    constructor: row.constructor,
                    num_params: row.num_params,
                    field_index: row.field_index,
                    from_class: row.from_class,
                }
            }));
        for row in structures.structures {
            meter.work(1 + row.fields.len() + row.parents.len())?;
            metadata
                .structures
                .push(fln_olean::source_extensions::StructureEntry {
                    name: row.name,
                    fields: row
                        .fields
                        .into_iter()
                        .map(|field| fln_olean::source_extensions::StructureField {
                            name: field.name,
                            projection: field.projection,
                            subobject: field.subobject,
                            binder_info: field.binder_info,
                            auto_param: None,
                        })
                        .collect(),
                    parents: row
                        .parents
                        .into_iter()
                        .map(|parent| fln_olean::source_extensions::StructureParent {
                            name: parent.name,
                            subobject: parent.subobject,
                            projection: parent.projection,
                        })
                        .collect(),
                });
        }
        // Compiler data caches belong to the declaration's defining module,
        // just like the pin's compileInductives entries. Project only constants
        // in this independently checked public/private view; imported or sibling
        // declarations never acquire local layout ownership here.
        let mut layouts = computed::append(name, base, checked, computed, &mut metadata, meter)?;
        for constant in &constants {
            let ConstantInfo::Induct(inductive) = constant else {
                continue;
            };
            meter.work(1)?;
            if layouts.contains(&inductive.base.name) {
                continue;
            }
            let data = CompilerData::from_inductive_metadata(
                inductive,
                |name| checked.find(name),
                |work| meter.work(work),
            )?;
            if let Some(data) = data {
                layouts.insert(inductive.base.name.clone());
                metadata.compiler_data.push(data);
            }
        }
        let entries = computed::entries(computed, meter)?;
        computed_fields::finish(name, &entries, checked, &layouts, &mut metadata, meter)?;
        Ok((
            Self {
                name: name.clone(),
                imports,
                constants,
                metadata,
            },
            matchers,
        ))
    }

    fn encode(
        &self,
        is_module: bool,
        base_addr: u64,
        budget: OleanWriteBudget,
        compiler_signatures: &[CompilerSignature],
        embedded_ir: &[fln_olean::ir::IrDecl],
    ) -> Result<FreshSourceModule<'static>, SourceModuleBuildError> {
        // Meta data producers already own real code and signatures in every
        // logical companion. A later runtime compilation adds signatures; it
        // must not replace the complete compile-time ABI with its runtime slice.
        let mut metadata = self.metadata.clone();
        if !embedded_ir.is_empty() {
            let mut embedded = BTreeMap::new();
            for declaration in metadata.meta_ir.iter().chain(embedded_ir) {
                if let Some(previous) =
                    embedded.insert(declaration.name().clone(), declaration.clone())
                    && previous != *declaration
                {
                    return Err(SourceModuleBuildError::Encode {
                        module: self.name.clone(),
                        error: OleanWriteError::Contract {
                            what: "conflicting embedded IR declarations for a module",
                        },
                    });
                }
            }
            metadata.meta_ir = embedded.into_values().collect();
            metadata
                .meta_ir
                .sort_by(|left, right| left.name().quick_cmp(right.name()));
        }
        use std::collections::btree_map::Entry;
        // The metadata already owns copies of the compile-time prototypes.
        // Move them into the union, preserving the first copy on agreement.
        let mut signatures = BTreeMap::new();
        for incoming in metadata
            .compiler_signatures
            .drain(..)
            .chain(compiler_signatures.iter().cloned())
        {
            match signatures.entry(incoming.name.clone()) {
                Entry::Vacant(slot) => {
                    slot.insert(incoming);
                }
                Entry::Occupied(slot) if slot.get() == &incoming => {}
                Entry::Occupied(_) => {
                    return Err(SourceModuleBuildError::Encode {
                        module: self.name.clone(),
                        error: OleanWriteError::Contract {
                            what: "conflicting compiler signatures for a module declaration",
                        },
                    });
                }
            }
        }
        metadata
            .compiler_signatures
            .extend(signatures.into_values());
        metadata
            .compiler_signatures
            .sort_by(|left, right| left.name.quick_cmp(&right.name));
        let declared: BTreeSet<_> = self.constants.iter().map(ConstantInfo::name).collect();
        let extra_names: Vec<_> = metadata
            .compiler_signatures
            .iter()
            .filter(|signature| !declared.contains(&signature.name))
            .map(|signature| signature.name.clone())
            .collect();
        let encoded = FreshSourceModule::encode(
            OleanModuleWriteInput {
                is_module,
                imports: &self.imports,
                constants: &self.constants,
                extra_const_names: &extra_names,
            },
            &metadata,
            OleanWriteHeader {
                version: OLEAN_ACCEPTED_VERSIONS[0],
                flags: 1,
                lean_version: OLEAN_PIN_TAG.strip_prefix('v').unwrap_or(OLEAN_PIN_TAG),
                githash: OLEAN_PIN_COMMIT,
                base_addr,
            },
            budget,
        )
        .map_err(|error| SourceModuleBuildError::Encode {
            module: self.name.clone(),
            error,
        })?;
        Ok(encoded)
    }
}

impl PendingArtifact {
    pub(super) fn capture(
        name: &Name,
        header: &SourceHeader,
        imports: ArtifactImports<'_>,
        checked: &Engine,
        public: Option<(&Environment, &Environment)>,
        options: &KVMap,
        meter: &mut Meter,
    ) -> Result<Self, SourceModuleCheckError> {
        let base = imports.environment;
        let imported_parsers = imports.parsers;
        let computed = computed::models(name, base, checked.environment(), meter)?;
        // The imported `meta` annotations and the journal diffs below read the whole import
        // world, which `meter` does not charge; `replay::Export::capture` already charged
        // the module's own declarations and journal entries.
        let mut imports = Meter::for_imports(meter.limits);
        let phases = super::phase::read_with_local(
            checked.environment(),
            Some((name, base)),
            imports.limits.max_work.saturating_sub(imports.work),
            imports
                .limits
                .max_extension_bytes
                .saturating_sub(imports.bytes),
        )
        .map_err(|error| SourceModuleCheckError::Replay {
            module: name.clone(),
            error: Box::new(error),
        })?;
        imports.work(phases.work)?;
        imports.bytes(phases.bytes)?;
        let parser_data = parsers::capture(
            name,
            base,
            checked,
            public.map(|(_, checked)| checked),
            imported_parsers,
            &phases.local,
            meter,
        )?;
        let public_environment = public
            .map(|(_, environment)| environment.clone())
            .unwrap_or_else(|| checked.environment().clone());
        let ((mut public, public_matchers), private) = match (header.module_system, public) {
            (false, None) => (
                ArtifactData::capture(
                    name,
                    header,
                    base,
                    checked.environment(),
                    &computed,
                    &mut imports,
                )?,
                None,
            ),
            (true, Some((public_base, public_checked))) => (
                ArtifactData::capture(
                    name,
                    header,
                    public_base,
                    public_checked,
                    &computed,
                    &mut imports,
                )?,
                Some(ArtifactData::capture(
                    name,
                    header,
                    base,
                    checked.environment(),
                    &computed,
                    &mut imports,
                )?),
            ),
            _ => {
                return Err(SourceModuleCheckError::ImportContext {
                    module: name.clone(),
                    reason: "module artifact capture has no matching checked public world",
                });
            }
        };
        // In module mode the private world contains the full implementation.
        let (mut private, matchers) = match private {
            Some((data, matchers)) => (Some(data), matchers),
            None => (None, public_matchers),
        };
        parser_data.install(&mut public.metadata, false);
        // The pin writes this table for every module, with a row for each declaration that
        // importers see.
        let exported: Vec<_> = public
            .constants
            .iter()
            .map(|constant| constant.name().clone())
            .collect();
        let axioms =
            super::visibility::axioms_behind(name, checked.environment(), &exported, meter.limits)?;
        public.metadata.exported_axioms = exported
            .into_iter()
            .zip(axioms)
            .map(
                |(declaration, axioms)| fln_olean::source_extensions::ExportedAxiomsEntry {
                    declaration,
                    axioms: axioms.to_vec(),
                },
            )
            .collect();
        if let Some(private) = &mut private {
            private.metadata.exported_axioms = public.metadata.exported_axioms.clone();
            original_kinds::capture(&mut public, private, meter)?;
            parser_data.install(&mut private.metadata, true);
            computed::capture_replacements(
                &computed,
                &mut public,
                private,
                checked.environment(),
                meter,
            )?;
            ir::capture_indexed_wrappers(&mut public, private, checked.environment(), meter)?;
            ir::capture_observer_externs(&mut public, private, checked, options, meter)?;
        }
        let public = Arc::new(public);
        let private = private.map(Arc::new);
        let implementation = private.as_ref().unwrap_or(&public);
        let mut meta_names = parser_data.all_meta_names;
        meta_names.extend(phases.names);
        let compiler = Arc::new(ir::CompilerInput {
            engine: checked.clone(),
            public_environment,
            options: options.clone(),
            name: name.clone(),
            is_module: header.module_system,
            owned_computed: computed,
            matchers,
            meta_names,
            imports: implementation.imports.clone(),
            constants: implementation.constants.clone(),
            public: Arc::clone(&public),
            private: private.as_ref().map(Arc::clone),
        });
        Ok(Self {
            public,
            private,
            compiler,
        })
    }

    pub(super) fn encode(
        &self,
        budget: OleanWriteBudget,
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError> {
        self.encode_with_compiler_payload(budget, &[], &[], &[], false)
    }

    /// The two checked worlds are immutable by the time we verify the record.
    /// Reserving space for a speculative private image can turn an exact fit
    /// into a budget failure. Only the serial writer can decide that case.
    pub(super) fn encode_parallel(
        &self,
        budget: OleanWriteBudget,
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError> {
        self.encode_with_compiler_payload(budget, &[], &[], &[], true)
            .or_else(|_| self.encode(budget))
    }

    pub(super) fn encode_with_embedded_ir(
        &self,
        budget: OleanWriteBudget,
        signatures: &[CompilerSignature],
        embedded_ir: &[fln_olean::ir::IrDecl],
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError> {
        self.encode_with_compiler_payload(budget, signatures, signatures, embedded_ir, false)
    }

    fn encode_with_compiler_payload(
        &self,
        mut budget: OleanWriteBudget,
        public_signatures: &[CompilerSignature],
        private_signatures: &[CompilerSignature],
        embedded_ir: &[fln_olean::ir::IrDecl],
        overlap_private: bool,
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError> {
        let is_module = self.private.is_some();
        // Native placement policy for self-contained companion regions. Keep
        // their compacted addresses above local file offsets and disjoint.
        // This chooses valid regions; it does not claim the pin's byte layout.
        let mut base = if is_module {
            1u64 << 40
        } else {
            (OLEAN_REGION_ALIGN as u64) * 2
        };
        let write_public = |budget| {
            self.public
                .encode(is_module, base, budget, public_signatures, embedded_ir)
        };
        let mut prepared = None;
        let public = if overlap_private && let Some(private) = &self.private {
            // Reserve a bounded fourth of the logical share for a temporary
            // private image. Keep it reserved through relocation, when both
            // copies coexist. The caller retries budget failures serially.
            let reserve = OleanWriteBudget {
                max_bytes: (budget.max_bytes / 4).min(8 << 20),
                max_objects: (budget.max_objects / 4).min(256 << 10),
            };
            std::thread::scope(|scope| {
                let worker = std::thread::Builder::new()
                    .name("fln-priv-write".to_owned())
                    .stack_size(64 * 1024 * 1024)
                    .spawn_scoped(scope, || {
                        private
                            .encode(true, base, reserve, private_signatures, &[])
                            .ok()
                    });
                let Ok(worker) = worker else {
                    return write_public(budget);
                };
                budget.max_bytes -= reserve.max_bytes;
                budget.max_objects -= reserve.max_objects;
                let public = write_public(budget);
                prepared = worker
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e));
                public
            })?
        } else {
            write_public(budget)?
        };
        let companions = if let Some(private) = &self.private {
            let spend = |budget: &mut OleanWriteBudget,
                         base: &mut u64,
                         report: OleanModuleWriteReport|
             -> Result<(), SourceModuleBuildError> {
                budget.max_bytes -= report.file_bytes;
                budget.max_objects -= report.runtime_objects;
                *base = base
                    .checked_add(report.file_bytes)
                    .and_then(|end| end.checked_add(OLEAN_REGION_ALIGN as u64 - 1))
                    .map(|end| end & !(OLEAN_REGION_ALIGN as u64 - 1))
                    .ok_or_else(|| SourceModuleBuildError::Encode {
                        module: self.public.name.clone(),
                        error: OleanWriteError::Contract {
                            what: "module companion address space overflows",
                        },
                    })?;
                Ok(())
            };
            spend(&mut budget, &mut base, public.report())?;
            // Only the public image receives extra embedded IR. Otherwise
            // both encodings have identical inputs apart from the base.
            let server = if embedded_ir.is_empty()
                && let Some(server) = public.try_companion(base, budget)
            {
                server
            } else {
                self.public
                    .encode(true, base, budget, public_signatures, &[])?
                    .into_encoded()
            };
            spend(&mut budget, &mut base, server.report)?;
            // Only the private world's own fresh graph can be relocated.
            // Re-encode at the final address on any miss, including a
            // private image too large to be disjoint from its destination.
            let private = match prepared.and_then(|image| image.try_companion(base, budget)) {
                Some(image) => image,
                None => private
                    .encode(true, base, budget, private_signatures, &[])?
                    .into_encoded(),
            };
            Some(SourceModuleCompanions {
                server: server.bytes,
                private: private.bytes,
                server_report: server.report,
                private_report: private.report,
            })
        } else {
            None
        };
        let public = public.into_encoded();
        Ok(SourceModuleArtifact {
            name: self.public.name.clone(),
            bytes: public.bytes,
            report: public.report,
            companions,
            compiler: Arc::clone(&self.compiler),
        })
    }
}

impl Engine {
    /// Check and encode an ordinary source module closure as separate `.olean`
    /// products. The caller supplies an empty engine or the exact independently
    /// rechecked external import closure; no source seed is silently installed.
    /// Unlike the explicit-environment check API, this applies Lean's implicit
    /// `Init` dependency to every header without `prelude`.
    ///
    /// Both kernel engines must accept the complete graph before any encoded
    /// products are returned. Native extension effects are refused until their
    /// pinned serialization exists; they are never silently dropped.
    /// Module-system headers retain their separate public/server/private regions.
    /// Runtime/native code artifacts and filesystem publication are separate
    /// facets. Writer limits cover every companion, supporting object and header.
    pub fn compile_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceModuleCheckLimits,
        write_budget: OleanWriteBudget,
    ) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        validate_base(self, modules)?;
        let run = match cache::run_collecting(
            self,
            modules,
            entry,
            options,
            limits,
            None,
            cache::RunOptions {
                cache: None,
                collect_artifacts: true,
                implicit_init: true,
                contexts: None,
                records: None,
                macros: None,
            },
        )
        .map_err(SourceModuleBuildError::Check)?
        {
            Outcome::Complete(run) => run,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        finish(run, write_budget).map(Outcome::Complete)
    }
}

pub(super) fn finish(
    run: cache::Run,
    write_budget: OleanWriteBudget,
) -> Result<SourceModuleBuild, SourceModuleBuildError> {
    let mut remaining = write_budget;
    let mut artifacts = Vec::new();
    for pending in run.artifacts {
        let artifact = pending.encode(remaining)?;
        remaining.max_bytes -= artifact.report.file_bytes;
        remaining.max_objects -= artifact.report.runtime_objects;
        if let Some(companions) = &artifact.companions {
            remaining.max_bytes -=
                companions.server_report.file_bytes + companions.private_report.file_bytes;
            remaining.max_objects -= companions.server_report.runtime_objects
                + companions.private_report.runtime_objects;
        }
        artifacts.push(artifact);
    }
    Ok(SourceModuleBuild {
        checked: run.result.checked,
        artifacts,
        reused_modules: run.result.reused_modules,
        elaborated_modules: run.result.elaborated_modules,
        persisted_modules: run.persisted_modules,
        modules: run.provenance,
    })
}

/// The same authority boundary applies to cold and cached artifact builds.
pub(super) fn validate_base(
    base: &Engine,
    modules: &[SourceModuleInput<'_>],
) -> Result<(), SourceModuleBuildError> {
    if base.environment() != &Environment::new()
        && base.imported_environment.as_ref() != Some(base.environment())
    {
        return Err(SourceModuleBuildError::UnboundBase);
    }
    for module in modules {
        if base.imported_modules().contains(module.name) {
            return Err(SourceModuleBuildError::Check(
                SourceModuleCheckError::DuplicateModule(module.name.clone()),
            ));
        }
    }
    Ok(())
}

/// Encoding never imports persisted cache bytes. Reused, privately captured
/// declaration products obey fresh aggregate writer limits and cancellation.
/// The caller publishes its new cache only after this complete batch succeeds.
pub(super) fn encode_pending(
    pending: &[Arc<PendingArtifact>],
    budget: OleanWriteBudget,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Outcome<Vec<SourceModuleArtifact>>, SourceModuleBuildError> {
    encode_pending_with(pending, budget, cancellation, PendingArtifact::encode)
}

impl SourceModuleArtifact {
    fn remaining(&self, mut budget: OleanWriteBudget) -> Option<OleanWriteBudget> {
        let mut spend = |report: OleanModuleWriteReport| {
            budget.max_bytes = budget.max_bytes.checked_sub(report.file_bytes)?;
            budget.max_objects = budget.max_objects.checked_sub(report.runtime_objects)?;
            Some(())
        };
        spend(self.report)?;
        if let Some(parts) = &self.companions {
            spend(parts.server_report)?;
            spend(parts.private_report)?;
        }
        Some(budget)
    }
}

/// Session-private logical images, captured before callers can edit their
/// output or attach IR. Never populated from a record's untrusted input bytes.
#[derive(Default)]
pub(super) struct LogicalImages {
    entries: BTreeMap<Name, Arc<SourceModuleArtifact>>,
    bytes: u64,
}

impl LogicalImages {
    // Bound each retained generation independently of source and writer limits.
    // Falling outside the cache only costs another encode.
    const MAX_BYTES: u64 = 64 << 20;

    fn retained_size(&self, image: &SourceModuleArtifact) -> Option<u64> {
        let available = OleanWriteBudget {
            max_bytes: Self::MAX_BYTES - self.bytes,
            max_objects: u64::MAX,
        };
        Some(Self::MAX_BYTES - image.remaining(available)?.max_bytes)
    }

    pub(super) fn retain(&mut self, image: SourceModuleArtifact) {
        if let Some(bytes) = self.retained_size(&image) {
            self.bytes = bytes;
            self.entries.insert(image.name.clone(), Arc::new(image));
        }
    }

    pub(super) fn encode(
        &mut self,
        previous: &Self,
        pending: &PendingArtifact,
        budget: OleanWriteBudget,
        keep: impl FnOnce(&Name) -> bool,
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError> {
        let name = &pending.public.name;
        let keep = keep(name);
        let current = self.entries.get(name);
        if let Some(image) = current.or_else(|| previous.entries.get(name))
            && Arc::ptr_eq(&pending.compiler, &image.compiler)
            && image.remaining(budget).is_some()
        {
            let image = Arc::clone(image);
            if keep
                && current.is_none()
                && let Some(bytes) = self.retained_size(&image)
            {
                self.bytes = bytes;
                self.entries.insert(name.clone(), Arc::clone(&image));
            }
            return Ok(image.as_ref().clone());
        }
        // A tighter budget must surface the writer's original error, including
        // the exact failing companion, resource and attempted charge.
        let result = pending.encode(budget)?;
        if keep && let Some(bytes) = self.retained_size(&result) {
            self.bytes = bytes;
            self.entries.insert(name.clone(), Arc::new(result.clone()));
        }
        Ok(result)
    }
}

pub(super) fn encode_pending_with(
    pending: &[Arc<PendingArtifact>],
    mut remaining: OleanWriteBudget,
    cancellation: Option<&dyn CancellationProbe>,
    mut encode: impl FnMut(
        &PendingArtifact,
        OleanWriteBudget,
    ) -> Result<SourceModuleArtifact, SourceModuleBuildError>,
) -> Result<Outcome<Vec<SourceModuleArtifact>>, SourceModuleBuildError> {
    let mut artifacts = Vec::new();
    for product in pending {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-modules/before-encoding",
            )));
        }
        let artifact = encode(product, remaining)?;
        remaining = artifact
            .remaining(remaining)
            .expect("successful writer charged every region");
        artifacts.push(artifact);
    }
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
            "source-modules/before-build-publication",
        )));
    }
    Ok(Outcome::Complete(artifacts))
}

/// Extract normalized declaration-attribute tags introduced between `base` and
/// `checked` from the exact native journals used by `.olean` export.
///
/// This is read-only inspection metadata for differential comparison (bead
/// `fln-file-scale-t2-differential-5f1b`); it grants no kernel authority.
pub fn extract_native_module_attributes(
    base: &Environment,
    checked: &Environment,
) -> std::collections::BTreeMap<Name, std::collections::BTreeSet<String>> {
    use std::collections::{BTreeMap, BTreeSet};

    let mut attrs: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
    let mut tag = |decl: Name, label: String| {
        attrs.entry(decl).or_default().insert(label);
    };
    let work = 1_000_000usize;

    if let Ok(Some((registrations, _))) =
        fln_elab::instances::export::registrations(base, checked, work)
    {
        for class in registrations.classes {
            tag(class.name.clone(), "class".to_owned());
            if !class.parameters.out_params.is_empty() {
                tag(
                    class.name.clone(),
                    format!("class:out_params={:?}", class.parameters.out_params),
                );
            }
            if !class.parameters.out_level_params.is_empty() {
                tag(
                    class.name,
                    format!(
                        "class:out_level_params={:?}",
                        class.parameters.out_level_params
                    ),
                );
            }
        }
        for instance in registrations.instances {
            tag(
                instance.declaration.clone(),
                format!("instance:priority={}", instance.priority),
            );
            if let Some(scope) = instance.scope {
                tag(
                    instance.declaration,
                    format!("instance:scope={}", scope.to_display_string()),
                );
            }
        }
    }

    if let Ok(defaults) = fln_elab::instances::defaults::registrations(base, checked, work) {
        for row in defaults.entries {
            tag(
                row.candidate.declaration,
                format!(
                    "default_instance:class={},priority={}",
                    row.class.to_display_string(),
                    row.candidate.priority
                ),
            );
        }
    }

    if let Ok(simps) = fln_elab::source::scope::simp::export::registrations(base, checked, work) {
        use fln_elab::source::scope::simp::export::Kind;
        for row in simps.entries {
            match row {
                Kind::Unfold(decl) => tag(decl, "simp:unfold".to_owned()),
                Kind::UnfoldTheorems { declaration, .. } => {
                    tag(declaration, "simp:unfold_theorems".to_owned());
                }
                Kind::Theorem(theorem) => {
                    tag(
                        theorem.origin,
                        format!("simp:theorem:priority={}", theorem.priority),
                    );
                }
            }
        }
    }

    if let Ok(exported) = fln_elab::reducibility::export::statuses(base, checked, work) {
        let status_label = |status: fln_elab::reducibility::Reducibility| match status {
            fln_elab::reducibility::Reducibility::Reducible => "reducibility:reducible",
            fln_elab::reducibility::Reducibility::Semireducible => "reducibility:semireducible",
            fln_elab::reducibility::Reducibility::Irreducible => "reducibility:irreducible",
            fln_elab::reducibility::Reducibility::ImplicitReducible => {
                "reducibility:implicit_reducible"
            }
            fln_elab::reducibility::Reducibility::InstanceReducible => {
                "reducibility:instance_reducible"
            }
        };
        let mut explicit = BTreeSet::new();
        for declaration in exported.default_semireducible {
            explicit.insert(declaration);
        }
        for row in exported.owned {
            explicit.insert(row.declaration.clone());
            tag(row.declaration, status_label(row.status).to_owned());
        }
        for row in exported.imported {
            tag(
                row.declaration,
                format!("extra:{}", status_label(row.status)),
            );
        }
        if let Ok(Some((registrations, _))) =
            fln_elab::instances::export::registrations(base, checked, work)
        {
            for instance in registrations.instances {
                if !base.contains(&instance.declaration)
                    && explicit.insert(instance.declaration.clone())
                {
                    tag(
                        instance.declaration,
                        "reducibility:instance_reducible".to_owned(),
                    );
                }
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::protected_names::ProtectedNames::read(base),
        fln_elab::protected_names::ProtectedNames::read(checked),
    ) {
        for name in current.iter() {
            if !inherited.contains(name) {
                tag(name.clone(), "protected".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::deprecations::Deprecations::read(base),
        fln_elab::deprecations::Deprecations::read(checked),
    ) {
        for row in current.iter() {
            if inherited.get(&row.declaration).is_none() {
                tag(row.declaration.clone(), "deprecated".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::aux_recursors::AuxRecursors::read(base),
        fln_elab::aux_recursors::AuxRecursors::read(checked),
    ) {
        for name in current.iter() {
            if !inherited.contains(name) {
                tag(name.clone(), "aux_recursor".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::noncomputable::read(base),
        fln_elab::noncomputable::read(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "noncomputable".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) =
        (fln_elab::unbox::read(base), fln_elab::unbox::read(checked))
    {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "unbox".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::never_extract::read(base),
        fln_elab::never_extract::read(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "never_extract".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::coe_decl::read(base),
        fln_elab::coe_decl::read(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "coe_decl".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::externs::tagged_return::read(base),
        fln_elab::externs::tagged_return::read(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "tagged_return".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::computed_fields::tags::read_tags(base),
        fln_elab::computed_fields::tags::read_tags(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "computed_field".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::match_pattern::read(base),
        fln_elab::match_pattern::read(checked),
    ) {
        for name in current {
            if !inherited.contains(&name) {
                tag(name, "match_pattern".to_owned());
            }
        }
    }

    if let (Ok(inherited), Ok(current)) =
        (fln_elab::symm::read(base), fln_elab::symm::read(checked))
        && current.starts_with(&inherited)
    {
        for entry in current.into_iter().skip(inherited.len()) {
            tag(entry.lemma.declaration, "symm".to_owned());
        }
    }

    if let (Ok(inherited), Ok(current)) = (fln_elab::ext::read(base), fln_elab::ext::read(checked))
        && current.starts_with(&inherited)
    {
        for entry in current.into_iter().skip(inherited.len()) {
            tag(entry.lemma.declaration, "ext".to_owned());
        }
    }

    if let (Ok(inherited), Ok(current)) =
        (fln_elab::congr::read(base), fln_elab::congr::read(checked))
        && current.starts_with(&inherited)
    {
        for stored in current.into_iter().skip(inherited.len()) {
            tag(stored.entry.theorem, "congr".to_owned());
        }
    }

    if let (Ok(inherited), Ok(current)) = (
        fln_elab::delaborator_tags::coercions::read(base),
        fln_elab::delaborator_tags::coercions::read(checked),
    ) && current.starts_with(&inherited)
    {
        use fln_elab::delaborator_tags::CoeFnKind;
        for (decl, info) in current.into_iter().skip(inherited.len()) {
            let kind = match info.kind {
                CoeFnKind::Coe => "coe",
                CoeFnKind::CoeFun => "coe_fun",
                CoeFnKind::CoeSort => "coe_sort",
            };
            tag(
                decl,
                format!("coe:{kind}:{}:{}", info.num_args, info.coercee),
            );
        }
    }

    for kind in fln_elab::macro_inline::Kind::ALL {
        if let Ok(Some(inline)) =
            fln_elab::macro_inline::export::registrations(base, checked, kind, work)
        {
            // The T2 normalizer spells this enum value differently from Lean source.
            let key = match kind {
                fln_elab::macro_inline::Kind::NoInline => "no_inline",
                _ => kind.attribute(),
            };
            for decl in inline.declarations {
                tag(decl, format!("inline:{key}"));
            }
        }
    }

    if let Ok(structures) = fln_elab::records::imported::export::registrations(base, checked, work)
    {
        for row in structures.structures {
            tag(row.name, "structure".to_owned());
        }
    }

    attrs
}

#[cfg(test)]
mod companion_tests {
    use super::*;
    use fln_olean::ir::{IrBody, IrParam};

    fn pending() -> PendingArtifact {
        let name = Name::from_components(["Example"]);
        let mut build = Engine::builder()
            .build_empty()
            .compile_source_modules(
                &[SourceModuleInput {
                    name: &name,
                    source: b"module\nprelude\npublic axiom Visible : Type\nprivate axiom Secret : Type\n",
                }],
                &name,
                &KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                    Budget::for_stack_bytes(2 * 1024 * 1024),
                ))),
                OleanWriteBudget::default(),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        let compiler = build.artifacts.pop().unwrap().compiler;
        PendingArtifact {
            public: Arc::clone(&compiler.public),
            private: compiler.private.clone(),
            compiler,
        }
    }

    #[test]
    fn parallel_record_writer_preserves_exact_and_short_budgets() {
        let pending = pending();
        let reference = pending.encode(OleanWriteBudget::default()).unwrap();
        let parts = reference.companions.as_ref().unwrap();
        let reports = [reference.report, parts.server_report, parts.private_report];
        let exact = OleanWriteBudget {
            max_bytes: reports.iter().map(|r| r.file_bytes).sum(),
            max_objects: reports.iter().map(|r| r.runtime_objects).sum(),
        };
        for budget in [OleanWriteBudget::default(), exact] {
            let actual = pending.encode_parallel(budget).unwrap();
            assert_eq!(actual.bytes, reference.bytes);
            assert_eq!(actual.report, reference.report);
            let companions = actual.companions.unwrap();
            assert_eq!(companions.server, parts.server);
            assert_eq!(companions.private, parts.private);
            assert_eq!(companions.server_report, parts.server_report);
            assert_eq!(companions.private_report, parts.private_report);
        }
        for budget in [
            OleanWriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            OleanWriteBudget {
                max_objects: exact.max_objects - 1,
                ..exact
            },
        ] {
            let failure = |result| match result {
                SourceModuleBuildError::Encode { module, error } => (module, error),
                other => panic!("expected writer refusal, got {other:?}"),
            };
            assert_eq!(
                failure(pending.encode_parallel(budget).unwrap_err()),
                failure(pending.encode(budget).unwrap_err())
            );
        }
    }

    #[test]
    fn server_encoding_preserves_ordered_charges_and_private_contents() {
        let pending = pending();
        let artifact = pending.encode(OleanWriteBudget::default()).unwrap();
        let parts = artifact.companions.unwrap();
        let report = artifact.report;
        let base = OleanView::parse(&artifact.bytes).unwrap().header.base_addr;
        let next =
            |addr: u64| (addr + report.file_bytes).next_multiple_of(OLEAN_REGION_ALIGN as u64);
        let exact = OleanWriteBudget {
            max_bytes: report.file_bytes,
            max_objects: report.runtime_objects,
        };
        let direct = |budget| pending.public.encode(true, next(base), budget, &[], &[]);
        let server = direct(exact).unwrap().into_encoded();
        assert_eq!(parts.server, server.bytes);
        assert_eq!(parts.server_report, server.report);
        let private = pending
            .private
            .as_ref()
            .unwrap()
            .encode(
                true,
                next(next(base)),
                OleanWriteBudget::default(),
                &[],
                &[],
            )
            .unwrap()
            .into_encoded();
        assert!(private.report.constants > report.constants);
        assert_eq!(parts.private, private.bytes);
        assert_eq!(parts.private_report, private.report);

        for remaining in [
            OleanWriteBudget {
                max_bytes: 0,
                max_objects: 0,
            },
            OleanWriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            OleanWriteBudget {
                max_objects: 0,
                ..exact
            },
        ] {
            let budget = OleanWriteBudget {
                max_bytes: exact.max_bytes + remaining.max_bytes,
                max_objects: exact.max_objects + remaining.max_objects,
            };
            let failure = |result| match result {
                SourceModuleBuildError::Encode { module, error } => (module, error),
                other => panic!("expected writer refusal, got {other:?}"),
            };
            assert_eq!(
                failure(pending.encode(budget).unwrap_err()),
                failure(direct(remaining).unwrap_err())
            );
        }
    }

    #[test]
    fn server_encoding_never_copies_a_public_only_ir_body() {
        let pending = pending();
        let declaration = IrDecl::Function {
            name: Name::from_components(["identity"]),
            params: vec![IrParam {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            result: IrType::Object,
            body: IrBody {
                stmts: vec![],
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
            },
            sorry_dep: None,
        };
        let signatures = [CompilerSignature::from_ir(&declaration, false)];
        let budget = OleanWriteBudget::default();
        let artifact = pending
            .encode_with_embedded_ir(budget, &signatures, &[declaration])
            .unwrap();
        let parts = artifact.companions.unwrap();
        let base = OleanView::parse(&parts.server).unwrap().header.base_addr;
        let server = pending
            .public
            .encode(true, base, budget, &signatures, &[])
            .unwrap()
            .into_encoded();
        let declarations = |bytes: &[u8]| {
            let blocks = OleanView::parse(bytes)
                .unwrap()
                .extension_payloads(OleanWalkBudget::default(), 1024 * 1024)
                .unwrap();
            fln_olean::ir::decode_ir(&blocks, IrDecodeLimits::default())
                .unwrap()
                .decls
        };
        assert!(matches!(
            declarations(&artifact.bytes).as_slice(),
            [IrDecl::Function { .. }]
        ));
        assert!(matches!(
            declarations(&parts.server).as_slice(),
            [IrDecl::Extern { .. }]
        ));
        assert_eq!(parts.server_report, server.report);
        assert_eq!(parts.server, server.bytes);
    }
}
