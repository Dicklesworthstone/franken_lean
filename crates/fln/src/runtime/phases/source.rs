//! Lean's source compiler checks runtime uses even without an evaluation or
//! artifact request. Only direct computational uses need checking here. The
//! independent IR walk follows linked implementations and transitive imports.
use super::*;
use crate::source_check::modules;
use fln_core::fast_map::FastMap;
use fln_elab::source::scope::SourceScope;
use fln_env::constants::ConstantVal;
use std::sync::LazyLock;

/// How a `module` file imports the module of a declaration: what the pin's `getIRPhases` answers
/// from `EffectiveImport.irPhases` (`src/Lean/Compiler/MetaAttr.lean:75-97`), and `isExported`.
#[derive(Debug, Clone)]
pub(crate) struct ImportPhase {
    pub(crate) module: Name,
    /// Imported without `meta`: ordinary code may use it.
    pub(crate) runtime: bool,
    /// Imported with `meta`: `meta` code may use it.
    pub(crate) comptime: bool,
    /// Imported for the importers of this file too.
    pub(crate) exported: bool,
}

/// The imported declarations some code may not use. One free for every use is absent.
#[derive(Debug, Default)]
pub(crate) struct PhasedNames {
    code: FastMap<Name, Arc<ImportPhase>>,
    /// Types and theorems importers of this file do not see: no code, so no phase.
    hidden: FastMap<Name, Arc<ImportPhase>>,
}

impl PhasedNames {
    pub(crate) fn add(&mut self, declaration: Name, has_code: bool, import: &Arc<ImportPhase>) {
        if has_code {
            self.code.insert(declaration, Arc::clone(import));
        } else if !import.exported {
            self.hidden.insert(declaration, Arc::clone(import));
        }
    }
}

/// [`PhasedNames`], once somebody asks: code does, and a name that does not resolve. A file of
/// theorems never does, and the names are all those of its imports.
pub(crate) struct ImportPhases {
    names: LazyLock<PhasedNames, Box<dyn FnOnce() -> PhasedNames + Send>>,
    /// Whether a module is imported for `meta` code alone.
    comptime_only: bool,
}

impl std::fmt::Debug for ImportPhases {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ImportPhases")
            .field("comptime_only", &self.comptime_only)
            .finish_non_exhaustive()
    }
}

impl ImportPhases {
    pub(crate) fn new(
        comptime_only: bool,
        names: impl FnOnce() -> PhasedNames + Send + 'static,
    ) -> Self {
        Self {
            names: LazyLock::new(Box::new(names)),
            comptime_only,
        }
    }

    fn of_code(&self, name: &Name) -> Option<&ImportPhase> {
        self.names.code.get(name).map(Arc::as_ref)
    }

    /// The module of a declaration importers of this file do not see.
    pub(crate) fn hidden(&self, name: &Name) -> Option<&Name> {
        self.of_code(name)
            .filter(|import| !import.exported)
            .or_else(|| self.names.hidden.get(name).map(Arc::as_ref))
            .map(|import| &import.module)
    }

    /// The module of a declaration no `meta` code may use.
    fn runtime_only(&self, name: &Name) -> Option<&Name> {
        self.of_code(name)
            .filter(|import| !import.comptime)
            .map(|import| &import.module)
    }

    /// The module of a declaration no ordinary code may use.
    pub(super) fn comptime_only(&self, name: &Name) -> Option<&Name> {
        self.of_code(name)
            .filter(|import| !import.runtime)
            .map(|import| &import.module)
    }
}

/// `checkMeta` for `#eval`, whose definition is private and `meta`. Its `relaxedMetaCheck` lets
/// it use this file's ordinary definitions, so only imports restrict it
/// (`src/Lean/Elab/BuiltinEvalCommand.lean:95-107`).
pub(crate) fn check_evaluation(
    environment: &Environment,
    phases: Option<&ImportPhases>,
    declaration: &Declaration,
    limits: IngressLimits,
    scope: &SourceScope,
) -> Result<Option<String>, EngineExecutionError> {
    let (Some(phases), Declaration::Defn(definition)) = (phases, declaration) else {
        return Ok(None);
    };
    if scope.private_module.is_none()
        || !mentions(&definition.value, limits, |name| {
            phases.runtime_only(name).is_some()
        })?
    {
        return Ok(None);
    }
    let marked = modules::imported_meta_annotations(
        environment,
        limits.max_nodes,
        limits.max_literal_bytes,
    )?
    .names;
    let references = Preparation::new(environment, limits)
        .compiled_references(&definition.base.type_, &definition.value)
        .map_err(EngineExecutionError::Ingress)?;
    Ok(references.into_iter().find_map(|reference| {
        let module = phases
            .runtime_only(&reference)
            .filter(|_| !marked.contains(&reference))?;
        Some(format!(
            "Invalid `meta` definition `_eval`, `{}` is not accessible here; consider adding \
             `public meta import {}`",
            crate::pretty::Printer::in_scope(environment, scope).display_const_name(&reference),
            module.to_display_string()
        ))
    }))
}

/// `checkMeta` for an example, which the pin compiles as `_example`.
pub(crate) fn check_example(
    environment: &Environment,
    file_base: &Environment,
    phases: Option<&ImportPhases>,
    declaration: &Declaration,
    limits: IngressLimits,
    scope: &SourceScope,
) -> Result<Option<String>, EngineExecutionError> {
    let comptime = phases.filter(|phases| phases.comptime_only);
    let Declaration::Defn(definition) = declaration else {
        return Ok(None);
    };
    if scope.private_module.is_none()
        || !scope.meta_declarations
            && (scope.noncomputable_section
                || (comptime.is_none() && !modules::has_meta_annotations(environment)))
    {
        return Ok(None);
    }
    let annotations = modules::imported_meta_annotations(
        environment,
        limits.max_nodes,
        limits.max_literal_bytes,
    )?;
    let marked = annotations.names;
    let mut preparation = Preparation::new(environment, limits);
    let printer = crate::pretty::Printer::in_scope(environment, scope);
    let (base, body) = (&definition.base, &definition.value);
    let name = "_example";
    if scope.meta_declarations {
        let fault = preparation
            .meta_fault(
                &base.name,
                base,
                body,
                file_base,
                phases,
                &marked,
                &BTreeSet::new(),
                false,
            )
            .map_err(EngineExecutionError::Ingress)?;
        return Ok(fault.map(|(reference, fault)| {
            fault.message(name, &printer.display_const_name(&reference))
        }));
    }
    let references = preparation
        .compiled_references(&base.type_, body)
        .map_err(EngineExecutionError::Ingress)?;
    Ok(references.into_iter().find_map(|reference| {
        let own_constructor = !file_base.contains(&reference)
            && matches!(environment.find(&reference), Some(ConstantInfo::Ctor(_)));
        let rest = if marked.contains(&reference) && !own_constructor {
            "marked as `meta`".to_owned()
        } else {
            format!(
                "imported as `meta`; consider adding `import {}`",
                comptime?.comptime_only(&reference)?.to_display_string()
            )
        };
        Some(format!(
            "Invalid definition `{name}`, may not access declaration `{}` {rest}",
            printer.display_const_name(&reference)
        ))
    }))
}

/// Whether `value` names a declaration `restricted` accepts, anywhere: the cheap question before
/// the compiler's own view of the value is built.
fn mentions(
    value: &Expr,
    limits: IngressLimits,
    restricted: impl Fn(&Name) -> bool,
) -> Result<bool, EngineExecutionError> {
    let mut names = BTreeSet::new();
    let mut presentations = 0;
    crate::collect_constant_references(value, &mut names, &mut presentations, limits.max_nodes)
        .map_err(|_| EngineExecutionError::SourceScopeLimit {
            resource: "module phase check nodes",
            limit: limits.max_nodes,
        })?;
    Ok(names.iter().any(restricted))
}

/// `file_base` is the world before this file's own first command.
pub(in crate::runtime) fn check(
    environment: &Environment,
    file_base: &Environment,
    phases: Option<&ImportPhases>,
    batch: &DeclarationBatchAdmission,
    limits: IngressLimits,
    scope: &SourceScope,
) -> Result<(Vec<usize>, Vec<PreludeDiagnostic>), EngineExecutionError> {
    let mut noncomputable = Vec::new();
    let mut diagnostics = Vec::new();
    if scope.private_module.is_some() && scope.meta_declarations {
        return check_meta(environment, file_base, phases, batch, limits, scope)
            .map(|diagnostics| (noncomputable, diagnostics));
    }
    let comptime = phases.filter(|phases| phases.comptime_only);
    if scope.private_module.is_none()
        || (comptime.is_none() && !modules::has_meta_annotations(environment))
        || !batch.admissions.iter().any(|row| {
            matches!(
                row.declaration,
                Declaration::Defn(_) | Declaration::Opaque(_) | Declaration::Mutual(_)
            )
        })
    {
        return Ok((noncomputable, diagnostics));
    }
    let mut annotations = modules::imported_meta_annotations(
        environment,
        limits.max_nodes,
        limits.max_literal_bytes,
    )?;
    // A constructor has no code of its own, so this file may use its own in either phase. In an
    // importer it follows its type's.
    annotations.names.retain(|name| {
        file_base.contains(name) || !matches!(environment.find(name), Some(ConstantInfo::Ctor(_)))
    });
    if annotations.names.is_empty() && comptime.is_none() {
        return Ok((noncomputable, diagnostics));
    }
    let mut preparation = Preparation::new(
        environment,
        IngressLimits {
            max_nodes: limits.max_nodes - annotations.work,
            max_literal_bytes: limits.max_literal_bytes - annotations.bytes,
            ..limits
        },
    );
    // Use the same exclusions as compiler signature checking. In particular,
    // the structure's generated flat constructor is never a runtime caller.
    let auxiliaries = preparation
        .compiler_aux_recursors()
        .map_err(EngineExecutionError::Ingress)?;
    let families = batch
        .admissions
        .iter()
        .flat_map(|row| match &row.declaration {
            Declaration::Inductive(block) => block.types.as_slice(),
            _ => &[],
        });
    let helpers = preparation
        .uncompiled_structure_helpers(families)
        .map_err(EngineExecutionError::Ingress)?;
    for (index, row) in batch.admissions.iter().enumerate() {
        preparation.tick().map_err(EngineExecutionError::Ingress)?;
        let mut check_body = |base: &ConstantVal, body: &Expr| -> Result<(), IngressError> {
            if auxiliaries.contains(&base.name) || helpers.contains(&base.name) {
                return Ok(());
            }
            let marked = preparation.meta_dependency(base, body, &annotations.names)?;
            let (dep, module) = match (marked, comptime) {
                (Some(dep), _) => (dep, None),
                (None, Some(names)) => {
                    let Some((dep, module)) =
                        preparation.comptime_dependency(base, body, &annotations.names, names)?
                    else {
                        return Ok(());
                    };
                    (dep, Some(module))
                }
                (None, None) => return Ok(()),
            };
            // The noncomputable journal tags a single checked declaration.
            // A mutual block cannot be tagged by an individual member's index.
            if scope.noncomputable_section && !matches!(row.declaration, Declaration::Mutual(_)) {
                reserve(&mut noncomputable, limits.max_nodes)?;
                noncomputable.push(index);
            } else {
                reserve(&mut diagnostics, limits.max_nodes)?;
                let printer = crate::pretty::Printer::in_scope(environment, scope);
                diagnostics.push(PreludeDiagnostic {
                    at_decl_name: true,
                    tag: "error",
                    message: format!(
                        "Invalid definition `{}`, may not access declaration `{}` {}",
                        printer.display_const_name(&base.name),
                        printer.display_const_name(&dep),
                        match module {
                            None => "marked as `meta`".to_owned(),
                            Some(module) => format!(
                                "imported as `meta`; consider adding `import {}`",
                                module.to_display_string()
                            ),
                        }
                    ),
                    missing_constant: None,
                });
            }
            Ok(())
        };
        match &row.declaration {
            Declaration::Defn(d) => check_body(&d.base, &d.value),
            Declaration::Opaque(d) => check_body(&d.base, &d.value),
            Declaration::Mutual(ds) => ds.iter().try_for_each(|d| check_body(&d.base, &d.value)),
            _ => continue,
        }
        .map_err(EngineExecutionError::Ingress)?;
    }
    Ok((noncomputable, diagnostics))
}

/// `checkMeta` for the `meta` declarations of one command
/// (`src/Lean/Compiler/LCNF/Visibility.lean:62-125`). They run while other files are elaborated,
/// so everything they use must be `meta` too, or imported with `meta import`. What a public one
/// uses must also reach the importers of this file, through this file's private ones as well.
fn check_meta(
    environment: &Environment,
    file_base: &Environment,
    phases: Option<&ImportPhases>,
    batch: &DeclarationBatchAdmission,
    limits: IngressLimits,
    scope: &SourceScope,
) -> Result<Vec<PreludeDiagnostic>, EngineExecutionError> {
    let annotations = modules::imported_meta_annotations(
        environment,
        limits.max_nodes,
        limits.max_literal_bytes,
    )?;
    let mut preparation = Preparation::new(
        environment,
        IngressLimits {
            max_nodes: limits.max_nodes - annotations.work,
            max_literal_bytes: limits.max_literal_bytes - annotations.bytes,
            ..limits
        },
    );
    let mut bodies = Vec::new();
    for row in &batch.admissions {
        match &row.declaration {
            Declaration::Defn(d) => bodies.push((&d.base, &d.value)),
            Declaration::Opaque(d) => bodies.push((&d.base, &d.value)),
            Declaration::Mutual(ds) => bodies.extend(ds.iter().map(|d| (&d.base, &d.value))),
            _ => {}
        }
    }
    let own: BTreeSet<&Name> = bodies.iter().map(|(base, _)| &base.name).collect();
    let printer = crate::pretty::Printer::in_scope(environment, scope);
    let mut reported = BTreeSet::new();
    let mut diagnostics = Vec::new();
    for (base, body) in &bodies {
        // The compiled body of a recursive function belongs to the function it implements.
        let (owner, _) = preparation
            .runtime_phase_reference(&base.name)
            .map_err(EngineExecutionError::Ingress)?;
        if !annotations.names.contains(&owner) || reported.contains(&owner) {
            continue;
        }
        let Some((reference, fault)) = preparation
            .meta_fault(
                &owner,
                base,
                body,
                file_base,
                phases,
                &annotations.names,
                &own,
                !SourceScope::is_private_name(&owner),
            )
            .map_err(EngineExecutionError::Ingress)?
        else {
            continue;
        };
        reserve(&mut diagnostics, limits.max_nodes).map_err(EngineExecutionError::Ingress)?;
        diagnostics.push(PreludeDiagnostic {
            at_decl_name: true,
            tag: "error",
            message: fault.message(
                &printer.display_const_name(&owner),
                &printer.display_const_name(&reference),
            ),
            missing_constant: None,
        });
        reported.insert(owner);
    }
    Ok(diagnostics)
}

enum MetaFault {
    /// Declared in this file as ordinary code.
    Unmarked,
    /// Imported, from this module, for ordinary code only.
    Runtime(Name),
    /// Imported, from this module, for this file only.
    Hidden { module: Name, marked: bool },
}

impl MetaFault {
    fn message(&self, owner: &str, reference: &str) -> String {
        let (public, rest) = match self {
            Self::Unmarked => ("", "not marked `meta`".to_owned()),
            Self::Runtime(module) => (
                "",
                format!(
                    "is not accessible here; consider adding `public meta import {}`",
                    module.to_display_string()
                ),
            ),
            Self::Hidden { module, marked } => (
                "public ",
                format!(
                    "is not accessible here; consider adding `public {}import {}`",
                    if *marked { "" } else { "meta " },
                    module.to_display_string()
                ),
            ),
        };
        format!("Invalid {public}`meta` definition `{owner}`, `{reference}` {rest}")
    }
}

impl Preparation<'_> {
    /// The first declaration `owner` may not use, following local declarations of either phase
    /// and, from a public owner, private ones.
    #[allow(clippy::too_many_arguments)]
    fn meta_fault(
        &mut self,
        owner: &Name,
        base: &ConstantVal,
        body: &Expr,
        file_base: &Environment,
        phases: Option<&ImportPhases>,
        marked: &BTreeSet<Name>,
        own: &BTreeSet<&Name>,
        public: bool,
    ) -> Result<Option<(Name, MetaFault)>, IngressError> {
        if self.is_noncomputable_name(owner)?
            || self.has_extern_attribute(owner)?
            || self.implementations()?.get(owner).is_some()
        {
            return Ok(None);
        }
        let environment = self.environment;
        let mut seen = BTreeSet::new();
        let mut pending = vec![self.compiled_references(&base.type_, body)?.into_iter()];
        while let Some(references) = pending.last_mut() {
            let Some(name) = references.next() else {
                pending.pop();
                continue;
            };
            self.tick()?;
            if !seen.insert(name.clone()) {
                continue;
            }
            let is_marked = marked.contains(&name);
            if file_base.contains(&name) {
                if let Some(import) = phases.and_then(|phases| phases.of_code(&name)) {
                    let module = import.module.clone();
                    if public && !import.exported {
                        let marked = is_marked;
                        return Ok(Some((name, MetaFault::Hidden { module, marked })));
                    }
                    if !is_marked && !import.comptime {
                        return Ok(Some((name, MetaFault::Runtime(module))));
                    }
                }
                continue;
            }
            let (type_, value) = match environment.find(&name) {
                Some(ConstantInfo::Defn(d)) => (&d.base.type_, &d.value),
                Some(ConstantInfo::Opaque(d)) => (&d.base.type_, &d.value),
                // A constructor has no code; an axiom's missing code is reported as such.
                _ => continue,
            };
            // This command's own unmarked auxiliaries are compiled with it, in its phase.
            let auxiliary = own.contains(&name);
            if !is_marked && !auxiliary {
                return Ok(Some((name, MetaFault::Unmarked)));
            }
            if !is_marked || public && SourceScope::is_private_name(&name) {
                let references = self.compiled_references(type_, value)?.into_iter();
                reserve(&mut pending, self.limits.max_nodes)?;
                pending.push(references);
            }
        }
        Ok(None)
    }
}
