//! Lean's source compiler checks runtime uses even without an evaluation or
//! artifact request. Only direct computational uses need checking here. The
//! independent IR walk follows linked implementations and transitive imports.
use super::*;
use crate::source_check::modules;
use fln_elab::source::scope::SourceScope;
use fln_env::constants::ConstantVal;

pub(in crate::runtime) fn check(
    environment: &Environment,
    batch: &DeclarationBatchAdmission,
    limits: IngressLimits,
    scope: &SourceScope,
) -> Result<(Vec<usize>, Vec<PreludeDiagnostic>), EngineExecutionError> {
    let mut noncomputable = Vec::new();
    let mut diagnostics = Vec::new();
    if scope.private_module.is_none()
        || !modules::has_meta_annotations(environment)
        || !batch.admissions.iter().any(|row| {
            matches!(
                row.declaration,
                Declaration::Defn(_) | Declaration::Opaque(_) | Declaration::Mutual(_)
            )
        })
    {
        return Ok((noncomputable, diagnostics));
    }
    let annotations = modules::imported_meta_annotations(
        environment,
        limits.max_nodes,
        limits.max_literal_bytes,
    )?;
    if annotations.names.is_empty() {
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
            let Some(dep) = preparation.meta_dependency(base, body, &annotations.names)? else {
                return Ok(());
            };
            // The noncomputable journal tags a single checked declaration.
            // A mutual block cannot be tagged by an individual member's index.
            if scope.noncomputable_section && !matches!(row.declaration, Declaration::Mutual(_)) {
                reserve(&mut noncomputable, limits.max_nodes)?;
                noncomputable.push(index);
            } else {
                reserve(&mut diagnostics, limits.max_nodes)?;
                diagnostics.push(PreludeDiagnostic {
                    at_decl_name: true,
                    tag: "error",
                    message: format!(
                        "Invalid definition `{}`, may not access declaration `{}` marked as `meta`",
                        scope.user_name(&base.name).to_display_string(),
                        scope.user_name(&dep).to_display_string()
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
