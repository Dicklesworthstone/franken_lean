//! Atomic named-simp attribute commands, including mixed public/private owners.
use super::*;
use fln_elab::source::scope::{SourceScope, simp::named};
use fln_parse::command_scope::attributes::SimpAttribute;

fn metadata(error: fln_elab::source::scope::simp::SimpSetError) -> EngineExecutionError {
    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::SimpSet(error),
        ),
    ))
}

fn registration(attribute: &SimpAttribute) -> Option<named::Registration> {
    attribute
        .rule
        .map(|(priority, reverse)| named::Registration {
            set: attribute.set.clone(),
            priority,
            reverse,
            post: attribute.post,
            scope: if attribute.local {
                named::AttributeScope::Local
            } else if attribute.scoped {
                named::AttributeScope::Scoped
            } else {
                named::AttributeScope::Global
            },
        })
}

#[allow(clippy::too_many_arguments)]
fn apply_resolved(
    engine: &mut Engine,
    scope: &mut SourceScope,
    file_base: &Environment,
    names: &[Name],
    attribute: &SimpAttribute,
    limits: EngineAdmissionLimits,
    (file, command, offset): (usize, usize, usize),
    options: &KVMap,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    let mut next = engine.clone();
    let mut selection = scope.named_simp.clone();
    let mut admissions = Vec::new();
    for name in names {
        let Some(registration) = registration(attribute) else {
            selection
                .erase(next.environment(), &attribute.set, name)
                .map_err(metadata)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
            continue;
        };
        let checked = match next
            .apply_checked_source_named_simp(
                name,
                &registration,
                &scope.namespace,
                !file_base.contains(name),
                options,
                limits,
            )
            .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        for local in checked.local_named_simp {
            selection
                .register_local(checked.engine.environment(), local)
                .map_err(metadata)
                .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
        }
        next = checked.engine;
        admissions.extend(checked.admissions);
    }
    *engine = next;
    scope.named_simp = selection;
    Ok(Outcome::Complete(admissions))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply(
    engine: &mut Engine,
    scope: &mut SourceScope,
    file_base: &Environment,
    attribute: &SimpAttribute,
    limits: EngineAdmissionLimits,
    position @ (file, command, offset): (usize, usize, usize),
    options: &KVMap,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    if attribute.declarations.len() > 4096 {
        return Err(SourceCheckError::Limit {
            resource: "named simp declarations",
            limit: 4096,
        });
    }
    let mut names = Vec::new();
    let aliases = fln_elab::aliases::AliasTable::read(engine.environment()).map_err(|error| {
        SourceCheckError::Scope {
            file,
            command,
            offset,
            message: error.to_string(),
        }
    })?;
    let protected =
        fln_elab::protected_names::ProtectedNames::read(engine.environment()).map_err(|error| {
            SourceCheckError::Scope {
                file,
                command,
                offset,
                message: error.to_string(),
            }
        })?;
    for requested in &attribute.declarations {
        let name = scope
            .resolve_with_aliases(
                requested,
                |name| engine.environment().contains(name),
                &aliases,
                &protected,
            )
            .map_err(|error| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: error.to_string(),
            })?
            .ok_or_else(|| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: format!(
                    "unknown named simp declaration {}",
                    requested.to_display_string()
                ),
            })?;
        names.push(name);
    }
    apply_resolved(
        engine, scope, file_base, &names, attribute, limits, position, options,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply_module(
    engine: &mut Engine,
    scopes: &mut scopes::Scopes,
    file_base: &Environment,
    attribute: &SimpAttribute,
    limits: EngineAdmissionLimits,
    position @ (file, command, offset): (usize, usize, usize),
    options: &KVMap,
    public: Option<&mut modules::visibility::PublicWorld<'_>>,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    let Some(public) = public else {
        return apply(
            engine,
            &mut scopes.current,
            file_base,
            attribute,
            limits,
            position,
            options,
        );
    };
    if attribute.declarations.len() > 4096 {
        return Err(SourceCheckError::Limit {
            resource: "named simp declarations",
            limit: 4096,
        });
    }
    let mut private_next = engine.clone();
    let mut public_next = public.engine().clone();
    let public_root = public_next.logical_root(options);
    let mut private_scope = scopes.current.clone();
    let mut public_scope = scopes.public_scope();
    let public_selection = public_scope.named_simp.clone();
    let mut public_declarations = Vec::new();
    let mut admissions = Vec::new();
    for requested in &attribute.declarations {
        let aliases =
            fln_elab::aliases::AliasTable::read(private_next.environment()).map_err(|error| {
                SourceCheckError::Scope {
                    file,
                    command,
                    offset,
                    message: error.to_string(),
                }
            })?;
        let protected = fln_elab::protected_names::ProtectedNames::read(private_next.environment())
            .map_err(|error| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: error.to_string(),
            })?;
        let name = scopes
            .current
            .resolve_with_aliases(
                requested,
                |name| {
                    private_next.environment().contains(name)
                        || public_next.environment().contains(name)
                },
                &aliases,
                &protected,
            )
            .map_err(|error| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: error.to_string(),
            })?
            .ok_or_else(|| SourceCheckError::Scope {
                file,
                command,
                offset,
                message: format!(
                    "unknown named simp declaration {}",
                    requested.to_display_string()
                ),
            })?;
        let public_owner = public_next.environment().contains(&name);
        let result = if public_owner {
            apply_resolved(
                &mut public_next,
                &mut public_scope,
                public.file_base(),
                std::slice::from_ref(&name),
                attribute,
                limits,
                position,
                options,
            )
        } else {
            apply_resolved(
                &mut private_next,
                &mut private_scope,
                file_base,
                std::slice::from_ref(&name),
                attribute,
                limits,
                position,
                options,
            )
        }?;
        let checked = match result {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if public_owner {
            public_declarations.extend(checked.iter().map(|admitted| admitted.declaration.clone()));
        }
        admissions.extend(checked);
    }
    if public_next.logical_root(options) != public_root {
        private_next = match public
            .publish(
                &private_next,
                public_next,
                public_declarations,
                &public_scope,
                options,
            )
            .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?
        {
            Outcome::Complete(next) => next,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
    }
    private_scope
        .named_simp
        .replay_lexical_suffix(
            private_next.environment(),
            &public_selection,
            &public_scope.named_simp,
        )
        .map_err(metadata)
        .map_err(|error| command_error(file, command, fln_parse::BytePos(offset), error))?;
    scopes.set_named_simp_scopes(private_scope.named_simp, public_scope.named_simp);
    *engine = private_next;
    Ok(Outcome::Complete(admissions))
}
