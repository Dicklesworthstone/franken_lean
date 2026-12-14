//! Transactional `attribute [grind ...] ...` commands, shared by checking and
//! executing source. Validates every declaration strictly against the checked
//! environment and atomically registers any native `grind_patterns` rows across
//! private and public module worlds.
use super::*;
use fln_elab::source::scope::{SourceScope, executable, grind};
use fln_syntax::tree::Syntax;

fn frontend(position: (usize, usize, usize), error: EngineExecutionError) -> SourceCheckError {
    command_error(
        position.0,
        position.1,
        fln_parse::BytePos(position.2),
        error,
    )
}

fn elaborate<T>(
    value: Result<T, fln_elab::NatDefinitionElabError>,
    position: (usize, usize, usize),
) -> Result<Outcome<T>, SourceCheckError> {
    source_records::elaboration_outcome(value).map_err(|error| frontend(position, error))
}

fn resolve(
    env: &Environment,
    scope: &SourceScope,
    requested: &Name,
) -> Result<Name, fln_elab::NatDefinitionElabError> {
    executable::resolve(env, scope, requested)?.ok_or_else(|| {
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::UnknownConstant(requested.clone()),
        )
    })
}

pub(super) fn apply_private(
    engine: &mut Engine,
    scope: &SourceScope,
    syntax: &Syntax,
    limits: EngineAdmissionLimits,
    position: (usize, usize, usize),
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    let (requests, names) = match elaborate(grind::command(syntax), position)? {
        Outcome::Complete(request) => request,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let mut next = engine.environment.clone();
    for requested in names {
        let name = match elaborate(resolve(&next, scope, &requested), position)? {
            Outcome::Complete(name) => name,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        next = match elaborate(
            grind::apply(&next, scope, &name, &requests, limits.kernel, true),
            position,
        )? {
            Outcome::Complete(updated) => updated,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
    }
    engine.environment = next;
    Ok(Outcome::Complete(Vec::new()))
}

pub(super) fn apply_module(
    engine: &mut Engine,
    scopes: &scopes::Scopes,
    syntax: &Syntax,
    limits: EngineAdmissionLimits,
    position: (usize, usize, usize),
    public: Option<&mut modules::visibility::PublicWorld<'_>>,
) -> Result<Outcome<Vec<DeclarationAdmission>>, SourceCheckError> {
    let Some(public) = public else {
        return apply_private(engine, &scopes.current, syntax, limits, position);
    };
    let (requests, names) = match elaborate(grind::command(syntax), position)? {
        Outcome::Complete(request) => request,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let mut private_env = engine.environment.clone();
    let mut public_env = public.engine().environment().clone();
    let public_scope = scopes.public_scope();
    for requested in names {
        let name = match elaborate(resolve(&private_env, &scopes.current, &requested), position)? {
            Outcome::Complete(name) => name,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        private_env = match elaborate(
            grind::apply(
                &private_env,
                &scopes.current,
                &name,
                &requests,
                limits.kernel,
                true,
            ),
            position,
        )? {
            Outcome::Complete(updated) => updated,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if public_env.contains(&name) {
            public_env = match elaborate(
                grind::apply_with_kind_env(
                    &public_env,
                    Some(&private_env),
                    &public_scope,
                    &name,
                    &requests,
                    limits.kernel,
                    true,
                ),
                position,
            )? {
                Outcome::Complete(updated) => updated,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
    }
    match public
        .publish_grind_patterns(engine, private_env, public_env)
        .map_err(|error| frontend(position, error))?
    {
        Outcome::Complete(next) => {
            *engine = next;
            Ok(Outcome::Complete(Vec::new()))
        }
        Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
    }
}
