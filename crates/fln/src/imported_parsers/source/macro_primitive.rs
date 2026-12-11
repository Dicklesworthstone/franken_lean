//! Checked executable evidence for the native unsupported-syntax action.
//!
//! Module interfaces may hide this implementation behind a public axiom.
//! Inspect only the engine's receipt-bound executable view, without changing
//! source visibility, and retain static helper/override checks after reduction.

use super::*;
use crate::{Engine, IngressLimits};

const MAX_WORK: usize = 1 << 20;
const MAX_BYTES: usize = 4 << 20;
const MAX_DEPTH: usize = 128;

fn resource(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

fn dependency_error(error: super::super::ParserRegistrationError) -> EngineExecutionError {
    if error.is_resource() {
        resource("macro primitive executable dependencies", MAX_WORK)
    } else {
        EngineExecutionError::NotImplemented {
            feature: "macro primitive with an unsupported executable dependency or override",
        }
    }
}

pub(super) fn checked(engine: &Engine) -> Result<bool, EngineExecutionError> {
    let owner = name("Lean.Macro.throwUnsupported");
    let Some(logical) = engine.environment().find(&owner) else {
        return Ok(false);
    };
    match logical {
        ConstantInfo::Defn(definition) if definition.safety == DefinitionSafety::Safe => {}
        ConstantInfo::Axiom(axiom) if !axiom.is_unsafe && engine.has_checked_runtime_imports() => {}
        _ => return Ok(false),
    }
    let mut remaining = data::DataLimits {
        max_steps: MAX_WORK,
        max_depth: MAX_DEPTH,
        max_bytes: MAX_BYTES,
    };
    let runtime = if engine.has_checked_runtime_imports() {
        let (runtime, work, bytes) = engine
            .runtime_environment_with_usage(IngressLimits {
                max_nodes: remaining.max_steps,
                max_literal_bytes: remaining.max_bytes,
                ..Default::default()
            })
            .map_err(EngineExecutionError::Ingress)?;
        remaining.max_steps = remaining
            .max_steps
            .checked_sub(work)
            .ok_or_else(|| resource("macro primitive implementation overlay work", MAX_WORK))?;
        remaining.max_bytes = remaining
            .max_bytes
            .checked_sub(bytes)
            .ok_or_else(|| resource("macro primitive implementation overlay bytes", MAX_BYTES))?;
        Some(runtime)
    } else {
        None
    };
    let environment = runtime
        .as_ref()
        .map_or_else(|| engine.environment(), |runtime| &runtime.environment);
    let Some(implementation) = environment.find(&owner) else {
        return Ok(false);
    };
    if implementation.constant_val() != logical.constant_val()
        || !has_macro_throw_unsupported(environment)?
    {
        return Ok(false);
    }

    // This is the exact checked executable world, not a source lookup table.
    // Every retained name and every transitive body visit spends the same
    // allowance. Static inspection includes discarded let/application values.
    let mut allowed = BTreeSet::new();
    for (name, _) in environment.constants() {
        remaining.max_steps = remaining
            .max_steps
            .checked_sub(1)
            .ok_or_else(|| resource("macro primitive dependency declarations", MAX_WORK))?;
        allowed.insert(name.clone());
    }
    let mut reader = data::Reader::new(environment, &allowed, remaining);
    let module = Name::anonymous();
    let dependencies = super::super::aliases::static_dependencies(
        &mut reader,
        environment,
        &module,
        &owner,
        MAX_WORK,
    )
    .map_err(dependency_error)?;
    remaining = reader.remaining_limits();
    let runtime_initializers = runtime
        .as_ref()
        .map_or(engine.runtime_initializers.as_ref(), |runtime| {
            runtime.runtime_initializers.as_ref()
        });
    super::super::aliases::validate_dependency_overrides(
        environment,
        &module,
        &dependencies,
        runtime_initializers,
        &mut remaining,
    )
    .map_err(dependency_error)?;
    Ok(true)
}
