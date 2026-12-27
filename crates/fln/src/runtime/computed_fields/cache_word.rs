//! The functions that make and read the cached word of a `Lean.Level` or a `Lean.Expr`.
//!
//! The library declares those that make one `opaque`: only their `extern` attribute says what
//! they compute, and the virtual machine has them under those names. What is checked here is
//! that such a declaration has the pinned type and names the pinned function. Its opaque value
//! is a placeholder and is never run.
//!
//! `Lean.Expr.data` has an `extern` attribute too, so the library has no replacement for it.
//! The pinned function reads the word out of the object, as the replacement that the generator
//! makes for such a field does; that one is run, under a private name.

use super::*;
use fln_core::expr::ExprNode;

/// The prefix of the private names under which cached words are read.
pub(in crate::runtime) const CACHED_READ: &str = "_fln_runtime_cached_read";

/// What the pinned function takes. All of them return a `UInt64`.
fn parameters(requested: &Name) -> Option<&'static [ValueType]> {
    use ValueType::{Bool, Nat, UInt32, UInt64};
    if is(requested, "Lean.Level.mkData") {
        Some(&[UInt64, Nat, Bool, Bool])
    } else if is(requested, "Lean.Expr.mkData") {
        Some(&[UInt64, Nat, UInt32, Bool, Bool, Bool, Bool])
    } else if is(requested, "Lean.Expr.mkAppData") {
        Some(&[UInt64, UInt64])
    } else {
        None
    }
}

impl Preparation<'_> {
    pub(in crate::runtime) fn cache_word_call(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: requested,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        if is(requested, "Lean.Expr.data") {
            return self.cached_word_read(requested, levels, arguments);
        }
        let Some(parameters) = parameters(requested) else {
            return Ok(None);
        };
        if !levels.is_empty() || arguments.len() > parameters.len() {
            return Ok(None);
        }
        if let Some(replacement) = self.implemented_by_call(head, arguments)? {
            return Ok(Some(replacement));
        }
        if !self.cache_word_contract(requested, parameters)? {
            return Ok(None);
        }
        let binding = |requested: &Name| {
            generated_runtime_intrinsic_binding(
                requested,
                parameters.to_vec(),
                ValueType::UInt64,
                None,
            )
            .ok_or_else(|| unsupported("cached word generated ABI row"))
        };
        let checked = binding(requested)?;
        let primitive = self.scalar_bind_primitive(requested, binding)?;
        self.scalar_call(primitive, &checked, false, arguments)
            .map(Some)
    }

    fn cached_word_read(
        &mut self,
        requested: &Name,
        levels: &[Level],
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let Some(model) = self.computed_family(&requested.parent())? else {
            return Ok(None);
        };
        let Some((_, getter)) = model
            .extern_getters
            .iter()
            .find(|(field, _)| field == requested)
        else {
            return Ok(None);
        };
        if !levels.is_empty()
            || arguments.len() > 1
            || self
                .runtime_initializers
                .is_some_and(|names| names.contains(requested))
            || !source_intrinsics::extern_attribute_matches(
                self.environment,
                requested,
                true,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )?
        {
            return Ok(None);
        }
        let private = Name::str(name(CACHED_READ), requested.to_display_string());
        if self.specialized_definition(&private).is_none() {
            let mut definition = getter.clone();
            definition.value = self.erase_generated_computed_casts(&definition.value)?;
            definition.base.name = private.clone();
            definition.safety = DefinitionSafety::Safe;
            definition.all = Vec::new();
            let definition = self.normalize_definition_signature(&definition)?;
            self.remember_native_scalar_adapter_definition(definition)?;
        }
        Ok(Some(
            arguments
                .iter()
                .cloned()
                .fold(Expr::const_(private, Vec::new()), Expr::app),
        ))
    }

    fn cache_word_contract(
        &mut self,
        requested: &Name,
        parameters: &[ValueType],
    ) -> Result<bool, IngressError> {
        self.tick()?;
        let Some(ConstantInfo::Opaque(opaque)) = self.environment.find(requested) else {
            return Ok(false);
        };
        if opaque.is_unsafe
            || !opaque.base.level_params.is_empty()
            || self
                .runtime_initializers
                .is_some_and(|names| names.contains(requested))
            || !source_intrinsics::extern_attribute_matches(
                self.environment,
                requested,
                true,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )?
        {
            return Ok(false);
        }
        // `Lean.Level.Data` and `Lean.Expr.Data` are definitions for `UInt64`, and a parameter
        // with a default has the type `optParam …`.
        let mut type_ = self.normalize_type(&opaque.base.type_)?;
        let is_word = |type_: &Expr, value| {
            let label = match value {
                ValueType::Nat => "Nat",
                ValueType::Bool => "Bool",
                ValueType::UInt32 => "UInt32",
                _ => "UInt64",
            };
            type_ == &Expr::const_(name(label), Vec::new())
        };
        for parameter in parameters {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(false);
            };
            if !is_word(binder_type, *parameter) {
                return Ok(false);
            }
            type_ = body.clone();
        }
        // Words that are kept as structures here are converted as those of the `Float`
        // functions are, for which the model of those has to be the pinned one.
        Ok(is_word(&type_, ValueType::UInt64) && self.imported_float_model()?)
    }
}
