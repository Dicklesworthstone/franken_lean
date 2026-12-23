//! Resolve admitted recursive definitions to their actual executable bodies.
//!
//! The pin's `Compiler.LCNF.getDeclInfo?` selects a `._unsafe_rec` sibling.
//! Structural and well-founded definitions have a safe logical definition;
//! partial definitions have a safe opaque inhabitant. Both may have an admitted
//! Partial executable companion. This bridge is confined to post-admission
//! codegen: type reduction and inert dictionaries keep their logical bodies.
use super::*;
use fln_core::name::LeafView;
use fln_env::constants::DefinitionSafety;

/// The logical half remains either a checked safe definition or a safe opaque.
/// A theorem, axiom, unsafe definition, or another Partial body cannot authorize
/// the executable companion, even when it has the expected spelling.
fn logical_interface(info: &ConstantInfo) -> Option<(&ConstantVal, &[Name])> {
    match info {
        ConstantInfo::Defn(value) if value.safety == DefinitionSafety::Safe => {
            Some((&value.base, &value.all))
        }
        ConstantInfo::Opaque(value) if !value.is_unsafe => Some((&value.base, &value.all)),
        _ => None,
    }
}

impl Preparation<'_> {
    /// The source IR exporter needs to distinguish an authorized recursive
    /// companion from an ordinary body. Reuse the runtime's complete linkage
    /// check, with no suffix-only authorization and no opaque-value fallback
    /// when a candidate exists but its relationship is invalid.
    pub(crate) fn source_recursive_companion(
        runtime: &crate::runtime_imports::RuntimeEnvironment,
        logical: &Name,
        limits: IngressLimits,
        kernel: Option<Budget>,
    ) -> Result<(Option<DefinitionVal>, usize), IngressError> {
        // Most source declarations have no companion. Charge the same first
        // visit and check both initializer names before allocating the state
        // needed for full linkage in the checked implementation environment.
        let mut visited = 0;
        charge_catalog_node(&mut visited, limits)?;
        let expected = Name::str(logical.clone(), "_unsafe_rec");
        if runtime.runtime_initializers.contains(logical)
            || runtime.runtime_initializers.contains(&expected)
        {
            return Err(unsupported("source export requires runtime initialization"));
        }
        if !runtime.environment.contains(&expected) {
            return Ok((None, visited));
        }
        let mut preparation = Preparation::new(&runtime.environment, limits)
            .with_executable_opaques(&runtime.executable_opaques)
            .with_runtime_initializers(&runtime.runtime_initializers);
        preparation.computed_field_kernel = kernel;
        preparation.visited = visited;
        let Some(companion) = preparation.recursive_definition(logical)? else {
            return Err(unsupported("unverified source recursive companion"));
        };
        if companion.base.name != expected || companion.safety != DefinitionSafety::Partial {
            return Err(unsupported("unverified source recursive companion"));
        }
        Ok((Some(companion), preparation.visited))
    }

    pub(crate) fn executable_definition(
        &mut self,
        requested: &Name,
    ) -> Result<Option<DefinitionVal>, IngressError> {
        let replacement = self.executable_replacement(requested)?;
        let requested = replacement.as_ref().unwrap_or(requested);
        // An explicit extern must be the pin's checked native ABI before any
        // body is exposed: an unknown symbol is refused here, before
        // specialization can erase the name and run its logical fallback.
        // A supported extern keeps native code wherever a native catalog
        // binds it; the catalogs are consulted before this body. Otherwise a
        // safe definition's admitted value is exactly what the pin's extern
        // contract computes, and the Prelude depends on it: `Nat.decLt`,
        // `UInt32.toNat` and `ByteArray.emptyWithCapacity` have no other
        // executable route. An extern opaque's value is only an inhabitant,
        // so `opaque_value` still refuses it.
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            requested,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        self.recursive_definition(requested)
    }

    /// Validate companion linkage without following any executable replacement.
    /// Keeping this separate also makes parent-name normalization in attribute
    /// lookup iterative, including cycles involving a companion's spelling.
    pub(super) fn recursive_definition(
        &mut self,
        requested: &Name,
    ) -> Result<Option<DefinitionVal>, IngressError> {
        self.tick()?;
        let environment = self.environment;
        if let Some(ConstantInfo::Defn(definition)) = environment.find(requested)
            && definition.safety == DefinitionSafety::Unsafe
        {
            // An explicitly unsafe definition is already its own executable
            // body, not a logical header that authorizes an `_unsafe_rec`
            // sibling. This lookup runs only after ordinary council admission;
            // safe type reduction and companion-link validation stay unchanged.
            // Do not turn a malformed companion relationship into an unsafe
            // fallback. Existing linked names retain the same validation door.
            if environment.contains(&Name::str(requested.clone(), "_unsafe_rec"))
                || (matches!(requested.leaf_view(), LeafView::Str("_unsafe_rec"))
                    && environment.contains(&requested.parent()))
            {
                return Ok(None);
            }
            if let Some(definition) = self.computed_override_definition(requested)? {
                return Ok(Some(definition));
            }
            return Ok((!self
                .runtime_initializers
                .is_some_and(|names| names.contains(requested)))
            .then(|| definition.clone()));
        }
        let (logical, fallback, opaque) = match environment.find(requested) {
            Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe => {
                (requested.clone(), Some(definition), None)
            }
            Some(ConstantInfo::Defn(definition))
                if definition.safety == DefinitionSafety::Partial
                    && matches!(requested.leaf_view(), LeafView::Str("_unsafe_rec")) =>
            {
                (requested.parent(), None, None)
            }
            Some(ConstantInfo::Opaque(opaque)) => (requested.clone(), None, Some(opaque)),
            Some(_) => return Ok(None),
            None => return Ok(self.specialized_definition(requested)),
        };
        // A named initializer supplies the runtime global, even when an ordinary
        // definition or recursive companion also carries a stored value. Native
        // extern lookup retains its existing precedence; no body is a fallback.
        if self
            .runtime_initializers
            .is_some_and(|names| names.contains(&logical))
        {
            return Ok(None);
        }
        let implementation_name = Name::str(logical.clone(), "_unsafe_rec");
        let Some(candidate) = environment.find(&implementation_name) else {
            // An ordinary safe definition needs no executable companion. Once
            // one is present, failed linkage must not silently run its logical
            // body instead of the implementation the pin would select.
            return match (fallback, opaque) {
                (Some(definition), _) => Ok(Some(definition.clone())),
                (None, Some(opaque)) => self.opaque_value(opaque),
                (None, None) => Ok(None),
            };
        };
        let ConstantInfo::Defn(implementation) = candidate else {
            return Ok(None);
        };
        let Some((_, group)) = environment.find(&logical).and_then(logical_interface) else {
            return Ok(None);
        };
        if group.len() > self.limits.fir.max_functions {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ProgramTables,
                limit: self.limits.fir.max_functions,
                observed: group.len(),
            });
        }
        if group.is_empty() || !group.contains(&logical) {
            return Ok(None);
        }
        let group = group.to_vec();
        // Matching a suffix is not authority. Every member must be an admitted
        // safe logical half paired with an admitted Partial definition, with
        // the same exact telescope, universes, and complete mutual group.
        for member in &group {
            self.tick()?;
            let Some((logical_base, logical_group)) =
                environment.find(member).and_then(logical_interface)
            else {
                return Ok(None);
            };
            let executable_name = Name::str(member.clone(), "_unsafe_rec");
            let Some(ConstantInfo::Defn(executable_member)) = environment.find(&executable_name)
            else {
                return Ok(None);
            };
            if logical_group != group.as_slice()
                || executable_member.safety != DefinitionSafety::Partial
                || executable_member.base.type_ != logical_base.type_
                || executable_member.base.level_params != logical_base.level_params
                || executable_member.all.len() != group.len()
            {
                return Ok(None);
            }
            for (actual, logical_peer) in executable_member.all.iter().zip(&group) {
                self.tick()?;
                if actual != &Name::str(logical_peer.clone(), "_unsafe_rec") {
                    return Ok(None);
                }
            }
        }
        Ok(Some(implementation.clone()))
    }

    /// Native models are reached before executable-body lookup. A named
    /// initializer must not be bypassed by recognizing a stored library body;
    /// only an explicit, supported extern has the pin's precedence over init.
    pub(super) fn check_initialized_head(&mut self, head: &Expr) -> Result<(), IngressError> {
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(());
        };
        if !self
            .runtime_initializers
            .is_some_and(|names| names.contains(name))
            || self.implementation_target(name)?.is_some()
        {
            return Ok(());
        }
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            name,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(name).is_some())
        {
            Ok(())
        } else {
            Err(unsupported(
                "imported global requires runtime initialization",
            ))
        }
    }

    /// The pin compiles an opaque with no companion, extern or init attribute
    /// from its value (`Compiler/LCNF/ToDecl.lean`, `toDecl`). That runs here
    /// for a handed declaration or an imported opaque whose complete private
    /// journal rules out an initializer. An
    /// extern row is an explicit contract that the native catalogs, consulted
    /// before any body, did not satisfy, so it never falls back to the value.
    fn opaque_value(&mut self, opaque: &OpaqueVal) -> Result<Option<DefinitionVal>, IngressError> {
        let name = &opaque.base.name;
        if !self
            .executable_opaques
            .is_some_and(|names| names.contains(name))
        {
            return Ok(None);
        }
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            name,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(name).is_some())
        {
            return Ok(None);
        }
        Ok(Some(DefinitionVal {
            base: opaque.base.clone(),
            value: opaque.value.clone(),
            hints: ReducibilityHints::Opaque,
            safety: if opaque.is_unsafe {
                DefinitionSafety::Unsafe
            } else {
                DefinitionSafety::Safe
            },
            all: opaque.all.clone(),
        }))
    }

    pub(super) fn has_recursive_companion(&mut self, name: &Name) -> Result<bool, IngressError> {
        self.tick()?;
        Ok(self
            .environment
            .contains(&Name::str(name.clone(), "_unsafe_rec")))
    }

    /// The pin restores logical names inside companion bodies before looking
    /// up attributes. Only a fully linked Partial declaration permits that
    /// normalization here; an arbitrary name suffix supplies no authority.
    pub(super) fn recursive_parent(&mut self, name: &Name) -> Result<Option<Name>, IngressError> {
        let Some(parent) = self.recursive_parent_candidate(name) else {
            return Ok(None);
        };
        let Some(definition) = self.recursive_definition(name)? else {
            return Err(unsupported("invalid recursive executable companion"));
        };
        if definition.base.name != *name {
            return Err(unsupported("invalid recursive executable companion"));
        }
        Ok(Some(parent))
    }

    /// A cheap lookup filter only. Callers must use `recursive_parent` before
    /// this proposed parent can select any executable attribute or declaration.
    pub(super) fn recursive_parent_candidate(&self, name: &Name) -> Option<Name> {
        (matches!(name.leaf_view(), LeafView::Str("_unsafe_rec"))
            && matches!(self.environment.find(name), Some(ConstantInfo::Defn(value))
                if value.safety == DefinitionSafety::Partial))
        .then(|| name.parent())
    }

    /// Explicit native implementations belong to the logical declaration and
    /// precede its companion, as in the pin's ToDecl. Checked Float helpers use
    /// their complete model before preserving the logical native head. An extern
    /// that is not the pin's never disappears when an executable head acquires a
    /// different name: the attribute check refuses it first.
    fn companion_has_native_parent(&mut self, logical: &Name) -> Result<bool, IngressError> {
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            logical,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if !self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(logical).is_some())
        {
            return Ok(false);
        }
        let native = self.native_intrinsic_binding(logical)?.is_some()
            || self.native_natural_decision_target(logical)?.is_some()
            || (source_intrinsics::float::is_primitive(logical) && self.imported_float_model()?)
            || match source_intrinsics::io::fs::Operation::from_name(logical) {
                Some(operation) => source_intrinsics::io::fs::primitive_matches(
                    self.environment,
                    operation,
                    &mut self.externs,
                    &mut self.visited,
                    self.limits,
                )?,
                None => false,
            };
        // A safe definition's value is exactly what the pin's extern contract computes
        // (`executable_definition`), so `Lean.Name.beq` runs its checked companion. An opaque's
        // value is only an inhabitant, and its extern may have effects.
        if !native
            && !matches!(self.environment.find(logical), Some(ConstantInfo::Defn(definition))
                if definition.safety == DefinitionSafety::Safe)
        {
            return Err(unsupported(
                "recursive companion extern has no supported native implementation",
            ));
        }
        Ok(native)
    }

    /// Select before executable inlining, while retaining the source telescope.
    /// A direct companion reference stays stable unless its logical parent's
    /// native extern has precedence; ordinary parent references select the
    /// checked companion exactly once.
    pub(super) fn recursive_companion_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        if let Some(parent) = self.recursive_parent(requested)? {
            return Ok(self.companion_has_native_parent(&parent)?.then_some(parent));
        }
        if self
            .environment
            .find(requested)
            .and_then(logical_interface)
            .is_none()
            || !self.has_recursive_companion(requested)?
        {
            return Ok(None);
        }
        let Some(implementation) = self.recursive_definition(requested)? else {
            return Err(unsupported("invalid recursive executable companion"));
        };
        if self.companion_has_native_parent(requested)? {
            return Ok(None);
        }
        Ok(Some(implementation.base.name))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod total_tests;

#[cfg(test)]
mod unsafe_tests;
