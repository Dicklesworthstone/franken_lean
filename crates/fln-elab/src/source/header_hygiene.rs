//! Anonymous binders in module headers and opaque bodies. The declaration
//! name seeds Lean's quotation context, but here an anonymous instance only
//! gets its name *after* its type checks. Keep scopes by local identity until
//! then. The ordinary local and metavariable supply must remain independent.

use super::*;
use fln_core::lean_hash::mix_hash;
use fln_core::name::hygiene::{FIRST_FRONTEND_MACRO_SCOPE, MacroScope, add_macro_scope};

#[derive(Clone)]
pub(super) struct HeaderHygiene {
    pub(super) next: MacroScope,
    binders: Vec<(FVarId, &'static str, MacroScope)>,
    body_context: Option<Name>,
}

impl HeaderHygiene {
    fn reserve(&mut self, count: u64) -> Result<std::ops::Range<u64>, NatDefinitionElabError> {
        let start = self.next;
        self.next = start
            .checked_add(count)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        Ok(start..self.next)
    }

    pub(super) fn fresh(&mut self) -> Result<MacroScope, NatDefinitionElabError> {
        Ok(self.reserve(1)?.start)
    }

    pub(super) fn anonymous_binder(
        &mut self,
        name: &mut Name,
        lambda: bool,
        style: BinderInfo,
    ) -> Result<(), NatDefinitionElabError> {
        let scope = self.fresh()?;
        if lambda && let Some(context) = &self.body_context {
            let stem = if style == BinderInfo::InstImplicit {
                "inst"
            } else {
                "x"
            };
            *name = add_macro_scope(context, &Name::from_components([stem]), scope)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        Ok(())
    }
}

impl Context {
    pub(super) fn begin_header_hygiene(&mut self) {
        if self.source_scope.source_module.is_some() || self.source_scope.private_module.is_some() {
            self.header_hygiene = Some(Box::new(HeaderHygiene {
                next: FIRST_FRONTEND_MACRO_SCOPE + 1,
                binders: Vec::new(),
                body_context: None,
            }));
        }
    }

    pub(super) fn header_scope(&mut self) -> Result<Option<MacroScope>, NatDefinitionElabError> {
        self.header_hygiene
            .as_deref_mut()
            .map(HeaderHygiene::fresh)
            .transpose()
    }

    pub(super) fn header_hole_scopes(
        &mut self,
        names: &[Syntax],
    ) -> Result<std::ops::Range<u64>, NatDefinitionElabError> {
        let Some(header) = &mut self.header_hygiene else {
            return Ok(0..0);
        };
        let count = names
            .iter()
            .filter(|s| !matches!(s, Syntax::Ident { .. }))
            .count();
        header.reserve(count as u64)
    }

    pub(super) fn record_header_name(
        &mut self,
        id: &FVarId,
        stem: &'static str,
        scope: Option<MacroScope>,
    ) {
        if let (Some(header), Some(scope)) = (&mut self.header_hygiene, scope) {
            header.binders.push((id.clone(), stem, scope));
        }
    }

    fn quotation_context(
        &self,
        declaration: &Name,
        mutual: bool,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let module = self
            .source_scope
            .source_module
            .as_ref()
            .or(self.source_scope.private_module.as_ref())
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let Some(short) = own_short_name(declaration).pop() else {
            return Ok(None);
        };
        // Records use Name.hash. A single opaque or instance enters
        // MutualDef.elabMutualDef with a singleton array of names.
        let hash = if mutual {
            mix_hash(7, short.hash())
        } else {
            short.hash()
        };
        Ok(Some(Name::str(
            Name::num(module.clone(), u64::from(hash as u32)),
            "_hygCtx",
        )))
    }

    pub(super) fn begin_opaque_body(
        &mut self,
        declaration: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        let context = self.quotation_context(declaration, true)?;
        if let Some(header) = &mut self.header_hygiene {
            header.body_context = context;
        }
        Ok(())
    }

    pub(super) fn finish_header_hygiene(
        &mut self,
        declaration: &Name,
        parameters: &mut [LocalDecl],
        instance: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let Some(header) = self.header_hygiene.take() else {
            return Ok(());
        };
        if header.binders.is_empty() {
            return Ok(());
        }
        let Some(context) = self.quotation_context(declaration, instance)? else {
            return Ok(());
        };
        let mut binders = header.binders.into_iter().peekable();
        for parameter in parameters {
            if let Some((_, stem, scope)) = binders.next_if(|(id, ..)| *id == parameter.id) {
                let name = add_macro_scope(&context, &Name::from_components([stem]), scope)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                self.txn
                    .lctx
                    .set_user_name(&parameter.id, name.clone())
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                parameter.user_name = name;
            }
        }
        if binders.next().is_some() {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(())
    }
}
