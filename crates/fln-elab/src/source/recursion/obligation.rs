//! Preserve ordinary source typing before structural recursion rebinds locals.
//!
//! The self name is only an abstract local with the declared function type.
//! A checked proof retains the original body as an unused let initializer, so
//! both checkers validate it and runtime proof erasure removes the obligation.
use super::*;

/// Original header identities and lexical scope, saved before elaborating the
/// source body. Nested matches/functions cannot change the certificate's self.
pub(in crate::source) struct OriginalBody {
    recursion: Recursion,
    locals: LocalContext,
    tactic_start: usize,
}

fn source_typing_witness() -> Result<(Expr, Expr), NatDefinitionElabError> {
    // No declaration of True, Eq, or another seed constant is required. The
    // proposition is (P : Prop) -> P -> P, proved by the identity function.
    let p = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
    let outer_p = Expr::bvar(1).map_err(|_| failure(SourceInferenceError::Scope))?;
    let proposition = Expr::forall_e(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::forall_e(Name::anonymous(), p.clone(), outer_p, BinderInfo::Default),
        BinderInfo::Default,
    );
    let proof = Expr::lam(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::lam(Name::anonymous(), p.clone(), p, BinderInfo::Default),
        BinderInfo::Default,
    );
    Ok((proof, proposition))
}

impl Context {
    /// Retain the source branch's typing before constructor-index substitution
    /// and recursive-call lowering. This proof is closed over the complete
    /// source context, including its abstract self and original header locals:
    /// later substitutions cannot repair an invalid initializer by replacing
    /// one of its old indices. Admission checks the proof's unused initializer;
    /// runtime proof erasure discards the complete obligation.
    pub(in crate::source) fn source_branch_typing_obligation(
        &mut self,
        value: &Expr,
        expected: &Expr,
    ) -> Result<(Typed, Typed), NatDefinitionElabError> {
        let mut locals = self.txn.lctx.decls().to_vec();
        self.capture_branch_peer_headers(value, &mut locals)?;
        let outer = LocalContext::new();

        // A hole may occur only in a local's type or definition. Capture these
        // hidden dependencies in lexical order before wrapping the telescope,
        // retaining lets rather than pretending their values are arbitrary.
        for index in 0..locals.len() {
            self.tick()?;
            let local = &locals[index];
            let is_let = local.value.is_some();
            let value = local
                .value
                .clone()
                .unwrap_or_else(|| Expr::fvar(local.id.clone()));
            let mut declaration = Typed {
                value: self.instantiate(&value)?,
                type_: self.instantiate(&local.type_)?,
            };
            self.capture_source_bound_metavars(&locals, &outer, &mut declaration)?;
            locals[index].type_ = declaration.type_;
            if is_let {
                locals[index].value = Some(declaration.value);
            }
        }
        let mut branch = Typed {
            value: self.instantiate(value)?,
            type_: self.instantiate(expected)?,
        };
        // This path also closes postponed coercion and refinement holes. Their
        // original goals keep their source contexts and are solved normally;
        // no branch-local defaulting or second source elaboration is needed.
        self.capture_source_bound_metavars(&locals, &outer, &mut branch)?;
        let (proof, proposition) = source_typing_witness()?;
        let mut checked = Typed {
            value: Expr::let_e(
                Name::anonymous(),
                branch.type_.clone(),
                branch.value.clone(),
                proof,
                false,
            ),
            type_: proposition,
        };
        for local in locals.iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            let body = checked
                .value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let type_ = checked
                .type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if let Some(value) = &local.value {
                let value = self.instantiate(value)?;
                checked.value = Expr::let_e(
                    local.user_name.clone(),
                    domain.clone(),
                    value.clone(),
                    body,
                    false,
                );
                checked.type_ = Expr::let_e(local.user_name.clone(), domain, value, type_, false);
            } else {
                checked.value = Expr::lam(
                    local.user_name.clone(),
                    domain.clone(),
                    body,
                    local.binder_info,
                );
                checked.type_ =
                    Expr::forall_e(local.user_name.clone(), domain, type_, local.binder_info);
            }
        }
        if checked.value.has_fvar()
            || checked.type_.has_fvar()
            || checked.value.has_loose_bvars()
            || checked.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok((branch, checked))
    }

    pub(super) fn original_recursive_body_obligation(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let original = self.start_recursive_body_obligation();
        let term = self.term(syntax, expected)?;
        self.finish_recursive_body_obligation(original, term)
    }

    pub(in crate::source) fn start_recursive_body_obligation(&mut self) -> OriginalBody {
        let recursion = self
            .recursion
            .clone()
            .expect("prepared structural candidate");
        let locals = self.txn.lctx.clone();
        // Ordinary matching keeps the original header locals. In particular,
        // `xs : Vec A n` is not silently replaced by a constructor whose result
        // index makes an otherwise invalid source branch typecheck.
        self.recursion
            .as_mut()
            .expect("prepared structural candidate")
            .pending = false;
        OriginalBody {
            recursion,
            locals,
            tactic_start: self.postponed_tactics.len(),
        }
    }

    /// Tactics waiting for an inferred result can still refer to the
    /// abstract self or below dictionary. Resolve this body's tactics while
    /// those locals are in scope. Abstracting a hole first would let its
    /// later assignment reintroduce the free variable.
    pub(super) fn finish_recursive_body_constraints(
        &mut self,
        tactic_start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances_with_defaults()?;
        while self.resume_postponed_tactics_from(tactic_start, true)? {
            self.resolve_instances_with_defaults()?;
        }
        self.flush(true)
    }

    /// Close an already elaborated original body over its abstract self. Local
    /// course candidates perform that pass on the shared source task stack.
    pub(in crate::source) fn finish_recursive_body_obligation(
        &mut self,
        saved: OriginalBody,
        original: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let OriginalBody {
            recursion,
            locals,
            tactic_start,
        } = saved;
        self.finish_recursive_body_constraints(tactic_start)?;
        let value = self
            .instantiate(&original.value)?
            .abstract_fvar(&recursion.marker, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let type_ = self
            .instantiate(&original.type_)?
            .abstract_fvar(&recursion.marker, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let domain = self.instantiate(&recursion.reference.type_)?;
        self.txn.lctx = locals;
        self.recursion = Some(recursion);
        self.original_body_obligation(domain, value, type_)
    }

    /// `fun self => let _ : type_ := value; proof`, where `value` is the definition's original
    /// body over the abstract self `#0`. Every reader of `_fln_structural.<h>` (the executable
    /// companion, `_sunfold`, source smart unfolding) takes that `let` value as the original body,
    /// so a contextual match's obligation has this same shape over `C[match]`.
    pub(in crate::source) fn original_body_obligation(
        &mut self,
        domain: Expr,
        value: Expr,
        type_: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.tick()?;
        let (proof, proposition) = source_typing_witness()?;
        // `value` and `type_` are open only over #0 = self (and the original
        // header FVars). The checked initializer occurs before its let binder;
        // the closed proof has no references to shift under that binder.
        let checked = Expr::let_e(Name::anonymous(), type_, value, proof, false);
        Ok(Typed {
            value: Expr::lam(
                Name::anonymous(),
                domain.clone(),
                checked,
                BinderInfo::Default,
            ),
            type_: Expr::forall_e(Name::anonymous(), domain, proposition, BinderInfo::Default),
        })
    }
}
