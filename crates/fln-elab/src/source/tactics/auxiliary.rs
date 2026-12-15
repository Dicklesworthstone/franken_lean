//! `as_aux_lemma` isolates the current goal, closes its proof over ordinary
//! local dependencies, and replaces it by an application of a checked theorem.
//! The returned declaration effect still needs the engine's independent seat.
use super::*;
use fln_env::constants::{ConstantVal, TheoremVal};

const MAX_AUXILIARY_LEMMAS: usize = 256;

#[derive(Clone, Default)]
pub(in crate::source) struct AuxLemmaCache(Vec<CachedLemma>);

#[derive(Clone)]
struct CachedLemma {
    type_: Expr,
    levels: Vec<Name>,
    name: Name,
    private: bool,
}

impl Context {
    /// A child proof owns one fresh goal. Its sibling work and outer control
    /// barriers remain on the ordinary term task stack until this child closes.
    pub(in crate::source) fn start_auxiliary_proof<'a>(
        &mut self,
        goal: &ProofGoal,
        body: &'a Syntax,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations || self.aux_names.is_none() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "an entry point or declaration header that does not return auxiliary declarations",
            )));
        }
        self.txn.lctx = goal.lctx.clone();
        let target = self.instantiate(&goal.target)?;
        let sort = self
            .known_type(&target)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        if !matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_always_zero()) {
            return Err(error(TacticError::ExpectedProposition));
        }
        let instructions = self.proof_instructions(body)?;
        let (root, mut child) = self.proof_goal(target.clone())?;
        child.no_implicit_lambda = goal.no_implicit_lambda;
        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
            self.goal_tags.insert(child.id.clone(), tag);
        }
        Ok(ProofState {
            extent: self.observation_extent(body)?.map(Box::new),
            saved: goal.lctx.clone(),
            target,
            root,
            instructions,
            cursor: 0,
            work: vec![Work::Goal(child)],
            controls: Vec::new(),
            owned_frame: None,
        })
    }

    pub(in crate::source) fn finish_auxiliary_proof(
        &mut self,
        goal: ProofGoal,
        term: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let mut term = self.finish_open_universes(term)?;
        // Ordinary proof holes have already failed. Declaration finalization
        // may defer a local recursive function, but an auxiliary predecessor
        // cannot refer to that still-unassigned expression obligation.
        if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "deferred expression obligations in an auxiliary closure",
            )));
        }
        if term.value.has_level_mvar() || term.type_.has_level_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "unresolved universe variables in an auxiliary closure",
            )));
        }

        // A cache hit can replace this proof by an earlier theorem of the
        // same type. Check the completed child before its body can disappear,
        // using the same metered assignment check as a speculative exact.
        let check = self.hole(term.type_.clone())?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::SafeDefinitions;
        let report = self
            .txn
            .unify(&check, &term.value, budget)
            .map_err(|reason| failure(SourceInferenceError::Unification(Box::new(reason))))?;
        assert!(report.awakened.is_empty(), "private source queue");

        // Closure visits the target and proof before processing free-variable
        // declarations, in reverse local order. Preserve that universe order
        // while using the ordinary local telescope for expression arguments.
        let mut parameters = Vec::new();
        for root in [&term.type_, &term.value] {
            for parameter in decision::level_params_in_order(root, || self.tick())? {
                if !parameters.contains(&parameter) {
                    parameters.push(parameter);
                }
            }
        }
        let mut reads = self.elimination_reads(&term.type_)?;
        reads.extend(self.elimination_reads(&term.value)?);
        let mut captures = Vec::new();
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            // Lean's default closure decides which let values require zeta
            // expansion by tracking type-checker reductions. Lambda-abstracting
            // one blindly can change definitional equality. Keep this boundary
            // explicit until that tracking is supported by the native checker.
            if local.value.is_some() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "captured let variables requiring zetaDelta closure tracking",
                )));
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() || local.type_.has_level_mvar() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "unresolved dependencies in an auxiliary closure",
                )));
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            for parameter in decision::level_params_in_order(&local.type_, || self.tick())? {
                if !parameters.contains(&parameter) {
                    parameters.push(parameter);
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "a local dependency outside the captured telescope",
            )));
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        for local in captures {
            self.tick()?;
            term.value = Expr::lam(
                local.user_name.clone(),
                local.type_.clone(),
                term.value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
            term.type_ = Expr::forall_e(
                local.user_name,
                local.type_,
                term.type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        if term.value.has_fvar()
            || term.type_.has_fvar()
            || term.value.has_loose_bvars()
            || term.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        let levels: Vec<_> = parameters
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let renamed: Vec<_> = levels.iter().cloned().map(Level::param).collect();
        term.type_ = self.instantiate_params(&term.type_, &parameters, &renamed)?;
        term.value = self.instantiate_params(&term.value, &parameters, &renamed)?;
        let name = self.checked_auxiliary_lemma(term.type_, term.value, levels)?;
        let value = arguments.into_iter().fold(
            Expr::const_(name, parameters.into_iter().map(Level::param).collect()),
            Expr::app,
        );
        self.close_proof_goal(goal, value)
    }

    pub(super) fn checked_auxiliary_lemma(
        &mut self,
        type_: Expr,
        value: Expr,
        levels: Vec<Name>,
    ) -> Result<Name, NatDefinitionElabError> {
        let private = self.auxiliary_declarations_are_private();
        for index in 0..self.aux_lemma_cache.0.len() {
            self.tick()?;
            let entry = &self.aux_lemma_cache.0[index];
            if (!entry.private || private) && entry.type_ == type_ && entry.levels == levels {
                return Ok(entry.name.clone());
            }
        }
        if self.aux_lemma_cache.0.len() >= MAX_AUXILIARY_LEMMAS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let name = self.aux_decl_name(&Name::from_components(["_proof"]))?;
        self.expose_auxiliary_declaration(Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: levels.clone(),
                type_: type_.clone(),
            },
            value,
            all: vec![name.clone()],
        }))?;
        self.aux_lemma_cache.0.push(CachedLemma {
            type_,
            levels,
            name: name.clone(),
            private,
        });
        Ok(name)
    }

    /// Enter `private_decl% e` (`elabPrivateDecl`, `Lean/Elab/BuiltinTerm.lean:465-482`):
    /// reserve a public auxiliary name while exporting, then switch to the private world
    /// (`withoutExporting`) to elaborate `e`.
    pub(in crate::source) fn enter_private_decl(
        &mut self,
        infer_head_implicits: bool,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        self.enter_private_decl_inner(false, infer_head_implicits)
    }

    /// Exit exporting mode for a `Prop`-valued `by ...` proof tactic inside a public
    /// declaration (`Lean/Elab/SyntheticMVars.lean:474-528`), abstracting the proof
    /// into a kernel-checked auxiliary theorem on exit.
    pub(in crate::source) fn enter_private_proof_tactic(
        &mut self,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        self.enter_private_decl_inner(true, false)
    }

    fn enter_private_decl_inner(
        &mut self,
        for_proof_tactic: bool,
        infer_head_implicits: bool,
    ) -> Result<PrivateDeclState, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || (self.aux_names.is_none() && self.diagnostic_declaration.is_none())
        {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "private_decl% in a context that does not return auxiliary declarations",
            )));
        }
        let Some((mut priv_env, priv_scope)) = self.private_decl_world.clone() else {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "private_decl% without a private module world",
            )));
        };
        // Reserve the public auxiliary name BEFORE entering the private world, matching
        // Lean 4's `let name ← mkAuxDeclName \`_private; withoutExporting do ...`.
        // During declaration header elaboration `self.aux_names` is not installed yet
        // (matching `optional/quotation.rs:56-72`); borrow `header_aux_names` transiently
        // so the body's async child generator remains untouched.
        let temporary_names = self.aux_names.is_none();
        if temporary_names {
            let owner = self
                .diagnostic_declaration
                .clone()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            self.aux_names = Some(
                self.header_aux_names
                    .take()
                    .unwrap_or_else(|| tactics::AuxNames::new(owner, false)),
            );
        }
        let aux_name_result = self.aux_decl_name(&Name::from_components(["_private"]));
        if temporary_names {
            self.header_aux_names = self.aux_names.take();
        }
        let aux_name = aux_name_result?;
        // Replay any earlier auxiliaries created in this declaration so the private world
        // stays coherent with the public world's prefix.
        let existing: Vec<_> = self.auxiliary_declarations.clone();
        for decl in existing {
            if declaration_name(&decl).is_some_and(|name| !priv_env.contains(name)) {
                priv_env = self.admit_auxiliary_into_env(&priv_env, decl)?;
            }
        }
        if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
            *stored_env = priv_env.clone();
        }
        let priv_with_reducibility = priv_scope
            .local_reducibility
            .environment(&priv_env)
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
        let state = PrivateDeclState {
            aux_name,
            for_proof_tactic,
            infer_head_implicits,
            aux_start: self.auxiliary_declarations.len(),
            saved_env: std::mem::replace(&mut self.txn.env, priv_with_reducibility),
            saved_instance_scopes: std::mem::replace(
                &mut self.source_scope.instance_scopes,
                priv_scope.instance_scopes,
            ),
            saved_local_reducibility: std::mem::replace(
                &mut self.source_scope.local_reducibility,
                priv_scope.local_reducibility,
            ),
            saved_computability: std::mem::replace(
                &mut self.source_scope.computability,
                priv_scope.computability,
            ),
            saved_native: std::mem::replace(&mut self.native, priv_scope.native),
            saved_lctx: self.txn.lctx.clone(),
        };
        self.private_auxiliary_declarations = true;
        self.clear_world_caches();
        Ok(state)
    }

    /// Exit `private_decl% e`: close the privately elaborated term over captured locals,
    /// admit the full declaration in the private world, restore the public world, and admit
    /// only its public `Axiom` interface there (refusing any leaked private type).
    pub(in crate::source) fn finish_private_decl(
        &mut self,
        state: PrivateDeclState,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        use fln_env::constants::{AxiomVal, DefinitionSafety, DefinitionVal, ReducibilityHints};

        self.flush(false)?;
        self.resolve_instances(false)?;
        self.txn.lctx = state.saved_lctx.clone();
        let mut term = self.finish_open_universes(term)?;
        if state.for_proof_tactic
            && !term.type_.has_expr_mvar()
            && matches!(
                term.value.node(),
                ExprNode::FVar { id } if state.saved_lctx.find(id).is_some()
            )
        {
            // Match Lean 4 `SyntheticMVars.lean:522` (`if !e.isFVar`): a direct
            // public local hypothesis needs no auxiliary bridge theorem.
            self.txn.env = state.saved_env;
            self.source_scope.instance_scopes = state.saved_instance_scopes;
            self.source_scope.local_reducibility = state.saved_local_reducibility;
            self.source_scope.computability = state.saved_computability;
            self.native = state.saved_native;
            self.private_auxiliary_declarations = false;
            self.clear_world_caches();
            return Ok(term);
        }
        if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "unresolved expression metavariables in private_decl%",
            )));
        }
        let mut call_type = term.type_.clone();
        // private_decl% parses at maxPrec. In `private_decl% f x` the
        // auxiliary closes over f before the outer application sees x.
        // Lean.Meta.Closure turns inferred metavariables into explicit
        // parameters. Keep @f, strict implicits and expected types intact.
        let mut parameters = Vec::new();
        if state.infer_head_implicits {
            let mut tail = term.type_.clone();
            while let ExprNode::ForallE {
                binder_type,
                binder_info: BinderInfo::Implicit,
                body,
                ..
            } = tail.node()
            {
                self.tick()?;
                parameters.push(binder_type.clone());
                tail = body.clone();
            }
            if !parameters.is_empty() {
                if term.value.has_loose_bvars() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                term.type_ = tail;
                for index in (0..parameters.len()).rev() {
                    let index = u32::try_from(index)
                        .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                    let arg =
                        Expr::bvar(index).map_err(|_| failure(SourceInferenceError::Scope))?;
                    term.value = Expr::app(term.value, arg);
                }
                for ty in parameters.iter().rev() {
                    term.value = Expr::lam(
                        Name::anonymous(),
                        ty.clone(),
                        term.value,
                        BinderInfo::Default,
                    );
                    term.type_ = Expr::forall_e(
                        Name::anonymous(),
                        ty.clone(),
                        term.type_,
                        BinderInfo::Default,
                    );
                }
            }
        }
        let mut sig_sources = Vec::new();
        for source in decision::level_sources_in_order(&term.type_, || self.tick())? {
            if !sig_sources.contains(&source) {
                sig_sources.push(source);
            }
        }
        let mut val_sources = Vec::new();
        for source in decision::level_sources_in_order(&term.value, || self.tick())? {
            if !val_sources.contains(&source) {
                val_sources.push(source);
            }
        }
        let mut reads = self.elimination_reads(&term.type_)?;
        reads.extend(self.elimination_reads(&term.value)?);
        let mut captures = Vec::new();
        for local in state.saved_lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() {
                return Err(error(TacticError::AuxLemmaUnsupported(
                    "unresolved local dependencies in private_decl%",
                )));
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            if let Some(val) = local.value.as_mut() {
                *val = self.instantiate(val)?;
                if val.has_expr_mvar() {
                    return Err(error(TacticError::AuxLemmaUnsupported(
                        "unresolved let dependencies in private_decl%",
                    )));
                }
                reads.extend(self.elimination_reads(val)?);
                for source in decision::level_sources_in_order(val, || self.tick())? {
                    if !sig_sources.contains(&source) {
                        sig_sources.push(source);
                    }
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Err(error(TacticError::AuxLemmaUnsupported(
                "a local dependency outside the captured telescope in private_decl%",
            )));
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        for local in captures {
            self.tick()?;
            if let Some(val) = local.value {
                term.value = Expr::let_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    val.clone(),
                    term.value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    false,
                );
                let abs_ty = term
                    .type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_ty.has_loose_bvar(0) {
                    term.type_ = Expr::let_e(local.user_name, local.type_, val, abs_ty, false);
                }
            } else {
                term.value = Expr::lam(
                    local.user_name.clone(),
                    local.type_.clone(),
                    term.value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
                term.type_ = Expr::forall_e(
                    local.user_name,
                    local.type_,
                    term.type_
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
        }
        if term.value.has_fvar()
            || term.type_.has_fvar()
            || term.value.has_loose_bvars()
            || term.type_.has_loose_bvars()
        {
            return Err(failure(SourceInferenceError::Scope));
        }
        // Keep every level parameter from signature/body/captures plus every
        // open level mvar referenced in the signature or captured telescope.
        // Any open level mvar appearing ONLY inside the proof value is defaulted
        // to `0` so proof-internal holes never leak extra universe parameters
        // into public theorem signatures.
        let mut sources = sig_sources;
        let mut proof_only_mvars = Vec::new();
        for source in val_sources {
            match &source {
                decision::LevelSource::Param(_) => {
                    if !sources.contains(&source) {
                        sources.push(source);
                    }
                }
                decision::LevelSource::MVar(id) => {
                    if !sources.contains(&source) {
                        proof_only_mvars.push(id.clone());
                    }
                }
            }
        }
        let levels: Vec<_> = sources
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let mut old_params = Vec::new();
        let mut new_param_levels = Vec::new();
        let mut uctx = crate::universe::UniverseStore::new();
        for (source, level_name) in sources.iter().zip(levels.iter()) {
            match source {
                decision::LevelSource::Param(name) => {
                    old_params.push(name.clone());
                    new_param_levels.push(Level::param(level_name.clone()));
                }
                decision::LevelSource::MVar(id) => {
                    uctx.assign(id.clone(), Level::param(level_name.clone()));
                }
            }
        }
        for id in proof_only_mvars {
            uctx.assign(id, Level::zero());
        }
        if !old_params.is_empty() {
            term.type_ = self.instantiate_params(&term.type_, &old_params, &new_param_levels)?;
            term.value = self.instantiate_params(&term.value, &old_params, &new_param_levels)?;
        }
        if term.type_.has_level_mvar() {
            term.type_ = uctx
                .instantiate_expr(&term.type_)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        if term.value.has_level_mvar() {
            term.value = uctx
                .instantiate_expr(&term.value)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        let sort = self
            .known_type(&term.type_)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let is_prop = matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.normalize().is_zero());
        let base = ConstantVal {
            name: state.aux_name.clone(),
            level_params: levels,
            type_: term.type_.clone(),
        };
        let mut computable_data_bridge = false;
        // A tactic proof is a theorem. Explicit private_decl% uses
        // mkAuxDefinitionFor even when its result is a proof (BuiltinTerm.lean).
        let full_decl = if state.for_proof_tactic && is_prop {
            Declaration::Thm(TheoremVal {
                base: base.clone(),
                value: term.value,
                all: vec![state.aux_name.clone()],
            })
        } else {
            // Check computability in the private world before switching back to the
            // public world's `Axiom` interface (`Lean/Elab/BuiltinTerm.lean:477-478`).
            if !is_prop && !self.declaration_is_noncomputable && !self.noncomputable_definition {
                let saved_lctx = std::mem::take(&mut self.txn.lctx);
                let codegen = self.check_definition_codegen(&Typed {
                    value: term.value.clone(),
                    type_: term.type_.clone(),
                });
                self.txn.lctx = saved_lctx;
                let noncomp = codegen?;
                if noncomp {
                    self.noncomputable_definition = true;
                } else {
                    computable_data_bridge = true;
                }
            }
            Declaration::Defn(DefinitionVal {
                base: base.clone(),
                value: term.value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![state.aux_name.clone()],
            })
        };
        // Any auxiliaries generated inside `private_decl%` (before the bridge itself)
        // stay strictly private to the private world.
        let nested_aux: Vec<_> = self.auxiliary_declarations[state.aux_start..].to_vec();
        for decl in &nested_aux {
            if let Some(name) = declaration_name(decl) {
                self.auxiliary_visibility.private_only.insert(name.clone());
            }
        }
        // Admit the full declaration once into the private world (kernel-checked!).
        if let Some((mut raw_priv_env, _)) = self.private_decl_world.clone() {
            for decl in nested_aux {
                if declaration_name(&decl).is_some_and(|name| !raw_priv_env.contains(name)) {
                    raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, decl)?;
                }
            }
            raw_priv_env = self.admit_auxiliary_into_env(&raw_priv_env, full_decl.clone())?;
            if let Some((stored_env, _)) = self.private_decl_world.as_mut() {
                *stored_env = raw_priv_env;
            }
        } else {
            let priv_checked_env = self.txn.env.clone();
            let _ = self.admit_auxiliary_into_env(&priv_checked_env, full_decl.clone())?;
        }
        // Restore the public world, then admit ONLY the public `Axiom` interface
        // (mechanically rejecting any private constant leaking into the type).
        self.txn.env = state.saved_env;
        self.source_scope.instance_scopes = state.saved_instance_scopes;
        self.source_scope.local_reducibility = state.saved_local_reducibility;
        self.source_scope.computability = state.saved_computability;
        self.native = state.saved_native;
        self.private_auxiliary_declarations = false;
        self.clear_world_caches();
        let interface = Declaration::Axiom(AxiomVal {
            base,
            is_unsafe: false,
        });
        let public_env = self.txn.env.clone();
        self.txn.env = self.admit_auxiliary_into_env(&public_env, interface)?;
        self.auxiliary_declarations.push(full_decl);
        self.auxiliary_visibility
            .private_bridge
            .insert(state.aux_name.clone());
        if computable_data_bridge {
            self.auxiliary_visibility
                .computable_private_bridge
                .insert(state.aux_name.clone());
        }
        let call_levels = sources
            .into_iter()
            .map(|source| match source {
                decision::LevelSource::Param(name) => Level::param(name),
                decision::LevelSource::MVar(id) => Level::mvar(id),
            })
            .collect();
        let mut value = arguments
            .into_iter()
            .fold(Expr::const_(state.aux_name, call_levels), Expr::app);
        // Allocate the application holes after restoring the public world.
        // Later arguments solve them with the ordinary source unifier.
        for _ in parameters {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = call_type.node()
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let argument = self.hole(binder_type.clone())?;
            call_type = self.substitute(body, &argument)?;
            value = Expr::app(value, argument);
        }
        Ok(Typed {
            value,
            type_: call_type,
        })
    }

    /// Mirror Lean 4's `abstractNestedProofs` (`Lean/Meta/AbstractNestedProofs.lean`)
    /// for `Prop`-valued `by ...` proofs embedded inside a non-`module` declaration
    /// header (e.g. subtype witnesses `⟨x, by simpa ...⟩` in a theorem statement):
    /// hoist closed proofs into a kernel-checked auxiliary theorem `<decl>._proof_k`
    /// so later tactics and unification in the proof body do not repeatedly traverse
    /// giant inlined proof terms. Falls back cleanly to `term` unchanged whenever
    /// the proof is trivial or references open expression metavariables.
    pub(in crate::source) fn try_abstract_header_proof(
        &mut self,
        saved_lctx: LocalContext,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.flush(false)?;
        self.resolve_instances(false)?;
        self.txn.lctx = saved_lctx.clone();
        let orig_value = self.instantiate(&term.value)?;
        let orig_type = self.instantiate(&term.type_)?;
        let fallback = Typed {
            value: orig_value.clone(),
            type_: orig_type.clone(),
        };
        if matches!(
            orig_value.node(),
            ExprNode::FVar { .. }
                | ExprNode::Const { .. }
                | ExprNode::BVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. }
        ) || orig_value.has_expr_mvar()
            || orig_type.has_expr_mvar()
            || orig_value.has_loose_bvars()
            || orig_type.has_loose_bvars()
            || self.aux_lemma_cache.0.len() >= MAX_AUXILIARY_LEMMAS
        {
            return Ok(fallback);
        }
        let mut sig_sources = Vec::new();
        for source in decision::level_sources_in_order(&orig_type, || self.tick())? {
            if !sig_sources.contains(&source) {
                sig_sources.push(source);
            }
        }
        let mut val_sources = Vec::new();
        for source in decision::level_sources_in_order(&orig_value, || self.tick())? {
            if !val_sources.contains(&source) {
                val_sources.push(source);
            }
        }
        let mut reads = self.elimination_reads(&orig_type)?;
        reads.extend(self.elimination_reads(&orig_value)?);
        let mut captures = Vec::new();
        for local in saved_lctx.decls().iter().rev() {
            self.tick()?;
            if !reads.remove(&local.id) {
                continue;
            }
            let mut local = local.clone();
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() {
                return Ok(fallback);
            }
            reads.extend(self.elimination_reads(&local.type_)?);
            for source in decision::level_sources_in_order(&local.type_, || self.tick())? {
                if !sig_sources.contains(&source) {
                    sig_sources.push(source);
                }
            }
            if let Some(val) = local.value.as_mut() {
                *val = self.instantiate(val)?;
                if val.has_expr_mvar() {
                    return Ok(fallback);
                }
                reads.extend(self.elimination_reads(val)?);
                for source in decision::level_sources_in_order(val, || self.tick())? {
                    if !sig_sources.contains(&source) {
                        sig_sources.push(source);
                    }
                }
            }
            captures.push(local);
        }
        if !reads.is_empty() {
            return Ok(fallback);
        }
        let arguments: Vec<_> = captures
            .iter()
            .rev()
            .filter(|local| local.value.is_none())
            .map(|local| Expr::fvar(local.id.clone()))
            .collect();
        let mut closed_value = orig_value;
        let mut closed_type = orig_type.clone();
        for local in captures {
            self.tick()?;
            if let Some(val) = local.value {
                closed_value = Expr::let_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    val.clone(),
                    closed_value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    false,
                );
                let abs_ty = closed_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abs_ty.has_loose_bvar(0) {
                    closed_type = Expr::let_e(local.user_name, local.type_, val, abs_ty, false);
                }
            } else {
                closed_value = Expr::lam(
                    local.user_name.clone(),
                    local.type_.clone(),
                    closed_value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
                closed_type = Expr::forall_e(
                    local.user_name,
                    local.type_,
                    closed_type
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
        }
        if closed_value.has_fvar()
            || closed_type.has_fvar()
            || closed_value.has_loose_bvars()
            || closed_type.has_loose_bvars()
        {
            return Ok(fallback);
        }
        let mut sources = sig_sources;
        let mut proof_only_mvars = Vec::new();
        for source in val_sources {
            match &source {
                decision::LevelSource::Param(_) => {
                    if !sources.contains(&source) {
                        sources.push(source);
                    }
                }
                decision::LevelSource::MVar(id) => {
                    if !sources.contains(&source) {
                        proof_only_mvars.push(id.clone());
                    }
                }
            }
        }
        let levels: Vec<_> = sources
            .iter()
            .enumerate()
            .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
            .collect();
        let mut old_params = Vec::new();
        let mut new_param_levels = Vec::new();
        let mut uctx = crate::universe::UniverseStore::new();
        for (source, level_name) in sources.iter().zip(levels.iter()) {
            match source {
                decision::LevelSource::Param(name) => {
                    old_params.push(name.clone());
                    new_param_levels.push(Level::param(level_name.clone()));
                }
                decision::LevelSource::MVar(id) => {
                    uctx.assign(id.clone(), Level::param(level_name.clone()));
                }
            }
        }
        for id in proof_only_mvars {
            uctx.assign(id, Level::zero());
        }
        if !old_params.is_empty() {
            closed_type = self.instantiate_params(&closed_type, &old_params, &new_param_levels)?;
            closed_value =
                self.instantiate_params(&closed_value, &old_params, &new_param_levels)?;
        }
        if closed_type.has_level_mvar() {
            closed_type = uctx
                .instantiate_expr(&closed_type)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        if closed_value.has_level_mvar() {
            closed_value = uctx
                .instantiate_expr(&closed_value)
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        let Some(sort) = self.known_type(&closed_type)? else {
            return Ok(fallback);
        };
        if !matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.normalize().is_zero())
        {
            return Ok(fallback);
        }
        let mut aux_name = None;
        for index in 0..self.aux_lemma_cache.0.len() {
            self.tick()?;
            let entry = &self.aux_lemma_cache.0[index];
            if !entry.private && entry.type_ == closed_type && entry.levels == levels {
                aux_name = Some(entry.name.clone());
                break;
            }
        }
        let aux_name = match aux_name {
            Some(name) => name,
            None => {
                let temporary_names = self.aux_names.is_none();
                if temporary_names {
                    let Some(owner) = self.diagnostic_declaration.clone() else {
                        return Ok(fallback);
                    };
                    self.aux_names = Some(
                        self.header_aux_names
                            .take()
                            .unwrap_or_else(|| tactics::AuxNames::new(owner, false)),
                    );
                }
                let reserved = self.aux_decl_name(&Name::from_components(["_proof"]));
                if temporary_names {
                    self.header_aux_names = self.aux_names.take();
                }
                let name = reserved?;
                self.expose_auxiliary_declaration(Declaration::Thm(TheoremVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: levels.clone(),
                        type_: closed_type.clone(),
                    },
                    value: closed_value,
                    all: vec![name.clone()],
                }))?;
                self.aux_lemma_cache.0.push(CachedLemma {
                    type_: closed_type,
                    levels,
                    name: name.clone(),
                    private: false,
                });
                name
            }
        };
        let call_levels = sources
            .into_iter()
            .map(|source| match source {
                decision::LevelSource::Param(name) => Level::param(name),
                decision::LevelSource::MVar(id) => Level::mvar(id),
            })
            .collect();
        let value = arguments
            .into_iter()
            .fold(Expr::const_(aux_name, call_levels), Expr::app);
        Ok(Typed {
            value,
            type_: orig_type,
        })
    }
}

pub(in crate::source) fn declaration_name(declaration: &Declaration) -> Option<&Name> {
    match declaration {
        Declaration::Axiom(val) => Some(&val.base.name),
        Declaration::Defn(val) => Some(&val.base.name),
        Declaration::Thm(val) => Some(&val.base.name),
        Declaration::Opaque(val) => Some(&val.base.name),
        _ => None,
    }
}

pub(in crate::source) struct PrivateDeclState {
    aux_name: Name,
    for_proof_tactic: bool,
    infer_head_implicits: bool,
    aux_start: usize,
    saved_env: Environment,
    saved_instance_scopes: crate::instances::scoped::ActiveScopes,
    saved_local_reducibility: crate::reducibility::LocalReducibility,
    saved_computability: Option<scope::computability::ComputabilityProvider>,
    saved_native: Option<crate::native::NativeProvider>,
    saved_lctx: LocalContext,
}
