//! The extra retrieval boundary needed when simp disables beta or zeta.
//!
//! Global theorems are indexed with `simpGlobalConfig`, even when explicitly
//! selected. Local proof expressions instead have wildcard argument keys. The
//! ordinary conservative key cache cannot distinguish a retained target redex
//! from its globally reduced key, so check that definite mismatch before matching.

use super::*;
use crate::source::reduce::SimpReductionConfig;

impl Context {
    pub(in crate::source::tactics::rewrite) fn simp_uses_global_index(
        &mut self,
        proof: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if self
            .simp_reductions
            .is_none_or(|config| config.beta && config.zeta && config.zeta_have)
        {
            return Ok(false);
        }
        let proof = self.instantiate(proof)?;
        let mut head = &proof;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr,
                ExprNode::LetE {
                    value,
                    non_dep: false,
                    ..
                } if super::super::matching::is_ascription(head) => {
                    head = value;
                }
                _ => return Ok(matches!(head.node(), ExprNode::Const { .. })),
            }
        }
    }

    /// The pin prepares a proof other than a global constant under the invocation's own
    /// configuration (`mkSimpTheoremFromExpr` with `ctx.indexConfig`). Without beta or zeta a
    /// statement that starts with that redex keeps it: `preprocess` finds no equation in it, so the
    /// rule is `redex = True`, indexed by the key `.other`. Return the retained redex, or `None`
    /// when `statement`'s head reduces as usual.
    pub(in crate::source::tactics::rewrite) fn simp_retained_redex(
        &mut self,
        statement: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(config) = self
            .simp_reductions
            .filter(|config| !(config.beta && config.zeta && config.zeta_have))
        else {
            return Ok(None);
        };
        let previous = self.simp_active_reductions.replace(config);
        let reduced =
            self.reduce_source_head(statement, UnificationTransparency::Abbreviations, false);
        self.simp_active_reductions = previous;
        let reduced = reduced?;
        let (head, args) = simp_key_spine(&reduced);
        let retained = match head.node() {
            ExprNode::Lam { .. } => !args.is_empty(),
            ExprNode::LetE { .. } => true,
            _ => false,
        };
        Ok(retained.then_some(reduced))
    }

    /// Whether the invocation's index keys `target` by `.other`, the only key at which a rule
    /// from [`Self::simp_retained_redex`] is found. A metavariable matches every key.
    pub(in crate::source::tactics::rewrite) fn simp_keyed_other(
        &mut self,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut config = self.simp_reductions.unwrap_or_default();
        config.proj = false;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let target = self.simp_index_head(target, config, true, &table)?;
        let (head, _) = simp_key_spine(&target);
        Ok(matches!(
            head.node(),
            ExprNode::Lam { .. }
                | ExprNode::LetE { .. }
                | ExprNode::Sort { .. }
                | ExprNode::MVar { .. }
        ))
    }

    /// Only inspect positions the global tree indexes. Metavariables, offsets,
    /// ignored arguments and `no_index` remain wildcards. Unknown key shapes
    /// remain candidates for the ordinary checked matcher.
    pub(in crate::source::tactics::rewrite) fn simp_global_index_admits(
        &mut self,
        pattern: &Expr,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let Some(mut target_config) = self.simp_reductions else {
            return Ok(true);
        };
        // `mkIndexConfig` copies invocation iota, but always disables projections.
        target_config.proj = false;
        let global_config = SimpReductionConfig {
            iota: false,
            proj: false,
            ..SimpReductionConfig::default()
        };
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut pending = vec![(pattern.clone(), target.clone(), true)];
        let mut visited = HashSet::new();
        // Allocation identities are stable only while these original nodes live.
        let mut retained = Vec::new();
        while let Some((pattern, target, root)) = pending.pop() {
            self.tick()?;
            if !visited.insert((
                pattern.allocation_identity(),
                target.allocation_identity(),
                root,
            )) {
                continue;
            }
            retained.push((pattern.clone(), target.clone()));
            let mut pattern = pattern;
            while let ExprNode::LetE {
                value,
                non_dep: false,
                ..
            } = pattern.node()
            {
                if !super::super::matching::is_ascription(&pattern) {
                    break;
                }
                self.tick()?;
                pattern = value.clone();
            }
            if simp_key_noindex(&pattern) {
                continue;
            }
            let pattern = self.simp_index_head(&pattern, global_config, root, &table)?;
            let target = self.simp_index_head(&target, target_config, root, &table)?;
            let (pattern_head, pattern_args) = simp_key_spine(&pattern);
            let (target_head, target_args) = simp_key_spine(&target);
            if !root
                && simp_key_numeral(&pattern).is_none()
                && let ExprNode::Const { name, .. } = pattern_head.node()
                && simp_key_is_numeral_or_offset(name, &pattern_args)
            {
                continue;
            }
            let retained_redex = match target_head.node() {
                ExprNode::Lam { .. } => !target_config.beta && !target_args.is_empty(),
                ExprNode::LetE { non_dep, .. } => {
                    !target_config.zeta || (*non_dep && !target_config.zeta_have)
                }
                _ => false,
            };
            if retained_redex
                && matches!(
                    pattern_head.node(),
                    ExprNode::Const { .. }
                        | ExprNode::Lit { .. }
                        | ExprNode::FVar { .. }
                        | ExprNode::Proj { .. }
                        | ExprNode::ForallE { .. }
                )
            {
                // The shared visibility cache only recognizes syntactically
                // evident proofs. The tree also ignores proof arguments whose
                // proposition becomes apparent through ordinary conversion.
                if self.simp_index_definitely_not_proof(&pattern)? {
                    return Ok(false);
                }
                continue;
            }
            match (pattern_head.node(), target_head.node()) {
                (ExprNode::Const { name, .. }, ExprNode::Const { name: other, .. })
                    if name == other && pattern_args.len() == target_args.len() =>
                {
                    let visible = simp_key_argument_visibility(&self.txn.env, name, &pattern_args);
                    for ((pattern, target), visible) in
                        pattern_args.into_iter().zip(target_args).zip(visible)
                    {
                        self.tick()?;
                        if visible {
                            pending.push((pattern.clone(), target.clone(), false));
                        }
                    }
                }
                (
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr,
                    },
                    ExprNode::Proj {
                        struct_name: other_structure,
                        idx: other_index,
                        expr: other,
                    },
                ) if struct_name == other_structure
                    && idx == other_index
                    && pattern_args.len() == target_args.len() =>
                {
                    // The pin indexes a projection's receiver, except that a
                    // class receiver is an instance and carries no_index.
                    if !self.instance_registry()?.is_class(struct_name) {
                        pending.push((expr.clone(), other.clone(), false));
                    }
                    let visible = self.simp_index_projection_arguments(
                        pattern_head,
                        &pattern_args,
                        global_config,
                    )?;
                    for ((pattern, target), visible) in
                        pattern_args.into_iter().zip(target_args).zip(visible)
                    {
                        self.tick()?;
                        if visible {
                            pending.push((pattern.clone(), target.clone(), false));
                        }
                    }
                }
                (
                    ExprNode::ForallE { binder_type, .. },
                    ExprNode::ForallE {
                        binder_type: other, ..
                    },
                ) if pattern_args.is_empty() && target_args.is_empty() => {
                    // The discrimination tree's arrow key indexes only its domain.
                    pending.push((binder_type.clone(), other.clone(), false));
                }
                _ => {}
            }
        }
        Ok(true)
    }

    /// Keep the pin's root "bad key" boundary: unfolding a constant to a lambda
    /// or retained let must keep the constant key, unlike reduction of an argument.
    fn simp_index_head(
        &mut self,
        expression: &Expr,
        config: SimpReductionConfig,
        root: bool,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<Expr, NatDefinitionElabError> {
        let previous = self.simp_active_reductions.replace(config);
        let result = (|| {
            if !root {
                return self.reduce_source_head(
                    expression,
                    UnificationTransparency::Abbreviations,
                    false,
                );
            }
            let mut term = expression.clone();
            loop {
                self.tick()?;
                term = self.reduce_source_head(&term, UnificationTransparency::None, false)?;
                let (head, _) = simp_key_spine(&term);
                let ExprNode::Const { name, .. } = head.node() else {
                    return Ok(term);
                };
                let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned() else {
                    return Ok(term);
                };
                // The broad cache keeps named projections opaque. The actual
                // discrimination-tree reduction unfolds reducible projections,
                // dropping their explicit type parameters from the key.
                let unfolds = table
                    .get(name)
                    .map_or(definition.hints == ReducibilityHints::Abbrev, |status| {
                        status == crate::reducibility::Reducibility::Reducible
                    });
                if !unfolds {
                    return Ok(term);
                }
                let next = self.unfold_selected_definition(&term, &definition)?;
                if self.rewrite_same(&next, &term)? {
                    return Ok(term);
                }
                let mut head = &next;
                while let ExprNode::App { f, .. } = head.node() {
                    self.tick()?;
                    head = f;
                }
                if !matches!(
                    head.node(),
                    ExprNode::Const { .. }
                        | ExprNode::Lit { .. }
                        | ExprNode::FVar { .. }
                        | ExprNode::Proj { .. }
                        | ExprNode::ForallE { .. }
                ) {
                    return Ok(term);
                }
                term = next;
            }
        })();
        self.simp_active_reductions = previous;
        result
    }

    fn simp_index_definitely_not_proof(
        &mut self,
        expression: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let saved = self.simp_reductions.take();
        let active = self.simp_active_reductions.take();
        let result = (|| {
            let Some(type_) = self.known_type(expression)? else {
                return Ok(false);
            };
            let Some(sort) = self.known_type(&type_)? else {
                return Ok(false);
            };
            let sort = self.whnf(&sort)?;
            // An unresolved universe may still be Prop. Reject only when its
            // nonzero universe establishes that this argument is not a proof.
            Ok(matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero()))
        })();
        self.simp_reductions = saved;
        self.simp_active_reductions = active;
        result
    }

    /// A function-valued projection has its own telescope after its receiver.
    /// Read that instantiated type, preserving the tree's argument visibility;
    /// an unknown signature or proof status leaves the candidate open.
    fn simp_index_projection_arguments(
        &mut self,
        head: &Expr,
        arguments: &[&Expr],
        config: SimpReductionConfig,
    ) -> Result<Vec<bool>, NatDefinitionElabError> {
        if arguments.is_empty() {
            return Ok(Vec::new());
        }
        let saved = self.simp_reductions.take();
        let active = self.simp_active_reductions.replace(config);
        let result = (|| {
            let Some(mut type_) = self.known_type(head)? else {
                return Ok(Vec::new());
            };
            let mut visible = Vec::new();
            for argument in arguments {
                self.tick()?;
                type_ =
                    self.reduce_source_head(&type_, UnificationTransparency::Abbreviations, false)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = type_.node()
                else {
                    break;
                };
                let keyed = match binder_info {
                    BinderInfo::InstImplicit => false,
                    BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                        let domain = self.reduce_source_head(
                            binder_type,
                            UnificationTransparency::Abbreviations,
                            false,
                        )?;
                        matches!(domain.node(), ExprNode::Sort { .. })
                    }
                    BinderInfo::Default => self.simp_index_definitely_not_proof(argument)?,
                };
                visible.push(keyed);
                type_ = self.substitute(body, argument)?;
            }
            Ok(visible)
        })();
        self.simp_reductions = saved;
        self.simp_active_reductions = active;
        result
    }

    pub(super) fn simp_global_index_proves(
        &mut self,
        statement: &Expr,
        target: &Expr,
        reverse: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        // The shortcut closes an entire statement, but the tree indexes only
        // the oriented rewrite side. In particular, an unindexed RHS redex
        // must not exclude an otherwise retrievable theorem.
        self.simp_global_index_admits(
            indexed_statement_side(statement, reverse),
            indexed_statement_side(target, reverse),
        )
    }
}

fn indexed_statement_side(statement: &Expr, reverse: bool) -> &Expr {
    let (head, args) = simp_key_spine(statement);
    match head.node() {
        ExprNode::Const { name, .. }
            if *name == Name::from_components(["Eq"]) && args.len() == 3 =>
        {
            args[if reverse { 2 } else { 1 }]
        }
        ExprNode::Const { name, .. }
            if *name == Name::from_components(["Iff"]) && args.len() == 2 =>
        {
            args[usize::from(reverse)]
        }
        _ => statement,
    }
}
