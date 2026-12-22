//! Inline `match` declared-matcher elaboration.
//!
//! Elaborates eligible written `Term.match` expressions (inside theorem/example/def types and
//! terms) into declared `owner.match_<n>` definitions via [`Context::build_inline_matcher`],
//! admitting each new matcher in-flight into `self.txn.env` so tactics (`split`, `simp`, `rw`)
//! in the same declaration immediately observe and reduce it, while forwarding it to the outer
//! engine for full dual-checker admission.
use super::*;
use crate::source::equation_theorems::capture::{
    self, PatternBuilder, WrittenAlternative, WrittenDiscriminant, mentions,
};

impl Context {
    /// Whether `patterns.rs::lower_pattern_matrices` should leave `node` as an uncompiled
    /// `Term.match` so [`Self::try_elaborate_inline_matcher`] can elaborate it into a declared
    /// `owner.match_<n>` matcher (falling back to `compile_deferred_pattern_matrix` if refused).
    pub(in crate::source) fn should_defer_for_inline_matcher(
        &self,
        node: &Syntax,
        original: &Syntax,
    ) -> bool {
        self.allow_auxiliary_declarations
            && self.allow_inline_matchers
            && self.recursion.is_none()
            && self.declaration_header_probe.is_none()
            && !self.private_definition_body
            && !self.private_instance_body
            && !self.private_auxiliary_declarations
            && self.root_def_match_syntax != Some(std::ptr::from_ref(original).addr())
            && self.txn.env.contains(&name("Unit"))
            && self.txn.env.contains(&name("Unit.unit"))
            && capture::match_parts_with_eqs(node).is_some()
    }

    /// Attempt to elaborate a written `Term.match` expression as an application of a declared
    /// `owner.match_<n>` matcher. Returns `Ok(None)` without mutating `self` when the match is
    /// outside the declared-matcher fragment (so ordinary `matching.rs` runs untouched).
    pub(in crate::source) fn try_elaborate_inline_matcher(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
        finish: bool,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations
            || !self.allow_inline_matchers
            || self.recursion.is_some()
            || self.declaration_header_probe.is_some()
            || self.private_definition_body
            || self.private_instance_body
            || self.private_auxiliary_declarations
        {
            return Ok(None);
        }
        if self.root_def_match_syntax == Some(std::ptr::from_ref(syntax).addr()) {
            return Ok(None);
        }
        if !self.txn.env.contains(&name("Unit")) || !self.txn.env.contains(&name("Unit.unit")) {
            return Ok(None);
        }
        let Some((discr_syntaxes, alt_syntaxes)) = capture::match_parts_with_eqs(syntax) else {
            return Ok(None);
        };
        let owner_name = if self.inline_matcher_as_auxiliary {
            self.aux_names
                .as_ref()
                .map(|names| names.prefix().clone())
                .unwrap_or_else(|| Name::from_components(["_example"]))
        } else if let Some(decl_name) = self
            .local_function_lifting
            .parent
            .as_ref()
            .or(self.diagnostic_declaration.as_ref())
        {
            if decl_name.to_display_string().starts_with("_fln") {
                return Ok(None);
            }
            decl_name.clone()
        } else {
            return Ok(None);
        };

        let checkpoint = self.clone();
        // The pin elaborates the atomic discriminants of a match as written once more, before
        // the match itself (`deprecated.rs`).
        if let Syntax::Node { args, .. } = syntax
            && let [
                Syntax::Atom { info, .. },
                _,
                _,
                _,
                _,
                Syntax::Node { args: rows, .. },
            ] = args.as_slice()
            && matches!(info, fln_syntax::source::SourceInfo::Original { .. })
            && !(discr_syntaxes.len() == 1
                && matches!(rows.as_slice(), [Syntax::Node { args, .. }]
                    if self.simple_match(args)))
        {
            for discriminant in &discr_syntaxes {
                self.recheck_identifiers(std::slice::from_ref(discriminant.term))?;
            }
        }
        match self.try_elaborate_inline_matcher_in(
            &owner_name,
            &discr_syntaxes,
            &alt_syntaxes,
            expected,
            finish,
        ) {
            Ok(Some(typed)) => Ok(Some(typed)),
            Ok(None) => {
                *self = checkpoint;
                Ok(None)
            }
            Err(err) if crate::source::equation_theorems::macro_replay::capture_stopped(&err) => {
                Err(err)
            }
            Err(_) => {
                *self = checkpoint;
                Ok(None)
            }
        }
    }

    fn try_elaborate_inline_matcher_in(
        &mut self,
        owner_name: &Name,
        discr_syntaxes: &[WrittenDiscriminant<'_>],
        alt_syntaxes: &[WrittenAlternative<'_>],
        expected: Option<&Expr>,
        finish: bool,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let locals: Vec<FVarId> = self
            .txn
            .lctx
            .decls()
            .iter()
            .filter(|decl| !decl.is_let())
            .map(|decl| decl.id.clone())
            .collect();
        let expected_inst = expected.map(|e| self.instantiate(e)).transpose()?;

        // First pass: elaborate every discriminant expression and its type.
        let mut raw_discrs = Vec::with_capacity(discr_syntaxes.len());
        let mut candidate_params: Vec<Option<(usize, FVarId)>> =
            Vec::with_capacity(discr_syntaxes.len());
        let mut seen_positions = Vec::new();
        for (col, discr) in discr_syntaxes.iter().enumerate() {
            self.tick()?;
            let typed = self.term(discr.term, None)?;
            self.resolve_instances(false)?;
            self.flush(false)?;
            let discr_value = self.instantiate(&typed.value)?;
            let mut discr_type = self.instantiate(&typed.type_)?;
            if discr_type.has_expr_mvar() {
                self.infer_inline_column_family(alt_syntaxes, col, &discr_type)?;
                discr_type = self.instantiate(&discr_type)?;
            }
            if discr_type.has_expr_mvar() {
                return Ok(None);
            }
            let candidate = if let ExprNode::FVar { id } = discr_value.node()
                && let Some(pos) = locals.iter().position(|local_id| local_id == id)
                && !seen_positions.contains(&pos)
            {
                seen_positions.push(pos);
                Some((pos, id.clone()))
            } else {
                None
            };
            raw_discrs.push((discr_value, discr_type, discr.h_name.clone()));
            candidate_params.push(candidate);
        }

        // Second pass (right-to-left): generalize a local FVar discriminant as a matcher
        // parameter when every other local mentioning it is a *later* discriminant that is
        // itself generalized (so the matcher's dependent motive abstracts them in telescope
        // order, e.g. `fun | A, value => value` where `value : A`).
        let mut param_positions: Vec<Option<usize>> = vec![None; raw_discrs.len()];
        let mut promoted_later_ids: Vec<FVarId> = Vec::new();
        for col in (0..raw_discrs.len()).rev() {
            let Some((pos, ref id)) = candidate_params[col] else {
                continue;
            };
            let external_dep = self.txn.lctx.decls().iter().any(|decl| {
                decl.id != *id
                    && !promoted_later_ids.contains(&decl.id)
                    && (mentions(&decl.type_, id)
                        || decl.value.as_ref().is_some_and(|v| mentions(v, id)))
            });
            let earlier_discr_mentions = raw_discrs[..col]
                .iter()
                .any(|(val, ty, _)| mentions(val, id) || mentions(ty, id));
            let unpromoted_later_discr_mentions =
                raw_discrs[col + 1..]
                    .iter()
                    .enumerate()
                    .any(|(offset, (val, ty, _))| {
                        let later_col = col + 1 + offset;
                        param_positions[later_col].is_none()
                            && (mentions(val, id) || mentions(ty, id))
                    });
            // A dependent local must become an extra discriminant, even
            // for a constant result type. Let ordinary matching generalize
            // that telescope instead of capturing the local as a parameter.
            if external_dep {
                return Ok(None);
            }
            if earlier_discr_mentions || unpromoted_later_discr_mentions {
                if expected_inst.as_ref().is_some_and(|e| mentions(e, id)) {
                    return Ok(None);
                }
            } else {
                param_positions[col] = Some(pos);
                promoted_later_ids.push(id.clone());
            }
        }

        let mut discriminants = Vec::with_capacity(raw_discrs.len());
        let mut motive_names = Vec::with_capacity(raw_discrs.len());
        for (col, (discr_value, discr_type, h_name)) in raw_discrs.into_iter().enumerate() {
            let parameter = param_positions[col];
            let mut m_name = Name::from_components(["x"]);
            if let Some((_, ref id)) = candidate_params[col]
                && parameter.is_some()
                && let Some(local) = self.txn.lctx.find(id)
            {
                let erased = local.user_name.erase_macro_scopes();
                let text = erased.to_display_string();
                if !erased.is_anonymous()
                    && erased.parent().is_anonymous()
                    && !matches!(erased.leaf_view(), LeafView::Num(_))
                    && !text.starts_with("_fln")
                {
                    m_name = erased;
                }
            }
            if h_name.is_some() && parameter.is_none() {
                return Ok(None);
            }
            discriminants.push(Discriminant {
                value: discr_value,
                type_: discr_type,
                parameter,
                binder_info: BinderInfo::Default,
                is_index: false,
                h_name,
            });
            motive_names.push(m_name);
        }

        let mut known_result = expected_inst
            .as_ref()
            .filter(|e| !e.has_expr_mvar())
            .cloned();
        let wildcard = Name::from_components(["x"]);
        let opened = self.txn.lctx.len();
        let mut arms = Vec::with_capacity(alt_syntaxes.len());

        for (pat_syntaxes, rhs_syntax) in alt_syntaxes {
            self.tick()?;
            if pat_syntaxes.len() != discriminants.len() {
                self.txn.lctx.truncate(opened);
                return Ok(None);
            }
            let mut builder = PatternBuilder::default();
            let mut elaborated_pats = Vec::with_capacity(pat_syntaxes.len());
            // The patterns as the alternative's own type reads them: the pin instantiates the
            // match type with the terms it elaborated (`elabPatterns`, vendored
            // `Lean/Elab/Match.lean`), so `k + 1` stays a sum there, not `Nat.succ k`.
            let mut written_pats = Vec::with_capacity(pat_syntaxes.len());
            for (col, pat_syntax) in pat_syntaxes.iter().enumerate() {
                let mut col_expected = self.instantiate(&discriminants[col].type_)?;
                for (earlier, pat) in elaborated_pats.iter().enumerate() {
                    if let Some(pos) = discriminants[earlier].parameter {
                        col_expected = replace(&col_expected, &locals[pos], pat)?;
                    }
                }
                let offsets = builder.offsets.len();
                let Some(pat) =
                    self.capture_pattern(&mut builder, pat_syntax, &col_expected, &wildcard)?
                else {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                };
                let mut written = pat.clone();
                for (value, sum) in builder.offsets[offsets..].iter().rev() {
                    written = self.replace_exact_expr(&written, value, sum)?;
                }
                written_pats.push(written);
                elaborated_pats.push(pat);
            }
            // A single constructor column needs the family's tagged casesOn
            // in compile_constructors. Check before visiting its RHS. In a
            // declaration-only environment, failing after the visit would
            // re-elaborate every nested arm twice per enclosing match.
            if arms.is_empty()
                && let [pat] = elaborated_pats.as_slice()
                && discriminants[0].h_name.is_none()
            {
                let mut head = pat;
                while let ExprNode::App { f, .. } = head.node() {
                    head = f;
                }
                if let ExprNode::Const { name, .. } = head.node()
                    && let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(name)
                    && matches!(self.txn.env.find(&ctor.induct), Some(ConstantInfo::Induct(ind)) if ind.num_indices == 0)
                    && !self.is_auxiliary_recursor(&Name::str(ctor.induct.clone(), "casesOn"))?
                {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                }
            }
            let mut h_fields: Vec<Option<FVarId>> = vec![None; discriminants.len()];
            for (col, (discr, pat)) in discriminants.iter().zip(&elaborated_pats).enumerate() {
                let Some(h_name) = &discr.h_name else {
                    continue;
                };
                let Some(pos) = discr.parameter else {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                };
                if !self.txn.env.contains(&Name::from_components(["Eq"])) {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                }
                let Some(u) = self.sort_level_of_type(&discr.type_)? else {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                };
                let eq_ty = Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::const_(Name::from_components(["Eq"]), vec![u]),
                            discr.type_.clone(),
                        ),
                        Expr::fvar(locals[pos].clone()),
                    ),
                    pat.clone(),
                );
                let h_id = FVarId(self.fresh_name()?);
                let anonymous = h_name.is_anonymous();
                let field_name = if anonymous {
                    Name::from_components(["h"])
                } else {
                    h_name.clone()
                };
                let lctx_name = if anonymous {
                    self.fresh_inaccessible(&field_name)?
                } else {
                    h_name.clone()
                };
                self.txn
                    .lctx
                    .add_param(h_id.clone(), lctx_name, eq_ty, BinderInfo::Default);
                builder.fields.push((h_id.clone(), field_name));
                h_fields[col] = Some(h_id);
            }
            // Bind `x@p` / `x@h:p` aliases for RHS elaboration, then inline them back.
            let mut lets = Vec::new();
            for (alias, value, eq_name) in &builder.named {
                let id = FVarId(self.fresh_name()?);
                let Some(type_) = self.known_type(value)? else {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                };
                self.txn
                    .lctx
                    .add_let(id.clone(), alias.clone(), type_.clone(), value.clone());
                lets.push((id.clone(), value.clone()));
                if let Some(eq_name) = eq_name
                    && let Ok(level) = self.sort_level_of(&type_)
                {
                    let eq_ty = Expr::app(
                        Expr::app(
                            Expr::app(
                                Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]),
                                type_.clone(),
                            ),
                            Expr::fvar(id),
                        ),
                        value.clone(),
                    );
                    let eq_refl = Expr::app(
                        Expr::app(
                            Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                            type_,
                        ),
                        value.clone(),
                    );
                    let eq_id = FVarId(self.fresh_name()?);
                    self.txn
                        .lctx
                        .add_let(eq_id.clone(), eq_name.clone(), eq_ty, eq_refl.clone());
                    lets.push((eq_id, eq_refl));
                }
            }
            let arm_expected = match &known_result {
                Some(res) => {
                    let mut exp = self.instantiate(res)?;
                    for (col, pat) in written_pats.iter().enumerate() {
                        if let Some(pos) = discriminants[col].parameter {
                            exp = replace(&exp, &locals[pos], pat)?;
                        }
                    }
                    Some(exp)
                }
                None => None,
            };
            let tactic_start = self.postponed_tactics.len();
            let term = self.term(rhs_syntax, arm_expected.clone())?;
            let term = self.finish_term(term, arm_expected.as_ref())?;
            if self.resume_postponed_tactics_from(tactic_start, false)? {
                self.resolve_instances_with_defaults()?;
                self.flush(false)?;
            }
            if self.resume_postponed_tactics_from(tactic_start, true)? {
                self.resolve_instances_with_defaults()?;
                self.flush(false)?;
            }
            if known_result.is_none() {
                let inferred = self.instantiate(&term.type_)?;
                let escapes = builder.fields.iter().any(|(id, _)| mentions(&inferred, id))
                    || lets.iter().any(|(id, _)| mentions(&inferred, id));
                if escapes {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                }
                if let Some(exp) = expected {
                    self.constrain_type(exp, &inferred)?;
                    self.flush(false)?;
                }
                known_result = Some(self.instantiate(&inferred)?);
            }
            let mut rhs = self.instantiate(&term.value)?;
            for (id, value) in lets.iter().rev() {
                rhs = replace(&rhs, id, value)?;
            }
            let mut patterns = Vec::with_capacity(elaborated_pats.len());
            for pat in elaborated_pats {
                let pat = self.instantiate(&pat)?;
                if pat.has_expr_mvar() {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                }
                patterns.push(pat);
            }
            let mut fields = Vec::with_capacity(builder.fields.len());
            for (field_id, field_name) in &builder.fields {
                let Some(mut local) = self.txn.lctx.find(field_id).cloned() else {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                };
                local.type_ = self.instantiate(&local.type_)?;
                if local.type_.has_expr_mvar() {
                    self.txn.lctx.truncate(opened);
                    return Ok(None);
                }
                local.user_name = field_name.clone();
                fields.push(local);
            }
            self.txn.lctx.truncate(opened);
            arms.push(Arm {
                fields,
                patterns,
                single_ident: matches!(pat_syntaxes.as_slice(), [Syntax::Ident { .. }]),
                rhs,
                h_fields,
            });
        }

        let Some(result_type) = known_result else {
            return Ok(None);
        };
        self.resolve_instances(false)?;
        self.flush(false)?;
        let result_type = self.instantiate(&result_type)?;
        for discr in &mut discriminants {
            discr.value = self.instantiate(&discr.value)?;
            discr.type_ = self.instantiate(&discr.type_)?;
        }
        for arm in &mut arms {
            for pat in &mut arm.patterns {
                *pat = self.instantiate(pat)?;
            }
            for field in &mut arm.fields {
                field.type_ = self.instantiate(&field.type_)?;
            }
            arm.rhs = self.instantiate(&arm.rhs)?;
        }

        let Some((matcher, application)) = self.build_inline_matcher(
            owner_name,
            &locals,
            &discriminants,
            &motive_names,
            &result_type,
            &arms,
        )?
        else {
            return Ok(None);
        };
        self.expose_inline_matcher(matcher)?;
        let typed = Typed {
            value: application,
            type_: result_type,
        };
        Ok(Some(if finish {
            self.finish_term(typed, expected)?
        } else {
            typed
        }))
    }

    fn expose_inline_matcher(&mut self, matcher: Matcher) -> Result<(), NatDefinitionElabError> {
        if let Some(decl) = &matcher.declaration {
            let mut next = self.txn.env.clone();
            for sparse in &matcher.sparse_cases {
                next = self.admit_auxiliary_into_env(&next, Declaration::Defn(sparse.clone()))?;
                next = crate::reducibility::register(
                    &next,
                    &sparse.base.name,
                    crate::reducibility::Reducibility::Reducible,
                )
                .map_err(|e| {
                    NatDefinitionElabError::Inference(SourceInferenceError::Unification(Box::new(
                        crate::constraint::unify::UnificationError::Reducibility(e),
                    )))
                })?;
                next = crate::eliminator_tags::register_module(
                    &next,
                    crate::eliminator_tags::TagKind::SparseCasesOn,
                    std::slice::from_ref(&sparse.base.name),
                )
                .map_err(|e| {
                    NatDefinitionElabError::Inference(match e {
                        crate::eliminator_tags::EliminatorTagError::Limit => {
                            SourceInferenceError::ResourceLimit
                        }
                        other => SourceInferenceError::EliminatorTags(other),
                    })
                })?;
            }
            next = self.admit_auxiliary_into_env(&next, Declaration::Defn(decl.clone()))?;
            let status = if decl.base.name.to_display_string().starts_with("_private") {
                crate::reducibility::Reducibility::Semireducible
            } else {
                crate::reducibility::Reducibility::InstanceReducible
            };
            next = crate::reducibility::register(&next, &decl.base.name, status).map_err(|e| {
                NatDefinitionElabError::Inference(SourceInferenceError::Unification(Box::new(
                    crate::constraint::unify::UnificationError::Reducibility(e),
                )))
            })?;
            next = journal::push(&next, &matcher.info)?;
            self.txn.env = next;
            if self.inline_matcher_as_auxiliary {
                for sparse in &matcher.sparse_cases {
                    self.auxiliary_declarations
                        .push(Declaration::Defn(sparse.clone()));
                }
                self.auxiliary_declarations
                    .push(Declaration::Defn(decl.clone()));
            } else {
                let state = self
                    .matcher_state
                    .get_or_insert_with(|| Box::new(MatcherState::default()));
                state.matchers.push(matcher);
            }
        }
        Ok(())
    }

    /// Infer an unassigned discriminant type metavariable (e.g. an auto-bound implicit `b` in
    /// `match b with | true => A | false => B`) from the column's constructor/literal patterns.
    fn infer_inline_column_family(
        &mut self,
        alt_syntaxes: &[WrittenAlternative<'_>],
        column: usize,
        discriminant_type: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let type_ = self.whnf(discriminant_type)?;
        let (head, _) = spine(&type_);
        let ExprNode::MVar { id } = head.node() else {
            return Ok(());
        };
        let Some(declaration) = self.txn.mvars.get_decl(id).cloned() else {
            return Ok(());
        };
        for (patterns, _) in alt_syntaxes {
            let Some(mut pat) = patterns.get(column).copied() else {
                continue;
            };
            while let Syntax::Node { kind, args, .. } = pat
                && kind == &parser_kind(&["Term", "paren"])
                && args.len() == 3
            {
                pat = &args[1];
            }
            if pat.kind() == Some(&Name::from_components(["num"]))
                || pat.kind() == Some(&Name::from_components(["term_+_"]))
                || pat.kind() == Some(&parser_kind(&["Term", "flnOffsetSucc"]))
                || pat.kind() == Some(&parser_kind(&["Term", "flnLitZero"]))
                || pat.kind() == Some(&parser_kind(&["Term", "flnIntLitZero"]))
            {
                self.constrain_type(discriminant_type, &nat_type())?;
                self.flush(false)?;
                return Ok(());
            }
            if pat.kind() == Some(&parser_kind(&["Term", "flnIntNatCast"]))
                || pat.kind() == Some(&parser_kind(&["Term", "flnIntNegNatCast"]))
            {
                let int_name = Name::from_components(["Int"]);
                if let Some(ConstantInfo::Induct(_)) = self.txn.env.find(&int_name) {
                    self.constrain_type(discriminant_type, &Expr::const_(int_name, Vec::new()))?;
                    self.flush(false)?;
                    return Ok(());
                }
            }
            let ctor_head = match pat {
                Syntax::Node { kind, args, .. }
                    if kind == &parser_kind(&["Term", "app"]) && args.len() == 2 =>
                {
                    &args[0]
                }
                other => other,
            };
            let Syntax::Ident { .. } = ctor_head else {
                continue;
            };
            let (Some(resolved), explicit_target) =
                self.resolve_unambiguous_identifier_name(ctor_head)?
            else {
                continue;
            };
            if !explicit_target && self.txn.lctx.find_by_user_name(&resolved).is_some() {
                continue;
            }
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&resolved) else {
                continue;
            };
            let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&constructor.induct) else {
                continue;
            };
            if constructor.is_unsafe
                || family.is_unsafe
                || family.num_indices != 0
                || family.all.len() != 1
                || !family.ctors.contains(&resolved)
            {
                return Ok(());
            }
            let family_name = family.base.name.clone();
            let num_params = family.num_params;
            let mut application = self.constant(&family_name)?;
            for _ in 0..num_params {
                self.tick()?;
                let app_ty = self.whnf(&application.type_)?;
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = app_ty.node()
                else {
                    return Ok(());
                };
                let saved = std::mem::replace(&mut self.txn.lctx, declaration.lctx.clone());
                let param = self.hole(binder_type.clone());
                self.txn.lctx = saved;
                let param = param?;
                application.value = Expr::app(application.value, param.clone());
                application.type_ = self.substitute(body, &param)?;
            }
            self.sort_level(&application)?;
            self.constrain_type(discriminant_type, &application.value)?;
            self.flush(false)?;
            return Ok(());
        }
        Ok(())
    }
}
