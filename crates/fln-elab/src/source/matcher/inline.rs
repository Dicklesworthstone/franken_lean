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
    /// Whether a written `match` may become a declared matcher here.
    fn declares_inline_matchers(&self) -> bool {
        self.allow_auxiliary_declarations
            && self.allow_inline_matchers
            && self.recursion.is_none()
            && self.declaration_header_probe.is_none()
            && !self.private_definition_body
            && !self.private_instance_body
            && !self.private_auxiliary_declarations
            && self.txn.env.contains(&name("Unit"))
            && self.txn.env.contains(&name("Unit.unit"))
    }

    /// Whether the value of a `let` without a type is a `match` on a local that another local
    /// depends on. The pin's `match` waits for its type (`waitExpectedTypeAndDiscrs`, vendored
    /// Lean/Elab/Match.lean:1253), which the `let`'s body may fix, and only then generalizes over
    /// the other local. The calls of a well-founded recursion are collected in the order of
    /// elaboration, so there it does not wait.
    pub(in crate::source) fn let_match_waits(
        &mut self,
        value: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        if !self.declares_inline_matchers() || self.well_founded_continuation().is_some() {
            return Ok(false);
        }
        let Some((discriminants, _)) = capture::match_parts_with_eqs(value) else {
            return Ok(false);
        };
        for discriminant in discriminants {
            let Syntax::Ident { val, .. } = discriminant.term else {
                continue;
            };
            let Some(id) = self
                .txn
                .lctx
                .find_by_user_name(val)
                .map(|local| local.id.clone())
            else {
                continue;
            };
            for local in self.txn.lctx.clone().decls() {
                if !local.is_let() && self.elimination_reads(&local.type_)?.contains(&id) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether `patterns.rs::lower_pattern_matrices` should leave `node` as an uncompiled
    /// `Term.match` so [`Self::try_elaborate_inline_matcher`] can elaborate it into a declared
    /// `owner.match_<n>` matcher (falling back to `compile_deferred_pattern_matrix` if refused).
    pub(in crate::source) fn should_defer_for_inline_matcher(
        &self,
        node: &Syntax,
        original: &Syntax,
    ) -> bool {
        self.declares_inline_matchers()
            && self.root_def_match_syntax != Some(std::ptr::from_ref(original).addr())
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
        if !self.declares_inline_matchers()
            || self.root_def_match_syntax == Some(std::ptr::from_ref(syntax).addr())
        {
            return Ok(None);
        }
        let Some((discr_syntaxes, alt_syntaxes)) = capture::match_parts_with_eqs(syntax) else {
            return Ok(None);
        };
        let generalizes = !matches!(syntax, Syntax::Node { args, .. }
            if args.get(1).is_some_and(crate::source::matching::is_do_match));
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
            generalizes,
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
        generalizes: bool,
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
            if discr_type.has_expr_mvar()
                && discr.term.kind() == Some(&Name::from_components(["num"]))
            {
                // `match b, 3 with …`: no pattern says more about the numeral than its default.
                self.resolve_collection_defaults(&discr_type)?;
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
        let expected_inst = expected.map(|e| self.instantiate(e)).transpose()?;
        let written = raw_discrs.len();
        let mut dependents = self.locals_to_generalize(&raw_discrs)?;
        // What a recursive definition calls itself through is a local as well, and only the
        // regular path refines it in every arm: the proof that `k < k + 2` needs the arm's
        // pattern.
        let calls = self.well_founded_continuation().map(|local| local.id);
        if dependents
            .iter()
            .any(|local| Some(&local.id) == calls.as_ref() || !self.enclosing_recursions.is_empty())
        {
            return Ok(None);
        }
        if !generalizes {
            dependents.clear();
        }
        if !dependents.is_empty() {
            // `expandSimpleMatch`: `match x with | y => e` is a `let`, and generalizes nothing.
            if let ([_], [(patterns, _)]) = (discr_syntaxes, alt_syntaxes)
                && let [pattern @ Syntax::Ident { .. }] = patterns.as_slice()
                && self.is_simple_var_or_hole_pattern(pattern, &raw_discrs[0].1)?
            {
                return Ok(None);
            }
            // Generalized over a local, an open type becomes a hole applied to that local, which
            // no longer has the type the hole takes. So the pin's check of the generalized type
            // fails, and `generalize` leaves the match as written.
            if self.is_open_over(expected_inst.as_ref(), &dependents) {
                dependents.clear();
            }
        }

        // Second pass (right-to-left): generalize a local FVar discriminant as a matcher
        // parameter unless a discriminant that stays a term mentions it (so the matcher's
        // dependent motive abstracts them in telescope order, e.g. `fun | A, value => value`
        // where `value : A`).
        let mut param_positions: Vec<Option<usize>> = vec![None; raw_discrs.len()];
        for col in (0..raw_discrs.len()).rev() {
            let Some((pos, ref id)) = candidate_params[col] else {
                continue;
            };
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
            if earlier_discr_mentions || unpromoted_later_discr_mentions {
                if expected_inst.as_ref().is_some_and(|e| mentions(e, id))
                    || dependents.iter().any(|local| mentions(&local.type_, id))
                {
                    return Ok(None);
                }
            } else {
                param_positions[col] = Some(pos);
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
        for local in &dependents {
            let Some(position) = locals.iter().position(|id| id == &local.id) else {
                return Ok(None);
            };
            discriminants.push(Discriminant {
                value: Expr::fvar(local.id.clone()),
                type_: self.instantiate(&local.type_)?,
                parameter: Some(position),
                binder_info: local.binder_info,
                is_index: false,
                h_name: None,
            });
            motive_names.push(local.user_name.clone());
        }
        if !dependents.is_empty()
            && !self.generalized_type_is_correct(&discriminants, &locals, expected_inst.as_ref())?
        {
            dependents.clear();
            discriminants.truncate(written);
            motive_names.truncate(written);
        }
        let cleared: Vec<FVarId> = dependents.iter().map(|local| local.id.clone()).collect();
        let outer = (!cleared.is_empty()).then(|| self.txn.lctx.clone());

        let mut known_result = expected_inst
            .as_ref()
            .filter(|e| !e.has_expr_mvar())
            .cloned();
        let wildcard = Name::from_components(["x"]);
        let opened = self.txn.lctx.len();
        let mut arms = Vec::with_capacity(alt_syntaxes.len());

        for (pat_syntaxes, rhs_syntax) in alt_syntaxes {
            self.tick()?;
            if pat_syntaxes.len() != written {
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
            for (col, local) in (written..).zip(&dependents) {
                let mut refined = discriminants[col].type_.clone();
                for (earlier, pattern) in written_pats.iter().enumerate() {
                    if let Some(position) = discriminants[earlier].parameter {
                        refined = replace(&refined, &locals[position], pattern)?;
                    }
                }
                // A pattern variable of the same name, and a later such local, shadow it.
                let name = &local.user_name;
                let shadowed =
                    builder.fields.iter().any(|(id, _)| {
                        self.txn
                            .lctx
                            .find(id)
                            .is_some_and(|field| &field.user_name == name)
                    }) || builder.named.iter().any(|(alias, _, equation)| {
                        alias == name || equation.as_ref() == Some(name)
                    }) || dependents[col - written + 1..]
                        .iter()
                        .any(|later| &later.user_name == name);
                let shown = if shadowed {
                    self.fresh_inaccessible(name)?
                } else {
                    name.clone()
                };
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), shown, refined, local.binder_info);
                builder.fields.push((id.clone(), name.clone()));
                written_pats.push(Expr::fvar(id.clone()));
                elaborated_pats.push(Expr::fvar(id));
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
            self.clear_generalized(&cleared, arm_expected.as_ref())?;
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
            match &outer {
                Some(outer) => self.txn.lctx = outer.clone(),
                None => self.txn.lctx.truncate(opened),
            }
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

    /// The locals `generalize` (vendored `Lean/Elab/Match.lean`) makes further discriminants:
    /// those whose type depends on a discriminant, or on another such local, in context order
    /// (`getFVarsToGeneralize`, `Lean/Meta/GeneralizeVars.lean`). Instances, `let`s, and what a
    /// discriminant itself depends on are left alone.
    fn locals_to_generalize(
        &mut self,
        discriminants: &[(Expr, Expr, Option<Name>)],
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        let mut depended: HashSet<FVarId> = HashSet::new();
        let mut reads: HashSet<FVarId> = HashSet::new();
        for (value, type_, _) in discriminants {
            if let ExprNode::FVar { id } = value.node() {
                depended.insert(id.clone());
            } else {
                reads.extend(self.elimination_reads(type_)?);
            }
        }
        if depended.is_empty() {
            return Ok(Vec::new());
        }
        let context = self.txn.lctx.clone();
        let mut pending: Vec<FVarId> = depended.iter().cloned().collect();
        while let Some(id) = pending.pop() {
            if reads.insert(id.clone())
                && let Some(local) = context.find(&id)
            {
                pending.extend(self.elimination_reads(&local.type_)?);
                if let Some(value) = &local.value {
                    pending.extend(self.elimination_reads(value)?);
                }
            }
        }
        let mut found = Vec::new();
        for local in context.decls() {
            if !local.is_let()
                && local.binder_info != BinderInfo::InstImplicit
                && !reads.contains(&local.id)
                && !self.elimination_reads(&local.type_)?.is_disjoint(&depended)
            {
                depended.insert(local.id.clone());
                found.push(local.clone());
            }
        }
        Ok(found)
    }

    /// Whether the match's type is unknown, or has a hole that may stand for a term with one of
    /// `locals` in it.
    fn is_open_over(&self, expected: Option<&Expr>, locals: &[LocalDecl]) -> bool {
        expected.is_none_or(|expected| {
            self.txn.mvars.collect_mvars(expected).iter().any(|hole| {
                match self.txn.mvars.get_decl(hole) {
                    Some(declaration) => locals
                        .iter()
                        .any(|local| declaration.lctx.contains(&local.id)),
                    None => true,
                }
            })
        })
    }

    /// `generalize`'s `isTypeCorrect`: whether the match's type still is one over all the
    /// discriminants. An instance or a `let` that stays can tie it to the original terms.
    fn generalized_type_is_correct(
        &mut self,
        discriminants: &[Discriminant],
        locals: &[FVarId],
        expected: Option<&Expr>,
    ) -> Result<bool, NatDefinitionElabError> {
        let Some(expected) = expected else {
            return Ok(false);
        };
        let Some(sort) = self.known_type(expected)? else {
            return Ok(false);
        };
        let (mut motive, mut motive_type) = (expected.clone(), sort);
        for discriminant in discriminants.iter().rev() {
            let binder = Name::from_components(["x"]);
            let domain = self.instantiate(&discriminant.type_)?;
            let close = |body: &Expr| match discriminant.parameter {
                Some(position) => body.abstract_fvar(&locals[position], 0),
                None => Ok(body.clone()),
            };
            let scope = |_| failure(SourceInferenceError::Scope);
            let (body, body_type) = (
                close(&motive).map_err(scope)?,
                close(&motive_type).map_err(scope)?,
            );
            let style = BinderInfo::Default;
            motive = Expr::lam(binder.clone(), domain.clone(), body, style);
            motive_type = Expr::forall_e(binder, domain, body_type, style);
        }
        self.motive_well_typed(&motive, &motive_type)
    }

    /// `withToClear`: an arm sees the refined local, not the one it was generalized from, unless
    /// the arm's type or another local still depends on that.
    fn clear_generalized(
        &mut self,
        generalized: &[FVarId],
        expected: Option<&Expr>,
    ) -> Result<(), NatDefinitionElabError> {
        if generalized.is_empty() {
            return Ok(());
        }
        let mut needed = match expected {
            Some(expected) => self.elimination_reads(expected)?,
            None => HashSet::new(),
        };
        let context = self.txn.lctx.clone();
        let mut cleared: Vec<FVarId> = Vec::new();
        for id in generalized.iter().rev() {
            let mut used = needed.contains(id);
            for local in context.decls() {
                if used || &local.id == id || cleared.contains(&local.id) {
                    continue;
                }
                used = self.elimination_reads(&local.type_)?.contains(id)
                    || match &local.value {
                        Some(value) => self.elimination_reads(value)?.contains(id),
                        None => false,
                    };
            }
            if used {
                needed.insert(id.clone());
            } else {
                cleared.push(id.clone());
            }
        }
        self.txn.lctx = context.without(&cleared);
        Ok(())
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
