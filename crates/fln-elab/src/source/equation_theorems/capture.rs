//! What a definition by pattern matching leaves for its equation theorems, read off its source
//! when it is elaborated: the pin's matcher, as `elabMatchAltView` and `Match.mkMatcher` state it
//! (vendored `Lean/Elab/Match.lean`, `Lean/Meta/Match/Match.lean`).
//!
//! This engine compiles a `match` to recursor applications, which keep neither the alternatives
//! nor their right-hand sides apart. So once the definition is elaborated its root `match` is
//! reconstructed in the definition's scope with the definition itself declared:
//! each alternative's patterns against the discriminants' types, its pattern variables as
//! locals, and its right-hand side against the motive at the patterns, recursive calls then
//! being applications of the constant, as the pin's equations state them. Macro decisions
//! are replayed from the actual checked row visits, including failed tactic candidates;
//! reconstruction never invokes a live provider. A match this does not model is not recorded,
//! and its equations are refused when asked for.
//!
//! Modelled: discriminants that are the definition's own parameters (section variables and
//! named lambda binders, including typed groups, and a recursive call naming the definition
//! with or without its namespace), patterns that are variables, `_`, constructor applications
//! (by name, `.c`, `⟨…⟩`, a tuple), `Nat` literals and `n + k`, list literals and `::`, and `x@p`. An
//! inductive type with indices is modelled for a discriminant itself, not inside its patterns.
//!
//! The pin shares a matcher between matches of the same shape (`mkMatcherAuxDefinition` keys
//! its cache by the matcher's closed value, Match.lean:1087-1122), and the first one names the
//! fields and the motive's binders for all of them. The key here is that shape: the
//! discriminants' types and the patterns, closed over the parameters they use, with binder
//! names erased and universe parameters numbered. Only definitions' root matches are recorded,
//! so a matcher an earlier `theorem` or nested `match` created is not seen.
use super::super::*;
use super::journal::{self, Record};
use fln_env::constants::{ConstantInfo, DefinitionVal};

/// One elaborated alternative, over the opened parameters.
use crate::source::matcher::{Arm as Alternative, closed_nat_index};

fn compare_nat_indices(env: &Environment, left: &Expr, right: &Expr) -> Option<bool> {
    Some(closed_nat_index(env, left)? == closed_nat_index(env, right)?)
}

/// A written discriminant in a `Term.match` expression: its optional `h :`
/// equality binder name and its discriminant term syntax.
pub(in crate::source) struct WrittenDiscriminant<'a> {
    pub h_name: Option<Name>,
    pub term: &'a Syntax,
}

/// Per-written-discriminant metadata for an indexed inductive discriminant:
/// its expected index expressions (from the discriminant's type) and the
/// prepended discriminant column indices for any free parameter FVars embedded
/// inside those index expressions.
struct IndexedDiscrSpec {
    expected_indices: Vec<Expr>,
    prepended_cols: Vec<usize>,
}

/// The prepended index columns' values, and those of the written `_` index columns.
type IndexSolution = (Vec<Expr>, Vec<(FVarId, Expr)>);

/// A top-level pattern of an indexed inductive discriminant.
struct IndexedPattern {
    value: Expr,
    /// The prepended index columns' patterns, in order.
    indices: Vec<Expr>,
    /// What the constructor's indices make of the `_` patterns of earlier written index
    /// columns: in `| _, .cons k x xs`, the first column is `k + 1`.
    solved: Vec<(FVarId, Expr)>,
}

/// A definition's recorded match, and the matcher built from it when the match is modelled.
pub(in crate::source) struct Captured {
    pub record: Option<Record>,
    pub matcher: Option<crate::source::matcher::Built>,
    pub recursive: bool,
}

fn replace_fvar(expr: &Expr, id: &FVarId, value: &Expr) -> Option<Expr> {
    expr.abstract_fvar(id, 0)
        .ok()?
        .subst_loose(0, std::slice::from_ref(value))
        .ok()
}

fn hole_kind() -> Name {
    parser_kind(&["Term", "hole"])
}

/// Take the written argument of a constructor's explicit parameter, which only a promoted
/// index has. The pin reads it as inaccessible (`isNextArgAccessible`, vendored
/// Lean/Elab/PatternVar.lean:178-188) and the expected type already gives its value, so `_`
/// is the only argument modelled here.
fn take_parameter_argument<'a>(
    binder_info: BinderInfo,
    remaining: &mut impl Iterator<Item = &'a &'a Syntax>,
) -> bool {
    binder_info != BinderInfo::Default
        || remaining
            .next()
            .is_some_and(|argument| is_kind(argument, &hole_kind()))
}

fn is_kind(syntax: &Syntax, kind: &Name) -> bool {
    syntax.kind() == Some(kind)
}

fn node_args<'a>(syntax: &'a Syntax, kind: &Name) -> Option<&'a [Syntax]> {
    match syntax {
        Syntax::Node {
            kind: found, args, ..
        } if found == kind => Some(args),
        _ => None,
    }
}

fn null_args(syntax: &Syntax) -> Option<&[Syntax]> {
    node_args(syntax, &Name::from_components(["null"]))
}

/// The elements of a comma-separated `null` list.
fn separated(items: &[Syntax]) -> Option<Vec<&Syntax>> {
    let mut found = Vec::new();
    for (index, item) in items.iter().enumerate() {
        if index % 2 == 1 {
            if !matches!(item, Syntax::Atom { val, .. } if val == ",") {
                return None;
            }
        } else {
            found.push(item);
        }
    }
    Some(found)
}

/// Whether a `num` node spells a decimal natural-number literal (of any precision).
fn is_decimal_numeral(syntax: &Syntax) -> bool {
    let Some(args) = node_args(syntax, &Name::from_components(["num"])) else {
        return false;
    };
    matches!(
        args,
        [Syntax::Atom { val, .. }]
            if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit())
    )
}

/// The numeral a `num` node spells, when it is a decimal one fitting in `u64`.
fn numeral(syntax: &Syntax) -> Option<u64> {
    let args = node_args(syntax, &Name::from_components(["num"]))?;
    match args {
        [Syntax::Atom { val, .. }]
            if !val.is_empty() && val.bytes().all(|b| b.is_ascii_digit()) =>
        {
            val.parse().ok()
        }
        _ => None,
    }
}

fn nat_type() -> Expr {
    Expr::const_(Name::from_components(["Nat"]), Vec::new())
}

/// The variable name a pattern binder carries at the pin's matcher: its own, and `x` for a
/// `_` that is a whole pattern.
fn wildcard() -> Name {
    Name::from_components(["x"])
}

impl Context {
    /// Register only the body that definition elaboration keeps alive until
    /// capture. Nested owned macro trees cannot populate this observation.
    pub(in crate::source) fn watch_equation_patterns(&mut self, body: &Syntax) {
        let (_, body) = peel_leading_lets(under_lambdas(body));
        let parsed = (body.kind() == Some(&parser_kind(&["Term", "match"])))
            .then(|| match_parts_with_eqs(body))
            .flatten();
        self.equation_pattern_source = parsed.as_ref().map(|_| std::ptr::from_ref(body).addr());
        self.equation_patterns = None;
        self.equation_macros = self
            .source_scope
            .tactic_macros
            .is_some()
            .then_some(parsed)
            .flatten()
            .map(|(_, alternatives)| super::macro_replay::Rows::new(&alternatives));
        self.equation_macro_work = self
            .equation_macros
            .as_ref()
            .map(|_| std::sync::Arc::new(super::macro_replay::Work::default()));
    }

    /// The equation information of `definition`, whose value `body` elaborated, or `None` when
    /// its body is not a `match` this models. Its first `sections` parameters are the section
    /// variables it is closed over.
    pub(in crate::source) fn capture_equation_info(
        &mut self,
        definition: &DefinitionVal,
        body: &Syntax,
        sections: usize,
    ) -> Result<Option<Captured>, NatDefinitionElabError> {
        let (leading_lets, body) = peel_leading_lets(under_lambdas(body));
        if crate::source::syntax_quot::has_quotation_patterns(body) {
            return Ok(None);
        }
        let Some((discriminants, mut alternatives)) = match_parts_with_eqs(body) else {
            return Ok(None);
        };
        let prepared = (self.equation_pattern_source == Some(std::ptr::from_ref(body).addr()))
            .then_some(self.equation_patterns.as_deref())
            .flatten();
        if let Some(rows) = prepared {
            if rows.len() != alternatives.len() {
                return Ok(None);
            }
            for ((patterns, _), row) in alternatives.iter_mut().zip(rows) {
                let Some([row]) = null_args(row) else {
                    return Ok(None);
                };
                let Some(prepared) = null_args(row).and_then(separated) else {
                    return Ok(None);
                };
                *patterns = prepared;
            }
        }
        // The definition is not admitted yet, and nothing here may admit it: its own name
        // is bound to a local while the alternatives elaborate (see `capture`).
        let mut scope = self.source_scope.clone();
        scope.options = self.txn.options.clone();
        scope.variables = Default::default();
        scope.tactic_macros = None;
        let mut cx = Context::scoped(&self.txn.env, self.kernel, &scope)?;
        cx.registry_cache = self.registry_cache.clone();
        cx.txn.registry_cache = self.registry_cache.clone();
        cx.allow_auxiliary_declarations = self.allow_auxiliary_declarations;
        cx.generated_name_environment = self.generated_name_environment.clone();
        cx.diagnostic_declaration = self.diagnostic_declaration.clone();
        cx.native = self.native.clone();
        cx.private_decl_world = self.private_decl_world.clone();
        cx.protected_declarations = self.protected_declarations.clone();
        cx.aux_names = self.aux_names.clone();
        cx.header_aux_names = self.header_aux_names.clone();
        cx.aux_lemma_cache = self.aux_lemma_cache.clone();
        cx.private_proof_cache = self.private_proof_cache.clone();
        cx.private_auxiliary_declarations = self.private_auxiliary_declarations;
        cx.auxiliary_visibility = self.auxiliary_visibility.clone();
        cx.allow_inline_matchers = self.allow_inline_matchers;
        cx.inline_matcher_as_auxiliary = self.inline_matcher_as_auxiliary;
        let prior_aux_len = self.auxiliary_declarations.len();
        cx.auxiliary_declarations = self.auxiliary_declarations.clone();
        cx.txn.budget = self.txn.budget.clone();
        cx.txn.local_facts_cache = self.txn.local_facts_cache.clone();
        cx.txn.lctx = LocalContext::new();
        cx.level_params = definition.base.level_params.clone();
        let result = cx.capture(
            definition,
            &leading_lets,
            &discriminants,
            &alternatives,
            sections,
            self.equation_macros.as_ref(),
        );
        let work = cx.charge_equation_macro_work();
        self.txn.budget.heartbeats_consumed = cx.txn.budget.heartbeats_consumed;
        self.txn.local_facts_cache = cx.txn.local_facts_cache.clone();
        let result = super::macro_replay::capture_result(result)?;
        work?;
        let mut captured = result
            .flatten()
            .filter(|c| c.record.is_some() || c.matcher.is_some());
        if let Some(ref mut cap) = captured
            && !cap.recursive
            && self.allow_auxiliary_declarations
            && self.local_function_lifting.roots().next().is_none()
            && self.aux_names.as_ref().is_some_and(|aux| {
                !aux.has_parents() && *aux.prefix() != Name::from_components(["_example"])
            })
            && let Some(ref mut built) = cap.matcher
        {
            cx.abstract_nested_proofs_in_matcher_value(
                &mut built.value,
                &definition.base.type_,
                &built.matcher,
            )?;
        }
        if captured.is_some()
            && (cx.auxiliary_declarations.len() > prior_aux_len || cx.matcher_state.is_some())
        {
            self.txn.env = cx.txn.env.clone();
            self.auxiliary_declarations
                .extend(cx.auxiliary_declarations.drain(prior_aux_len..));
            self.auxiliary_visibility = std::mem::take(&mut cx.auxiliary_visibility);
            self.private_decl_world = cx.private_decl_world.take();
            self.aux_names = cx.aux_names.take();
            self.header_aux_names = cx.header_aux_names.take();
            self.noncomputable_definition |= cx.noncomputable_definition;
            let cx_matchers = cx.matcher_state.take();
            self.aux_lemma_cache = cx.aux_lemma_cache;
            if let Some(cx_matchers) = cx_matchers {
                self.matcher_state
                    .get_or_insert_with(|| Box::new(MatcherState::default()))
                    .matchers
                    .extend(cx_matchers.matchers);
            }
            self.clear_world_caches();
        }
        Ok(captured)
    }

    fn capture(
        &mut self,
        definition: &DefinitionVal,
        leading_lets: &[LeadingLet<'_>],
        discriminants: &[WrittenDiscriminant<'_>],
        alternatives: &[(Vec<&Syntax>, &Syntax)],
        sections: usize,
        macros: Option<&super::macro_replay::Rows>,
    ) -> Result<Option<Captured>, NatDefinitionElabError> {
        // The definition's value lambdas, opened with their binder names.
        let mut value = definition.value.clone();
        let mut type_ = definition.base.type_.clone();
        let mut parameters = Vec::new();
        // The type of the definition applied to its section variables.
        let mut applied = (sections == 0).then(|| type_.clone());
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = value.node()
        {
            self.tick()?;
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
            );
            let local = Expr::fvar(id.clone());
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE { body: codomain, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = self.substitute(codomain, &local)?;
            value = self.substitute(body, &local)?;
            parameters.push(id);
            if parameters.len() == sections {
                applied = Some(type_.clone());
            }
        }
        let result = type_;
        // The pin's `withFunLocalDecls` binds the definition's name to a local while its body
        // elaborates; inside a section, to the definition without the section variables it is
        // closed over. Its pre-definition then replaces that local by the constant applied to
        // them. A local of that application's type stands for it here, so a recursive
        // alternative elaborates without the definition entering any environment before the
        // kernel admits it.
        let Some(applied) = applied else {
            return Ok(None);
        };
        let levels = definition
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let value = parameters[..sections].iter().fold(
            Expr::const_(definition.base.name.clone(), levels),
            |head, id| Expr::app(head, Expr::fvar(id.clone())),
        );
        // Direct calls can use either spelling. Field notation resolves
        // through the same qualified predefinition as the original body,
        // so `child.depth` and `Tree.depth child` record the same application.
        let name = &definition.base.name;
        let mut recursion = Vec::new();
        if let LeafView::Str(short) = name.leaf_view()
            && !name.parent().is_anonymous()
        {
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                Name::from_components([short]),
                applied.clone(),
                BinderInfo::Default,
            );
            self.private_self_ids.insert(id.clone());
            recursion.push(id);
        }
        recursion.push(self.bind_typed_predefinition(name, name.clone(), applied)?);
        let mut let_bindings: Vec<(FVarId, Expr)> = Vec::with_capacity(leading_lets.len());
        for leading in leading_lets {
            self.tick()?;
            let expected_ty = match leading.ty {
                Some(ty_stx) => {
                    let typed = self.term(ty_stx, None).and_then(|t| self.finish(t));
                    let Some(typed) = super::macro_replay::capture_result(typed)? else {
                        return Ok(None);
                    };
                    Some(self.instantiate(&typed.value)?)
                }
                None => None,
            };
            let elaborated_val = self
                .term(leading.value, expected_ty)
                .and_then(|t| self.finish(t));
            let Some(val) = super::macro_replay::capture_result(elaborated_val)? else {
                return Ok(None);
            };
            let val_ty = self.instantiate(&val.type_)?;
            let val_expr = self.instantiate(&val.value)?;
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_let(id.clone(), leading.name.clone(), val_ty, val_expr.clone());
            let_bindings.push((id, val_expr));
        }
        let has_named_eq = discriminants.iter().any(|discr| discr.h_name.is_some());
        let mut positions = Vec::new();
        let mut all_param_discrs = true;
        for discr in discriminants {
            if let Syntax::Ident { val, .. } = unwrap_explicit(discr.term)
                && !leading_lets.iter().any(|leading| &leading.name == val)
                && let Some(position) = parameters.iter().rposition(|id| {
                    self.txn
                        .lctx
                        .find(id)
                        .is_some_and(|local| &local.user_name == val)
                })
                && !positions.contains(&position)
            {
                positions.push(position);
            } else {
                all_param_discrs = false;
                break;
            }
        }
        if (has_named_eq || !leading_lets.is_empty()) && !all_param_discrs {
            return Ok(None);
        }
        let written_positions = positions;
        // The parameter scan stops at the first computed or repeated
        // discriminant. Every written column still consumes a pattern.
        let written_discr_count = discriminants.len();
        let mut prepended_indices: Vec<usize> = Vec::new();
        let mut written_index_specs: Vec<Option<IndexedDiscrSpec>> =
            (0..written_discr_count).map(|_| None).collect();
        let mut inaccessible_written: Vec<usize> = Vec::new();
        let mut positions = Vec::new();
        if all_param_discrs {
            // `Lean/Elab/Match.lean` (`generalize := true` default):
            // 1. A 1-discriminant 1-arm simple variable match (`expandSimpleMatch`)
            //    skips generalization and index prepending.
            // 2. For any written discriminant of an indexed inductive whose indices
            //    are distinct free parameter variables (not already written/claimed),
            //    prepend those index parameters in order (matching `Match.addDepDiscrs`).
            // 3. Append any remaining parameters whose types transitively mention
            //    an active discriminant as trailing dependent discriminants.
            let skip_simple_single = if !has_named_eq
                && written_discr_count == 1
                && alternatives.len() == 1
                && let [ident @ Syntax::Ident { val, .. }] = alternatives[0].0.as_slice()
                && !val.is_anonymous()
                && !val.has_macro_scopes()
                && !self.is_non_variable_pattern_ident(ident, val)?
            {
                let discr_type = self
                    .txn
                    .lctx
                    .find(&parameters[written_positions[0]])
                    .map(|local| local.type_.clone())
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                self.indexed_pattern_constructor(val, &discr_type)?
                    .is_none()
            } else {
                false
            };
            if skip_simple_single {
                positions = written_positions;
            } else {
                for (w_idx, &pos) in written_positions.iter().enumerate() {
                    let Some(local) = self.txn.lctx.find(&parameters[pos]).cloned() else {
                        return Ok(None);
                    };
                    let Some((inductive, _, _, indices)) =
                        self.indexed_inductive_instance(&local.type_)?
                    else {
                        continue;
                    };
                    if inductive.num_indices == 0 {
                        continue;
                    }
                    if has_named_eq {
                        return Ok(None);
                    }
                    let mut all_wild_or_var = true;
                    for (arm_patterns, _) in alternatives {
                        let Some(pat) = arm_patterns.get(w_idx) else {
                            all_wild_or_var = false;
                            break;
                        };
                        if !self.is_simple_var_or_hole_pattern(pat, &local.type_)? {
                            all_wild_or_var = false;
                            break;
                        }
                    }
                    if all_wild_or_var {
                        continue;
                    }
                    let mut idx_positions = Vec::with_capacity(indices.len());
                    for idx_expr in &indices {
                        if !self.collect_index_pattern_fvars(
                            idx_expr,
                            &parameters,
                            &written_positions,
                            w_idx,
                            &prepended_indices,
                            &mut idx_positions,
                        )? {
                            return Ok(None);
                        }
                    }
                    // `match n, xs with | _, .nil => …`: a written index column whose
                    // patterns are all `_` is refined by this one, as a prepended one is.
                    for (earlier, &earlier_pos) in written_positions[..w_idx].iter().enumerate() {
                        if indices
                            .iter()
                            .any(|index| mentions(index, &parameters[earlier_pos]))
                            && alternatives.iter().all(|(arm_patterns, _)| {
                                arm_patterns
                                    .get(earlier)
                                    .is_some_and(|pattern| is_kind(pattern, &hole_kind()))
                            })
                        {
                            inaccessible_written.push(earlier);
                        }
                    }
                    let start_col = prepended_indices.len();
                    prepended_indices.extend(idx_positions.iter().copied());
                    written_index_specs[w_idx] = Some(IndexedDiscrSpec {
                        expected_indices: indices,
                        prepended_cols: (start_col..prepended_indices.len()).collect(),
                    });
                }
                for (j, &idx_pos) in prepended_indices.iter().enumerate() {
                    let Some(idx_local) = self.txn.lctx.find(&parameters[idx_pos]) else {
                        return Ok(None);
                    };
                    let bad = prepended_indices[j..]
                        .iter()
                        .chain(written_positions.iter())
                        .any(|&later| mentions(&idx_local.type_, &parameters[later]));
                    if bad {
                        return Ok(None);
                    }
                }
                positions.extend(prepended_indices.iter().copied());
                positions.extend(written_positions.iter().copied());
                let mut active = positions.clone();
                let mut dependent_positions = Vec::new();
                loop {
                    let mut grew = false;
                    for pos in 0..parameters.len() {
                        if active.contains(&pos) {
                            continue;
                        }
                        let Some(local) = self.txn.lctx.find(&parameters[pos]) else {
                            return Ok(None);
                        };
                        if active
                            .iter()
                            .any(|&p| mentions(&local.type_, &parameters[p]))
                        {
                            active.push(pos);
                            dependent_positions.push(pos);
                            grew = true;
                        }
                    }
                    if !grew {
                        break;
                    }
                }
                dependent_positions.sort_unstable();
                positions.extend(dependent_positions);
            }
        }
        let prepended_count = prepended_indices.len();
        let site_discrs: Vec<crate::source::matcher::Discriminant> = if all_param_discrs {
            let mut out = Vec::with_capacity(positions.len());
            for (index, &position) in positions.iter().enumerate() {
                let local = self
                    .txn
                    .lctx
                    .find(&parameters[position])
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                let type_ = local.type_.clone();
                let is_index = index < prepended_count
                    || inaccessible_written.contains(&(index - prepended_count));
                let h_name =
                    if index >= prepended_count && index < prepended_count + written_discr_count {
                        discriminants[index - prepended_count].h_name.clone()
                    } else {
                        None
                    };
                let binder_info = if index < prepended_count + written_discr_count {
                    BinderInfo::Default
                } else {
                    local.binder_info
                };
                out.push(crate::source::matcher::Discriminant {
                    value: Expr::fvar(parameters[position].clone()),
                    type_,
                    parameter: Some(position),
                    binder_info,
                    is_index,
                    h_name,
                });
            }
            out
        } else {
            let mut active_param_positions = Vec::new();
            let mut out = Vec::with_capacity(discriminants.len());
            for discr in discriminants {
                let elaborated_discr = self
                    .term(discr.term, None)
                    .and_then(|typed| self.finish(typed));
                let Some(typed) = super::macro_replay::capture_result(elaborated_discr)? else {
                    return Ok(None);
                };
                let discr_value = self.instantiate(&typed.value)?;
                let discr_type = self.instantiate(&typed.type_)?;
                if discr_value.has_expr_mvar()
                    || discr_value.has_level_mvar()
                    || discr_type.has_expr_mvar()
                    || discr_type.has_level_mvar()
                    || recursion
                        .iter()
                        .any(|id| mentions(&discr_value, id) || mentions(&discr_type, id))
                {
                    return Ok(None);
                }
                let param_pos = if discr.h_name.is_none()
                    && let ExprNode::FVar { id } = discr_value.node()
                    && let Some(pos) = parameters.iter().position(|p| p == id)
                    && !active_param_positions.contains(&pos)
                {
                    active_param_positions.push(pos);
                    Some(pos)
                } else {
                    None
                };
                out.push(crate::source::matcher::Discriminant {
                    value: discr_value,
                    type_: discr_type,
                    parameter: param_pos,
                    binder_info: BinderInfo::Default,
                    is_index: false,
                    h_name: None,
                });
            }
            if !active_param_positions.is_empty() {
                let mut dependent_positions = Vec::new();
                loop {
                    let mut grew = false;
                    for pos in 0..parameters.len() {
                        if active_param_positions.contains(&pos) {
                            continue;
                        }
                        let Some(local) = self.txn.lctx.find(&parameters[pos]) else {
                            return Ok(None);
                        };
                        if active_param_positions
                            .iter()
                            .any(|&p| mentions(&local.type_, &parameters[p]))
                        {
                            active_param_positions.push(pos);
                            dependent_positions.push(pos);
                            grew = true;
                        }
                    }
                    if !grew {
                        break;
                    }
                }
                dependent_positions.sort_unstable();
                for pos in dependent_positions {
                    let local = self
                        .txn
                        .lctx
                        .find(&parameters[pos])
                        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                    out.push(crate::source::matcher::Discriminant {
                        value: Expr::fvar(parameters[pos].clone()),
                        type_: local.type_.clone(),
                        parameter: Some(pos),
                        binder_info: local.binder_info,
                        is_index: false,
                        h_name: None,
                    });
                }
            }
            out
        };
        let opened = self.txn.lctx.len();
        let mut elaborated = Vec::new();
        for (index, (patterns, rhs)) in alternatives.iter().enumerate() {
            if patterns.len() != written_discr_count {
                return Ok(None);
            }
            let recorded = match macros {
                Some(rows) => match rows.get(index) {
                    Some(row) => Some(row),
                    None => return Ok(None),
                },
                None => None,
            };
            let Some(alternative) = self.capture_alternative(
                &parameters,
                &site_discrs,
                prepended_count,
                &written_index_specs,
                patterns,
                rhs,
                &result,
                recorded,
            )?
            else {
                self.txn.lctx.truncate(opened);
                return Ok(None);
            };
            elaborated.push(alternative);
            self.txn.lctx.truncate(opened);
        }
        if !let_bindings.is_empty() {
            // Mirror Lean 4's `expandRHS?` (`Lean/Elab/PreDefinition/Eqns.lean:213-223`):
            // zeta-reduce leading `let`/`have` wrappers into each arm's RHS before
            // recording pattern equations, so the recorded alternatives stay closed
            // over `parameters` and `alternative.fields`.
            for alternative in &mut elaborated {
                for (let_id, let_val) in let_bindings.iter().rev() {
                    if alternative.patterns.iter().any(|pat| mentions(pat, let_id))
                        || alternative
                            .fields
                            .iter()
                            .any(|field| mentions(&field.type_, let_id))
                    {
                        return Ok(None);
                    }
                    let Some(rhs) = replace_fvar(&alternative.rhs, let_id, let_val) else {
                        return Ok(None);
                    };
                    alternative.rhs = rhs;
                }
            }
        }
        for alternative in &mut elaborated {
            for id in &recursion {
                let Some(rhs) = replace_fvar(&alternative.rhs, id, &value) else {
                    return Ok(None);
                };
                alternative.rhs = rhs;
            }
        }
        let recursive = elaborated
            .iter()
            .any(|alternative| mentions_constant(&alternative.rhs, &definition.base.name));
        if !all_param_discrs {
            let motive_names: Vec<Name> = site_discrs
                .iter()
                .map(|discr| {
                    discr
                        .parameter
                        .and_then(|pos| self.txn.lctx.find(&parameters[pos]))
                        .map(|local| motive_name(&local.user_name))
                        .unwrap_or_else(wildcard)
                })
                .collect();
            let matcher = self.build_matcher(&crate::source::matcher::Site {
                definition,
                parameters: &parameters,
                discriminants: &site_discrs,
                motive_names: &motive_names,
                result: &result,
                arms: &elaborated,
            })?;
            // If every non-parameter discriminant column (e.g. `(by omega : k ≠ 0)` in
            // `match k, (by omega : k ≠ 0) with | k + 1, _ => ...`) is matched by a
            // wildcard/variable field across every arm, substitute its specialized
            // discriminant expression (`discr.value[param := pat]`) into the arm's RHS
            // and field types and emit a pattern-equation `Record` over the remaining
            // parameter-discriminant columns so `f.eq_1` specializes on `k + 1` instead
            // of falling back to an unspecialized `f k = ...` equation.
            let mut record = None;
            let param_cols: Vec<(usize, usize)> = site_discrs
                .iter()
                .enumerate()
                .filter_map(|(col, discr)| discr.parameter.map(|pos| (col, pos)))
                .collect();
            if !has_named_eq && !param_cols.is_empty() && matcher.is_some() {
                let mut filtered_arms = Vec::with_capacity(elaborated.len());
                let mut can_project = true;
                for alternative in &elaborated {
                    let mut dropped_subs: Vec<(FVarId, Expr)> = Vec::new();
                    for (col, discr) in site_discrs.iter().enumerate() {
                        if discr.parameter.is_some() {
                            continue;
                        }
                        let Some(pat) = alternative.patterns.get(col) else {
                            can_project = false;
                            break;
                        };
                        let ExprNode::FVar { id } = pat.node() else {
                            can_project = false;
                            break;
                        };
                        if !alternative.fields.iter().any(|f| &f.id == id)
                            || param_cols
                                .iter()
                                .any(|(p_col, _)| mentions(&alternative.patterns[*p_col], id))
                        {
                            can_project = false;
                            break;
                        }
                        let mut specialized = discr.value.clone();
                        for (p_col, p_pos) in &param_cols {
                            let Some(next) = replace_fvar(
                                &specialized,
                                &parameters[*p_pos],
                                &alternative.patterns[*p_col],
                            ) else {
                                can_project = false;
                                break;
                            };
                            specialized = next;
                        }
                        if !can_project {
                            break;
                        }
                        for (prev_id, prev_val) in &dropped_subs {
                            let Some(next) = replace_fvar(&specialized, prev_id, prev_val) else {
                                can_project = false;
                                break;
                            };
                            specialized = next;
                        }
                        if !can_project || mentions(&specialized, id) {
                            can_project = false;
                            break;
                        }
                        dropped_subs.push((id.clone(), specialized));
                    }
                    if !can_project {
                        break;
                    }
                    let mut kept_fields: Vec<LocalDecl> = alternative
                        .fields
                        .iter()
                        .filter(|f| !dropped_subs.iter().any(|(d, _)| d == &f.id))
                        .cloned()
                        .collect();
                    let mut rhs = alternative.rhs.clone();
                    for (drop_id, repl) in &dropped_subs {
                        let Some(next_rhs) = replace_fvar(&rhs, drop_id, repl) else {
                            can_project = false;
                            break;
                        };
                        rhs = next_rhs;
                        for field in &mut kept_fields {
                            let Some(next_ty) = replace_fvar(&field.type_, drop_id, repl) else {
                                can_project = false;
                                break;
                            };
                            field.type_ = next_ty;
                        }
                        if !can_project {
                            break;
                        }
                    }
                    if !can_project {
                        break;
                    }
                    let kept_patterns: Vec<Expr> = param_cols
                        .iter()
                        .map(|(col, _)| alternative.patterns[*col].clone())
                        .collect();
                    filtered_arms.push((kept_fields, kept_patterns, rhs));
                }
                if can_project {
                    let rec_positions: Vec<usize> =
                        param_cols.iter().map(|(_, pos)| *pos).collect();
                    let mut rec_closed = Vec::with_capacity(filtered_arms.len());
                    let mut rec_key_parts =
                        Vec::with_capacity(rec_positions.len() + filtered_arms.len());
                    for position in &rec_positions {
                        rec_key_parts.push(
                            self.txn
                                .lctx
                                .find(&parameters[*position])
                                .map(|local| local.type_.clone())
                                .ok_or_else(|| failure(SourceInferenceError::Scope))?,
                        );
                    }
                    for (kept_fields, kept_patterns, rhs) in &filtered_arms {
                        let body = pack(kept_patterns.iter().cloned().chain([rhs.clone()]));
                        let fields = self.close_fields(kept_fields, body)?;
                        rec_closed.push(self.close_parameters(&parameters, fields)?);
                        let shape =
                            self.close_fields(kept_fields, pack(kept_patterns.iter().cloned()))?;
                        rec_key_parts.push(shape);
                    }
                    let rec_key =
                        self.shape_key(&parameters, rec_key_parts, &definition.base.level_params)?;
                    let rec_motive_names: Vec<Name> = rec_positions
                        .iter()
                        .map(|position| {
                            self.txn
                                .lctx
                                .find(&parameters[*position])
                                .map(|local| motive_name(&local.user_name))
                                .unwrap_or_else(wildcard)
                        })
                        .collect();
                    record = Some(Record {
                        declaration: definition.base.name.clone(),
                        arity: parameters.len(),
                        discriminants: rec_positions,
                        motive_names: rec_motive_names,
                        key: rec_key,
                        alternatives: rec_closed,
                    });
                }
            }
            return Ok(matcher.map(|matcher| Captured {
                record,
                matcher: Some(matcher),
                recursive,
            }));
        }
        // Rebuild the alternatives' locals to close them.
        let mut closed = Vec::new();
        let mut field_names = Vec::new();
        let mut key_parts = Vec::new();
        for position in &positions {
            key_parts.push(
                self.txn
                    .lctx
                    .find(&parameters[*position])
                    .map(|local| local.type_.clone())
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?,
            );
        }
        for alternative in &elaborated {
            field_names.push(
                alternative
                    .fields
                    .iter()
                    .map(|local| local.user_name.clone())
                    .collect::<Vec<_>>(),
            );
        }
        for alternative in &elaborated {
            let body = pack(
                alternative
                    .patterns
                    .iter()
                    .cloned()
                    .chain([alternative.rhs.clone()]),
            );
            let fields = self.close_fields(&alternative.fields, body.clone())?;
            closed.push(self.close_parameters(&parameters, fields)?);
            let shape = self.close_fields(
                &alternative.fields,
                pack(alternative.patterns.iter().cloned()),
            )?;
            key_parts.push(shape);
        }
        let key = self.shape_key(&parameters, key_parts, &definition.base.level_params)?;
        // The motive's binders are the discriminants, the generated `x✝` of equations named `x`.
        let own_motive: Vec<Name> = positions
            .iter()
            .map(|position| {
                self.txn
                    .lctx
                    .find(&parameters[*position])
                    .map(|local| motive_name(&local.user_name))
                    .unwrap_or_else(wildcard)
            })
            .collect();
        let (motive_names, shared_fields) = match journal::read(&self.txn.env)?
            .into_iter()
            .find(|record| record.key == key)
        {
            Some(first) => {
                let mut names = Vec::new();
                for (alternative, own) in first.alternatives.iter().zip(&field_names) {
                    names.push(lambda_names(alternative, first.arity, own.len()));
                }
                (first.motive_names, Some(names))
            }
            None => (own_motive, None),
        };
        if let Some(shared) = &shared_fields {
            closed = closed
                .into_iter()
                .zip(shared)
                .map(|(alternative, names)| rename_lambdas(&alternative, parameters.len(), names))
                .collect();
        }
        // Build the matcher for both non-recursive definitions (whose value applies it) and
        // recursive definitions (whose auxiliary matcher is declared before the owner and
        // applied by `<f>._sunfold` when structurally recursive). When leading `let`/`have`
        // bindings wrap the root `match`, keep only the split equation `Record` and do not
        // replace the definition body with a bare matcher that would drop those bindings.
        let matcher = if let_bindings.is_empty() {
            self.build_matcher(&crate::source::matcher::Site {
                definition,
                parameters: &parameters,
                discriminants: &site_discrs,
                motive_names: &motive_names,
                result: &result,
                arms: &elaborated,
            })?
        } else {
            None
        };
        if has_named_eq && matcher.is_none() {
            return Ok(None);
        }
        Ok(Some(Captured {
            record: (!has_named_eq).then_some(Record {
                declaration: definition.base.name.clone(),
                arity: parameters.len(),
                discriminants: positions,
                motive_names,
                key,
                alternatives: closed,
            }),
            matcher,
            recursive,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn capture_alternative(
        &mut self,
        parameters: &[FVarId],
        discriminants: &[crate::source::matcher::Discriminant],
        prepended_count: usize,
        written_index_specs: &[Option<IndexedDiscrSpec>],
        patterns: &[&Syntax],
        rhs: &Syntax,
        result: &Expr,
        recorded: Option<std::sync::Arc<super::macro_replay::Row>>,
    ) -> Result<Option<Alternative>, NatDefinitionElabError> {
        let mut builder = PatternBuilder::default();
        let fields_start = self.txn.lctx.len();
        let mut slots: Vec<Option<Expr>> = vec![None; discriminants.len()];
        for (w_idx, syntax) in patterns.iter().enumerate() {
            let column = prepended_count + w_idx;
            let mut expected = discriminants[column].type_.clone();
            for (earlier, pattern) in slots.iter().enumerate() {
                if let Some(pattern) = pattern
                    && let Some(position) = discriminants[earlier].parameter
                {
                    let Some(replaced) = replace_fvar(&expected, &parameters[position], pattern)
                    else {
                        return Ok(None);
                    };
                    expected = replaced;
                }
            }
            if let Some(spec) = written_index_specs.get(w_idx).and_then(Option::as_ref) {
                let mut refined_indices = Vec::with_capacity(spec.expected_indices.len());
                for idx_expr in &spec.expected_indices {
                    let mut expr = idx_expr.clone();
                    for (earlier, pattern) in slots.iter().enumerate() {
                        if let Some(pattern) = pattern
                            && let Some(position) = discriminants[earlier].parameter
                        {
                            let Some(replaced) =
                                replace_fvar(&expr, &parameters[position], pattern)
                            else {
                                return Ok(None);
                            };
                            expr = replaced;
                        }
                    }
                    refined_indices.push(expr);
                }
                // An earlier column's `_` is a metavariable to the pin until this pattern's
                // type decides it.
                let holes: Vec<FVarId> = patterns[..w_idx]
                    .iter()
                    .zip(&slots[prepended_count..])
                    .filter(|(earlier, _)| is_kind(earlier, &hole_kind()))
                    .filter_map(|(_, slot)| match slot.as_ref().map(Expr::node) {
                        Some(ExprNode::FVar { id })
                            if refined_indices.iter().any(|index| mentions(index, id)) =>
                        {
                            Some(id.clone())
                        }
                        _ => None,
                    })
                    .collect();
                let Some(IndexedPattern {
                    value: pattern,
                    indices: idx_patterns,
                    solved,
                }) = self.indexed_pattern(
                    &mut builder,
                    syntax,
                    &expected,
                    &wildcard(),
                    parameters,
                    discriminants,
                    &refined_indices,
                    &spec.prepended_cols,
                    &holes,
                )?
                else {
                    return Ok(None);
                };
                if idx_patterns.len() != spec.prepended_cols.len() {
                    return Ok(None);
                }
                for (&idx_col, idx_pat) in spec.prepended_cols.iter().zip(idx_patterns) {
                    if let Some(pos) = discriminants[idx_col].parameter
                        && !builder.refine_index(
                            self,
                            fields_start,
                            &parameters[pos],
                            &idx_pat,
                            &mut slots,
                        )?
                    {
                        return Ok(None);
                    }
                    slots[idx_col] = Some(idx_pat);
                }
                slots[column] = Some(pattern);
                for (hole, value) in &solved {
                    if !builder.solve_hole(self, fields_start, hole, value, &mut slots)? {
                        return Ok(None);
                    }
                }
            } else {
                // Prepared patterns are the rows the matrix actually compiled.
                // This context has no live provider; RHS replay is installed only
                // after all pattern binders have been reconstructed.
                let Some(pattern) = self.pattern(&mut builder, syntax, &expected, &wildcard())?
                else {
                    return Ok(None);
                };
                slots[column] = Some(pattern);
            }
        }
        // Mirror Lean's left-to-right pattern elaboration for prepended index
        // columns: any arm field appearing as a bare FVar in a prepended index
        // column is hoisted to the front of `builder.fields` (in index-column
        // order) when topologically valid.
        if prepended_count > 0 {
            let mut hoisted = Vec::new();
            for slot in &slots[..prepended_count] {
                if let Some(ExprNode::FVar { id }) = slot.as_ref().map(Expr::node)
                    && !hoisted.contains(id)
                    && builder.fields.iter().any(|(fid, _)| fid == id)
                {
                    hoisted.push(id.clone());
                }
            }
            if !hoisted.is_empty() {
                let mut reordered = Vec::with_capacity(builder.fields.len());
                for id in &hoisted {
                    if let Some(entry) = builder.fields.iter().find(|(fid, _)| fid == id) {
                        reordered.push(entry.clone());
                    }
                }
                for entry in &builder.fields {
                    if !hoisted.contains(&entry.0) {
                        reordered.push(entry.clone());
                    }
                }
                let valid = reordered.iter().enumerate().all(|(i, (id, _))| {
                    self.txn.lctx.find(id).is_some_and(|decl| {
                        !reordered[i + 1..]
                            .iter()
                            .any(|(later, _)| mentions(&decl.type_, later))
                    })
                });
                if valid {
                    builder.fields = reordered;
                }
            }
        }
        // Generalized dependent parameters become trailing variable patterns with
        // refined types (`expected[discr := pat]`) bound in the arm telescope.
        for column in (prepended_count + patterns.len())..discriminants.len() {
            let Some(pos) = discriminants[column].parameter else {
                return Ok(None);
            };
            let Some(orig_local) = self.txn.lctx.find(&parameters[pos]).cloned() else {
                return Ok(None);
            };
            let mut expected = discriminants[column].type_.clone();
            for (earlier, pattern) in slots.iter().enumerate() {
                if let Some(pattern) = pattern
                    && let Some(earlier_pos) = discriminants[earlier].parameter
                {
                    let Some(replaced) = replace_fvar(&expected, &parameters[earlier_pos], pattern)
                    else {
                        return Ok(None);
                    };
                    expected = replaced;
                }
            }
            let id = FVarId(self.fresh_name()?);
            let field_name = orig_local.user_name.clone();
            let shadowed_by_pattern = builder.fields.iter().any(|(fid, _)| {
                self.txn
                    .lctx
                    .find(fid)
                    .is_some_and(|local| local.user_name == field_name)
            }) || builder.named.iter().any(|(name, _, eq_name)| {
                name == &field_name || eq_name.as_ref() == Some(&field_name)
            });
            let lctx_name = if shadowed_by_pattern {
                self.fresh_inaccessible(&field_name)?
            } else {
                field_name.clone()
            };
            self.txn
                .lctx
                .add_param(id.clone(), lctx_name, expected, orig_local.binder_info);
            builder.fields.push((id.clone(), field_name));
            slots[column] = Some(Expr::fvar(id));
        }
        let mut elaborated = Vec::with_capacity(slots.len());
        for slot in slots {
            let Some(pat) = slot else {
                return Ok(None);
            };
            elaborated.push(pat);
        }
        let mut h_fields: Vec<Option<FVarId>> = vec![None; discriminants.len()];
        for (column, (discr, pattern)) in discriminants.iter().zip(&elaborated).enumerate() {
            let Some(h_name) = &discr.h_name else {
                continue;
            };
            let Some(pos) = discr.parameter else {
                return Ok(None);
            };
            if !self.txn.env.contains(&Name::from_components(["Eq"])) {
                return Ok(None);
            }
            let Some(u) = self.sort_level_of_type(&discr.type_)? else {
                return Ok(None);
            };
            let eq_ty = Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(Name::from_components(["Eq"]), vec![u]),
                        discr.type_.clone(),
                    ),
                    Expr::fvar(parameters[pos].clone()),
                ),
                pattern.clone(),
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
            h_fields[column] = Some(h_id);
        }
        let mut expected = result.clone();
        for (column, pattern) in elaborated.iter().enumerate() {
            if let Some(position) = discriminants[column].parameter {
                let Some(replaced) = replace_fvar(&expected, &parameters[position], pattern) else {
                    return Ok(None);
                };
                expected = replaced;
            }
        }
        // `x@p` and refined prepended index parameters: visible by their refined
        // values in the RHS (unless shadowed by a pattern variable) and inlined back.
        let mut lets = Vec::new();
        for column in 0..prepended_count {
            let Some(pos) = discriminants[column].parameter else {
                continue;
            };
            let Some(orig_local) = self.txn.lctx.find(&parameters[pos]).cloned() else {
                continue;
            };
            let shadowed = builder.fields.iter().any(|(fid, _)| {
                self.txn
                    .lctx
                    .find(fid)
                    .is_some_and(|local| local.user_name == orig_local.user_name)
            }) || builder.named.iter().any(|(name, _, eq_name)| {
                name == &orig_local.user_name || eq_name.as_ref() == Some(&orig_local.user_name)
            });
            if shadowed || orig_local.user_name.is_anonymous() {
                continue;
            }
            let value = elaborated[column].clone();
            let type_ = match self.known_type(&value)? {
                Some(type_) => type_,
                None => return Ok(None),
            };
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_let(id.clone(), orig_local.user_name, type_, value.clone());
            lets.push((id, value));
        }
        for (name, value, eq_name) in &builder.named {
            let id = FVarId(self.fresh_name()?);
            let type_ = match self.known_type(value)? {
                Some(type_) => type_,
                None => return Ok(None),
            };
            self.txn
                .lctx
                .add_let(id.clone(), name.clone(), type_.clone(), value.clone());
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
        let term = match recorded {
            Some(row) => match self.replay_equation_rhs(row, expected)? {
                Some(term) => term,
                None => return Ok(None),
            },
            None => {
                let result = self
                    .term(rhs, Some(expected))
                    .and_then(|term| self.finish(term));
                let Some(term) = super::macro_replay::capture_result(result)? else {
                    return Ok(None);
                };
                term
            }
        };
        let mut rhs = term.value;
        for (id, value) in lets.iter().rev() {
            let Some(replaced) = replace_fvar(&rhs, id, value) else {
                return Ok(None);
            };
            rhs = replaced;
        }
        if rhs.has_expr_mvar() || rhs.has_level_mvar() {
            return Ok(None);
        }
        let single_ident = matches!(patterns, [Syntax::Ident { .. }]);
        let mut patterns = Vec::new();
        for pattern in elaborated {
            let pattern = self.instantiate(&pattern)?;
            if pattern.has_expr_mvar() {
                return Ok(None);
            }
            patterns.push(pattern);
        }
        let mut fields = Vec::new();
        for (field, name) in &builder.fields {
            let mut local = self
                .txn
                .lctx
                .find(field)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            local.type_ = self.instantiate(&local.type_)?;
            if local.type_.has_expr_mvar() {
                return Ok(None);
            }
            // Anonymous pattern locals are inaccessible while the RHS is elaborated, but
            // the matcher and its equation binders retain the pin's original field name.
            local.user_name = name.clone();
            fields.push(local);
        }
        Ok(Some(Alternative {
            fields,
            patterns,
            single_ident,
            rhs,
            h_fields,
        }))
    }

    /// Expose `capture`'s pattern elaborator for inline `match` declared-matcher elaboration.
    pub(in crate::source) fn capture_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        syntax: &Syntax,
        expected: &Expr,
        name: &Name,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.pattern(builder, syntax, expected, name)
    }

    /// A pattern against `expected`: its value, with its variables added as locals.
    fn pattern(
        &mut self,
        builder: &mut PatternBuilder,
        syntax: &Syntax,
        expected: &Expr,
        name: &Name,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let paren = parser_kind(&["Term", "paren"]);
        let mut syntax = syntax;
        let mut aliases = Vec::new();
        let attach_aliases =
            |builder: &mut PatternBuilder, aliases: Vec<(Name, Option<Name>)>, value: &Expr| {
                for (alias, eq_name) in aliases.into_iter().rev() {
                    builder.named.push((alias, value.clone(), eq_name));
                }
            };
        loop {
            self.tick()?;
            if let Some([_, inner, _]) = node_args(syntax, &paren) {
                syntax = inner;
                continue;
            }
            if let Some((alias, eq_name, inner)) = super::super::patterns::named::parts(syntax)? {
                aliases.push((alias, eq_name));
                syntax = inner;
                continue;
            }
            if let Some((inner, ty_stx)) =
                super::super::patterns::named::typed_pattern_parts(syntax)?
            {
                if ty_stx.is_some()
                    && let Some(target_family) = self.inductive_family_of_type(expected)?
                {
                    let tags = crate::match_pattern::read(&self.txn.env)
                        .map_err(super::super::scope::executable::match_pattern_error)?;
                    if let Some(coerced) =
                        self.expand_coercion_pattern(syntax, expected, &target_family, &tags)?
                    {
                        let Some(value) = self.pattern(builder, &coerced, expected, name)? else {
                            return Ok(None);
                        };
                        attach_aliases(builder, aliases, &value);
                        return Ok(Some(value));
                    }
                }
                syntax = inner;
                continue;
            }
            if syntax.kind() == Some(&Name::from_components(["term-_"]))
                && let Some(target_family) = self.inductive_family_of_type(expected)?
            {
                let tags = crate::match_pattern::read(&self.txn.env)
                    .map_err(super::super::scope::executable::match_pattern_error)?;
                if let Some(coerced) =
                    self.expand_neg_coercion_pattern(syntax, expected, &target_family, &tags)?
                {
                    let Some(value) = self.pattern(builder, &coerced, expected, name)? else {
                        return Ok(None);
                    };
                    attach_aliases(builder, aliases, &value);
                    return Ok(Some(value));
                }
            }
            break;
        }
        let Some(value) = self.pattern_inner(builder, syntax, expected, name)? else {
            return Ok(None);
        };
        attach_aliases(builder, aliases, &value);
        Ok(Some(value))
    }

    fn pattern_inner(
        &mut self,
        builder: &mut PatternBuilder,
        syntax: &Syntax,
        expected: &Expr,
        name: &Name,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if is_kind(syntax, &hole_kind()) {
            return Ok(Some(builder.variable(
                self,
                name.clone(),
                expected.clone(),
                true,
            )?));
        }
        if let Syntax::Ident { val, .. } = syntax {
            if let Some(constructor) = self.pattern_constructor(val, expected)? {
                return self.constructor_pattern(builder, &constructor, &[], expected);
            }
            if let Some(value) = self.nested_indexed_ctor_pattern(builder, syntax, &[], expected)? {
                return Ok(Some(value));
            }
            if self.is_non_variable_pattern_ident(syntax, val)? {
                return Ok(None);
            }
            let erased = val.erase_macro_scopes();
            if erased.is_anonymous() || !erased.parent().is_anonymous() {
                return Ok(None);
            }
            return Ok(Some(builder.variable(
                self,
                val.clone(),
                expected.clone(),
                false,
            )?));
        }
        if is_decimal_numeral(syntax) {
            if self.is_nat(expected)? {
                let result = self.term(syntax, Some(expected.clone()));
                let Some(term) = super::macro_replay::capture_result(result)? else {
                    return Ok(None);
                };
                return Ok(Some(self.instantiate(&term.value)?));
            }
            let expected_whnf = self.whnf(expected)?;
            if matches!(
                expected_whnf.node(),
                ExprNode::Const { name, levels }
                    if *name == Name::from_components(["Int"]) && levels.is_empty()
            ) && let Some(n) = numeral(syntax)
            {
                let nat_expr = if n == 0 {
                    Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new())
                } else {
                    Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(n)))
                };
                return Ok(Some(Expr::app(
                    Expr::const_(Name::from_components(["Int", "ofNat"]), Vec::new()),
                    nat_expr,
                )));
            }
            return Ok(None);
        }
        if let Some([base, plus, offset]) = node_args(syntax, &Name::from_components(["term_+_"]))
            && matches!(plus, Syntax::Atom { val, .. } if val == "+")
            && let Some(offset) = numeral(offset)
        {
            if !self.is_nat(expected)? || offset > 4096 {
                return Ok(None);
            }
            let Some(base) = self.pattern(builder, base, expected, name)? else {
                return Ok(None);
            };
            let mut value = base.clone();
            for _ in 0..offset {
                self.tick()?;
                value = Expr::app(
                    Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
                    value,
                );
            }
            if let Some(written) = self.nat_add_lit_expr(&base, offset) {
                builder.offsets.push((value.clone(), written));
            }
            return Ok(Some(value));
        }
        if let Some([]) = node_args(syntax, &parser_kind(&["Term", "flnLitZero"]))
            .or_else(|| node_args(syntax, &parser_kind(&["Term", "flnIntLitZero"])))
        {
            if !self.is_nat(expected)? {
                return Ok(None);
            }
            return Ok(Some(Expr::const_(
                Name::from_components(["Nat", "zero"]),
                Vec::new(),
            )));
        }
        if let Some([inner]) = node_args(syntax, &parser_kind(&["Term", "flnOffsetSucc"])) {
            if !self.is_nat(expected)? {
                return Ok(None);
            }
            // `k + 2` is lowered to two of these around `k`, and a literal to one per unit.
            let (mut inner, mut offset) = (inner, 1u64);
            while let Some([next]) = node_args(inner, &parser_kind(&["Term", "flnOffsetSucc"])) {
                self.tick()?;
                (inner, offset) = (next, offset + 1);
            }
            let Some(base) = self.pattern(builder, inner, expected, name)? else {
                return Ok(None);
            };
            let mut value = base.clone();
            for _ in 0..offset {
                self.tick()?;
                value = Expr::app(
                    Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
                    value,
                );
            }
            if base.has_fvar()
                && let Some(written) = self.nat_add_lit_expr(&base, offset)
            {
                builder.offsets.push((value.clone(), written));
            }
            return Ok(Some(value));
        }
        if let Some([inner]) = node_args(syntax, &parser_kind(&["Term", "flnIntNatCast"])) {
            let expected = self.whnf(expected)?;
            if !matches!(
                expected.node(),
                ExprNode::Const { name, levels }
                    if *name == Name::from_components(["Int"]) && levels.is_empty()
            ) {
                return Ok(None);
            }
            let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
            let Some(value) = self.pattern(builder, inner, &nat, name)? else {
                return Ok(None);
            };
            return Ok(Some(Expr::app(
                Expr::const_(Name::from_components(["Int", "ofNat"]), Vec::new()),
                value,
            )));
        }
        if let Some([inner]) = node_args(syntax, &parser_kind(&["Term", "flnIntNegNatCast"])) {
            let expected = self.whnf(expected)?;
            if !matches!(
                expected.node(),
                ExprNode::Const { name, levels }
                    if *name == Name::from_components(["Int"]) && levels.is_empty()
            ) {
                return Ok(None);
            }
            let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
            let Some(value) = self.pattern(builder, inner, &nat, name)? else {
                return Ok(None);
            };
            return Ok(Some(Expr::app(
                Expr::const_(Name::from_components(["Int", "negSucc"]), Vec::new()),
                value,
            )));
        }
        let app = parser_kind(&["Term", "app"]);
        if let Some([head, arguments]) = node_args(syntax, &app) {
            let Some(arguments) = null_args(arguments) else {
                return Ok(None);
            };
            let arguments: Vec<&Syntax> = arguments.iter().collect();
            let constructor = match head {
                Syntax::Ident { val, .. } => self.pattern_constructor(val, expected)?,
                _ if is_kind(head, &parser_kind(&["Term", "dotIdent"])) => {
                    self.dotted_constructor(head, expected)?
                }
                _ => None,
            };
            if let Some(constructor) = constructor {
                return self.constructor_pattern(builder, &constructor, &arguments, expected);
            }
            return self.nested_indexed_ctor_pattern(builder, head, &arguments, expected);
        }
        if is_kind(syntax, &parser_kind(&["Term", "dotIdent"])) {
            if let Some(constructor) = self.dotted_constructor(syntax, expected)? {
                return self.constructor_pattern(builder, &constructor, &[], expected);
            }
            return self.nested_indexed_ctor_pattern(builder, syntax, &[], expected);
        }
        if let Some([open, items, close]) =
            node_args(syntax, &parser_kind(&["Term", "anonymousCtor"]))
            && matches!(open, Syntax::Atom { val, .. } if val == "⟨")
            && matches!(close, Syntax::Atom { val, .. } if val == "⟩")
        {
            let Some(items) = null_args(items).and_then(separated) else {
                return Ok(None);
            };
            let Some(constructor) = self.structure_constructor(expected)? else {
                return Ok(None);
            };
            return self.constructor_pattern(builder, &constructor, &items, expected);
        }
        if let Some([_, items, _]) = node_args(syntax, &parser_kind(&["Term", "tuple"])) {
            let Some([first, comma, rest]) = null_args(items) else {
                return Ok(None);
            };
            if !matches!(comma, Syntax::Atom { val, .. } if val == ",") {
                return Ok(None);
            }
            let Some(rest) = null_args(rest).and_then(separated) else {
                return Ok(None);
            };
            if rest.len() != 1 {
                return Ok(None);
            }
            let Some(constructor) =
                self.pattern_constructor(&Name::from_components(["Prod", "mk"]), expected)?
            else {
                return Ok(None);
            };
            return self.constructor_pattern(builder, &constructor, &[first, rest[0]], expected);
        }
        if let Some([left, cons, right]) = node_args(syntax, &Name::from_components(["term_::_"]))
            && matches!(cons, Syntax::Atom { val, .. } if val == "::")
        {
            let Some(constructor) =
                self.pattern_constructor(&Name::from_components(["List", "cons"]), expected)?
            else {
                return Ok(None);
            };
            return self.constructor_pattern(builder, &constructor, &[left, right], expected);
        }
        if let Some([open, items, close]) = node_args(syntax, &Name::from_components(["term[_]"]))
            && matches!(open, Syntax::Atom { val, .. } if val == "[")
            && matches!(close, Syntax::Atom { val, .. } if val == "]")
        {
            let Some(items) = null_args(items).and_then(separated) else {
                return Ok(None);
            };
            return self.list_pattern(builder, &items, expected);
        }
        Ok(None)
    }

    fn list_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        items: &[&Syntax],
        expected: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if items.is_empty() {
            let Some(nil) =
                self.pattern_constructor(&Name::from_components(["List", "nil"]), expected)?
            else {
                return Ok(None);
            };
            return self.constructor_pattern(builder, &nil, &[], expected);
        }
        let Some(cons) =
            self.pattern_constructor(&Name::from_components(["List", "cons"]), expected)?
        else {
            return Ok(None);
        };
        let Some((_, levels, params)) = self.constructor_instance(&cons, expected)? else {
            return Ok(None);
        };
        let Some(element) = params.first().cloned() else {
            return Ok(None);
        };
        let mut heads = Vec::with_capacity(items.len());
        for item in items {
            self.tick()?;
            let Some(head) =
                self.pattern(builder, item, &element, &Name::from_components(["head"]))?
            else {
                return Ok(None);
            };
            heads.push(head);
        }
        self.tick()?;
        let Some(nil) =
            self.pattern_constructor(&Name::from_components(["List", "nil"]), expected)?
        else {
            return Ok(None);
        };
        let Some(empty) = self.constructor_pattern(builder, &nil, &[], expected)? else {
            return Ok(None);
        };
        Ok(Some(heads.into_iter().rev().fold(empty, |tail, head| {
            [element.clone(), head, tail].into_iter().fold(
                Expr::const_(cons.base.name.clone(), levels.clone()),
                Expr::app,
            )
        })))
    }

    fn is_nat(&mut self, expected: &Expr) -> Result<bool, NatDefinitionElabError> {
        let type_ = self.whnf(expected)?;
        Ok(type_ == nat_type())
    }

    /// The inductive type `expected` is, with its levels, parameters, and indices.
    #[allow(clippy::type_complexity)]
    fn indexed_inductive_instance(
        &mut self,
        expected: &Expr,
    ) -> Result<
        Option<(
            fln_env::constants::InductiveVal,
            Vec<Level>,
            Vec<Expr>,
            Vec<Expr>,
        )>,
        NatDefinitionElabError,
    > {
        let type_ = self.whnf(expected)?;
        let mut args = Vec::new();
        let mut head = &type_;
        while let ExprNode::App { f, a } = head.node() {
            args.push(a.clone());
            head = f;
        }
        args.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(inductive)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        let num_params = inductive.num_params as usize;
        let num_indices = inductive.num_indices as usize;
        if args.len() != num_params + num_indices {
            return Ok(None);
        }
        let indices = args.split_off(num_params);
        Ok(Some((inductive, levels.clone(), args, indices)))
    }

    /// The inductive type `expected` is, with its levels and parameters, when it has no indices.
    fn inductive_instance(
        &mut self,
        expected: &Expr,
    ) -> Result<Option<Instance<fln_env::constants::InductiveVal>>, NatDefinitionElabError> {
        let Some((inductive, levels, params, indices)) =
            self.indexed_inductive_instance(expected)?
        else {
            return Ok(None);
        };
        if !indices.is_empty() {
            return Ok(None);
        }
        Ok(Some((inductive, levels, params)))
    }

    /// The constructor `name` resolves to, when it belongs to `expected`'s inductive family
    /// (allowing indexed inductives).
    fn indexed_pattern_constructor(
        &mut self,
        name: &Name,
        expected: &Expr,
    ) -> Result<Option<fln_env::constants::ConstructorVal>, NatDefinitionElabError> {
        let resolved = match self.resolve_source_name(name) {
            Ok(Some(resolved)) => resolved,
            _ if *name == Name::from_components(["true"]) => {
                Name::from_components(["Bool", "true"])
            }
            _ if *name == Name::from_components(["false"]) => {
                Name::from_components(["Bool", "false"])
            }
            _ => return Ok(None),
        };
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&resolved).cloned() else {
            return Ok(None);
        };
        Ok(self
            .indexed_inductive_instance(expected)?
            .filter(|(inductive, _, _, _)| inductive.base.name == constructor.induct)
            .map(|_| constructor))
    }

    fn indexed_dotted_constructor(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<Option<fln_env::constants::ConstructorVal>, NatDefinitionElabError> {
        let Some([_, Syntax::Ident { val, .. }]) =
            node_args(syntax, &parser_kind(&["Term", "dotIdent"]))
        else {
            return Ok(None);
        };
        let Some((inductive, _, _, _)) = self.indexed_inductive_instance(expected)? else {
            return Ok(None);
        };
        let name = inductive.base.name.append_core(val);
        match self.txn.env.find(&name).cloned() {
            Some(ConstantInfo::Ctor(constructor)) => Ok(Some(constructor)),
            _ => Ok(None),
        }
    }

    /// Whether `syntax` (after stripping parens and `x@p` aliases) is a plain
    /// hole `_` or non-constructor variable identifier at `expected`.
    pub(in crate::source) fn is_simple_var_or_hole_pattern(
        &mut self,
        mut syntax: &Syntax,
        expected: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let paren = parser_kind(&["Term", "paren"]);
        loop {
            self.tick()?;
            if let Some([_, inner, _]) = node_args(syntax, &paren) {
                syntax = inner;
                continue;
            }
            if let Some((_, _, inner)) = super::super::patterns::named::parts(syntax)? {
                syntax = inner;
                continue;
            }
            break;
        }
        if is_kind(syntax, &hole_kind()) {
            return Ok(true);
        }
        if let Syntax::Ident { val, .. } = syntax {
            if self.indexed_pattern_constructor(val, expected)?.is_some() {
                return Ok(false);
            }
            if self.is_non_variable_pattern_ident(syntax, val)? {
                return Ok(false);
            }
            let erased = val.erase_macro_scopes();
            return Ok(!erased.is_anonymous() && erased.parent().is_anonymous());
        }
        Ok(false)
    }

    fn collect_index_pattern_fvars(
        &mut self,
        expr: &Expr,
        parameters: &[FVarId],
        written_positions: &[usize],
        written: usize,
        prepended_indices: &[usize],
        out: &mut Vec<usize>,
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if let ExprNode::FVar { id } = expr.node() {
            // An earlier written column supplies this index's pattern itself.
            if written_positions[..written]
                .iter()
                .any(|&position| &parameters[position] == id)
            {
                return Ok(true);
            }
            if let Some(idx_pos) = parameters.iter().position(|p| p == id)
                && !written_positions.contains(&idx_pos)
                && !out.contains(&idx_pos)
            {
                if !prepended_indices.contains(&idx_pos) {
                    out.push(idx_pos);
                }
                return Ok(true);
            }
            return Ok(false);
        }
        if closed_nat_index(&self.txn.env, expr).is_some() {
            return Ok(true);
        }
        let ctor_app = match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, expr) {
            Some(app) => app,
            None => {
                let reduced = self.whnf(expr)?;
                if reduced == *expr {
                    return Ok(false);
                }
                if matches!(reduced.node(), ExprNode::FVar { .. }) {
                    return self.collect_index_pattern_fvars(
                        &reduced,
                        parameters,
                        written_positions,
                        written,
                        prepended_indices,
                        out,
                    );
                }
                let Some(app) =
                    crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                else {
                    return Ok(false);
                };
                app
            }
        };
        for field in &ctor_app.fields {
            if !self.collect_index_pattern_fvars(
                field,
                parameters,
                written_positions,
                written,
                prepended_indices,
                out,
            )? {
                return Ok(false);
            }
        }
        for param in &ctor_app.params {
            if written_positions
                .iter()
                .chain(prepended_indices.iter())
                .chain(out.iter())
                .any(|&p| mentions(param, &parameters[p]))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn unify_index_pattern_expr(
        &mut self,
        expected_idx: &Expr,
        ctor_idx: &Expr,
        param_to_slot: &[(FVarId, usize)],
        out_slots: &mut [Option<Expr>],
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if let Some(equal) = compare_nat_indices(&self.txn.env, expected_idx, ctor_idx) {
            return Ok(equal);
        }
        if let ExprNode::FVar { id } = expected_idx.node()
            && let Some(&(_, slot_idx)) = param_to_slot.iter().find(|(p, _)| p == id)
        {
            if out_slots[slot_idx].is_some() {
                return Ok(false);
            }
            out_slots[slot_idx] = Some(ctor_idx.clone());
            return Ok(true);
        }
        let exp_ctor =
            match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, expected_idx) {
                Some(app) => Some(app),
                None => {
                    let reduced = self.whnf(expected_idx)?;
                    if reduced != *expected_idx {
                        if let ExprNode::FVar { id } = reduced.node()
                            && let Some(&(_, slot_idx)) =
                                param_to_slot.iter().find(|(p, _)| p == id)
                        {
                            if out_slots[slot_idx].is_some() {
                                return Ok(false);
                            }
                            out_slots[slot_idx] = Some(ctor_idx.clone());
                            return Ok(true);
                        }
                        crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                    } else {
                        None
                    }
                }
            };
        let ctor_app = match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, ctor_idx) {
            Some(app) => Some(app),
            None => {
                let reduced = self.whnf(ctor_idx)?;
                if reduced != *ctor_idx {
                    crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                } else {
                    None
                }
            }
        };
        if let (Some(c1), Some(c2)) = (exp_ctor, ctor_app) {
            if c1.ctor.base.name != c2.ctor.base.name || c1.fields.len() != c2.fields.len() {
                return Ok(false);
            }
            for (f1, f2) in c1.fields.iter().zip(&c2.fields) {
                if !self.unify_index_pattern_expr(f1, f2, param_to_slot, out_slots)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(expected_idx == ctor_idx)
    }

    fn unify_indexed_ctor_indices(
        &mut self,
        expected_indices: &[Expr],
        ctor_indices: &[Expr],
        parameters: &[FVarId],
        discriminants: &[crate::source::matcher::Discriminant],
        idx_cols: &[usize],
        holes: &[FVarId],
    ) -> Result<Option<IndexSolution>, NatDefinitionElabError> {
        if expected_indices.len() != ctor_indices.len() {
            return Ok(None);
        }
        let mut param_to_slot = Vec::with_capacity(idx_cols.len() + holes.len());
        for (slot_idx, &idx_col) in idx_cols.iter().enumerate() {
            let Some(pos) = discriminants[idx_col].parameter else {
                return Ok(None);
            };
            param_to_slot.push((parameters[pos].clone(), slot_idx));
        }
        for hole in holes {
            param_to_slot.push((hole.clone(), param_to_slot.len()));
        }
        let mut out_slots: Vec<Option<Expr>> = vec![None; param_to_slot.len()];
        for (exp_i, ctor_i) in expected_indices.iter().zip(ctor_indices) {
            if !self.unify_index_pattern_expr(exp_i, ctor_i, &param_to_slot, &mut out_slots)? {
                return Ok(None);
            }
        }
        let solved = holes
            .iter()
            .cloned()
            .zip(out_slots.split_off(idx_cols.len()))
            .filter_map(|(hole, value)| value.map(|value| (hole, value)))
            .collect();
        let mut resolved = Vec::with_capacity(out_slots.len());
        for slot in out_slots {
            let Some(expr) = slot else {
                return Ok(None);
            };
            resolved.push(expr);
        }
        Ok(Some((resolved, solved)))
    }

    /// Elaborate a top-level pattern for an indexed inductive discriminant, returning
    /// both the elaborated pattern and the resolved prepended-index expressions.
    #[allow(clippy::too_many_arguments)]
    fn indexed_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        mut syntax: &Syntax,
        expected: &Expr,
        name: &Name,
        parameters: &[FVarId],
        discriminants: &[crate::source::matcher::Discriminant],
        expected_indices: &[Expr],
        idx_cols: &[usize],
        holes: &[FVarId],
    ) -> Result<Option<IndexedPattern>, NatDefinitionElabError> {
        self.tick()?;
        let paren = parser_kind(&["Term", "paren"]);
        let mut aliases = Vec::new();
        loop {
            self.tick()?;
            if let Some([_, inner, _]) = node_args(syntax, &paren) {
                syntax = inner;
                continue;
            }
            if let Some((alias, eq_name, inner)) = super::super::patterns::named::parts(syntax)? {
                aliases.push((alias, eq_name));
                syntax = inner;
                continue;
            }
            break;
        }
        let pattern_name = aliases.last().map(|(alias, _)| alias).unwrap_or(name);
        let Some(pattern) = self.indexed_pattern_inner(
            builder,
            syntax,
            expected,
            pattern_name,
            parameters,
            discriminants,
            expected_indices,
            idx_cols,
            holes,
        )?
        else {
            return Ok(None);
        };
        for (alias, eq_name) in aliases.into_iter().rev() {
            builder.named.push((alias, pattern.value.clone(), eq_name));
        }
        Ok(Some(pattern))
    }

    #[allow(clippy::too_many_arguments)]
    fn indexed_pattern_inner(
        &mut self,
        builder: &mut PatternBuilder,
        syntax: &Syntax,
        expected: &Expr,
        name: &Name,
        parameters: &[FVarId],
        discriminants: &[crate::source::matcher::Discriminant],
        expected_indices: &[Expr],
        idx_cols: &[usize],
        holes: &[FVarId],
    ) -> Result<Option<IndexedPattern>, NatDefinitionElabError> {
        self.tick()?;
        let unbound_index_params: Vec<FVarId> = idx_cols
            .iter()
            .filter_map(|&idx_col| discriminants[idx_col].parameter)
            .map(|pos| parameters[pos].clone())
            .chain(holes.iter().cloned())
            .collect();
        // Wildcard or variable pattern on an indexed inductive: bind fresh index variables
        // first, then bind the value at the refined indexed type.
        let wildcard_or_var = if is_kind(syntax, &hole_kind()) {
            Some((name.clone(), true))
        } else if let Syntax::Ident { val, .. } = syntax {
            if let Some(constructor) = self.indexed_pattern_constructor(val, expected)? {
                let Some((value, ctor_indices)) = self.indexed_constructor_pattern(
                    builder,
                    &constructor,
                    &[],
                    expected,
                    &unbound_index_params,
                )?
                else {
                    return Ok(None);
                };
                let Some((indices, solved)) = self.unify_indexed_ctor_indices(
                    expected_indices,
                    &ctor_indices,
                    parameters,
                    discriminants,
                    idx_cols,
                    holes,
                )?
                else {
                    return Ok(None);
                };
                return Ok(Some(IndexedPattern {
                    value,
                    indices,
                    solved,
                }));
            }
            if self.is_non_variable_pattern_ident(syntax, val)? {
                return Ok(None);
            }
            let erased = val.erase_macro_scopes();
            if erased.is_anonymous() || !erased.parent().is_anonymous() {
                return Ok(None);
            }
            Some((val.clone(), false))
        } else {
            None
        };
        if let Some((var_name, inaccessible)) = wildcard_or_var {
            let mut idx_exprs = Vec::with_capacity(idx_cols.len());
            for &idx_col in idx_cols {
                let Some(idx_pos) = discriminants[idx_col].parameter else {
                    return Ok(None);
                };
                let orig_name = self
                    .txn
                    .lctx
                    .find(&parameters[idx_pos])
                    .map(|local| local.user_name.clone())
                    .unwrap_or_else(wildcard);
                let mut idx_type = discriminants[idx_col].type_.clone();
                for (&prev_col, prev_val) in idx_cols.iter().zip(&idx_exprs) {
                    if let Some(prev_pos) = discriminants[prev_col].parameter {
                        let Some(replaced) =
                            replace_fvar(&idx_type, &parameters[prev_pos], prev_val)
                        else {
                            return Ok(None);
                        };
                        idx_type = replaced;
                    }
                }
                let idx_var = builder.variable(self, orig_name, idx_type, true)?;
                idx_exprs.push(idx_var);
            }
            let mut refined_expected = expected.clone();
            for (&idx_col, idx_val) in idx_cols.iter().zip(&idx_exprs) {
                if let Some(idx_pos) = discriminants[idx_col].parameter {
                    let Some(replaced) =
                        replace_fvar(&refined_expected, &parameters[idx_pos], idx_val)
                    else {
                        return Ok(None);
                    };
                    refined_expected = replaced;
                }
            }
            let var = builder.variable(self, var_name, refined_expected, inaccessible)?;
            return Ok(Some(IndexedPattern {
                value: var,
                indices: idx_exprs,
                solved: Vec::new(),
            }));
        }
        let app = parser_kind(&["Term", "app"]);
        if let Some([head, arguments]) = node_args(syntax, &app) {
            let Some(arguments) = null_args(arguments) else {
                return Ok(None);
            };
            let constructor = match head {
                Syntax::Ident { val, .. } => self.indexed_pattern_constructor(val, expected)?,
                _ if is_kind(head, &parser_kind(&["Term", "dotIdent"])) => {
                    self.indexed_dotted_constructor(head, expected)?
                }
                _ => None,
            };
            let Some(constructor) = constructor else {
                return Ok(None);
            };
            let arguments: Vec<&Syntax> = arguments.iter().collect();
            let Some((value, ctor_indices)) = self.indexed_constructor_pattern(
                builder,
                &constructor,
                &arguments,
                expected,
                &unbound_index_params,
            )?
            else {
                return Ok(None);
            };
            let Some((indices, solved)) = self.unify_indexed_ctor_indices(
                expected_indices,
                &ctor_indices,
                parameters,
                discriminants,
                idx_cols,
                holes,
            )?
            else {
                return Ok(None);
            };
            return Ok(Some(IndexedPattern {
                value,
                indices,
                solved,
            }));
        }
        if is_kind(syntax, &parser_kind(&["Term", "dotIdent"])) {
            let Some(constructor) = self.indexed_dotted_constructor(syntax, expected)? else {
                return Ok(None);
            };
            let Some((value, ctor_indices)) = self.indexed_constructor_pattern(
                builder,
                &constructor,
                &[],
                expected,
                &unbound_index_params,
            )?
            else {
                return Ok(None);
            };
            let Some((indices, solved)) = self.unify_indexed_ctor_indices(
                expected_indices,
                &ctor_indices,
                parameters,
                discriminants,
                idx_cols,
                holes,
            )?
            else {
                return Ok(None);
            };
            return Ok(Some(IndexedPattern {
                value,
                indices,
                solved,
            }));
        }
        Ok(None)
    }

    fn nested_indexed_ctor_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        head: &Syntax,
        arguments: &[&Syntax],
        expected: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some((inductive, _, _, expected_indices)) =
            self.indexed_inductive_instance(expected)?
        else {
            return Ok(None);
        };
        if inductive.num_indices == 0 || expected_indices.iter().any(Expr::has_fvar) {
            return Ok(None);
        }
        let constructor = match head {
            Syntax::Ident { val, .. } => self.indexed_pattern_constructor(val, expected)?,
            _ if is_kind(head, &parser_kind(&["Term", "dotIdent"])) => {
                self.indexed_dotted_constructor(head, expected)?
            }
            _ => None,
        };
        let Some(constructor) = constructor else {
            return Ok(None);
        };
        let Some((value, ctor_indices)) =
            self.indexed_constructor_pattern(builder, &constructor, arguments, expected, &[])?
        else {
            return Ok(None);
        };
        if self
            .unify_indexed_ctor_indices(&expected_indices, &ctor_indices, &[], &[], &[], &[])?
            .is_none()
        {
            return Ok(None);
        }
        Ok(Some(value))
    }

    fn ground_indices_equal(&mut self, a: &Expr, b: &Expr) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if a == b {
            return Ok(true);
        }
        if let Some(equal) = compare_nat_indices(&self.txn.env, a, b) {
            return Ok(equal);
        }
        let c1 = match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, a) {
            Some(app) => Some(app),
            None => {
                let reduced = self.whnf(a)?;
                if reduced != *a {
                    crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                } else {
                    None
                }
            }
        };
        let c2 = match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, b) {
            Some(app) => Some(app),
            None => {
                let reduced = self.whnf(b)?;
                if reduced != *b {
                    crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                } else {
                    None
                }
            }
        };
        let (Some(c1), Some(c2)) = (c1, c2) else {
            return Ok(false);
        };
        if c1.ctor.base.name != c2.ctor.base.name || c1.fields.len() != c2.fields.len() {
            return Ok(false);
        }
        for (f1, f2) in c1.fields.iter().zip(&c2.fields) {
            if !self.ground_indices_equal(f1, f2)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn unify_ground_index_fields(
        &mut self,
        expected_idx: &Expr,
        ctor_idx: &Expr,
        temp_fields: &[FVarId],
        unbound_index_params: &[FVarId],
        solved: &mut [Option<Expr>],
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if let Some(equal) = compare_nat_indices(&self.txn.env, expected_idx, ctor_idx) {
            return Ok(equal);
        }
        if let ExprNode::FVar { id } = ctor_idx.node()
            && let Some(pos) = temp_fields.iter().position(|f| f == id)
        {
            if unbound_index_params
                .iter()
                .any(|param| mentions(expected_idx, param))
            {
                return Ok(true);
            }
            if let Some(existing) = solved[pos].clone() {
                return self.ground_indices_equal(&existing, expected_idx);
            }
            solved[pos] = Some(expected_idx.clone());
            return Ok(true);
        }
        let exp_ctor =
            match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, expected_idx) {
                Some(app) => Some(app),
                None => {
                    let reduced = self.whnf(expected_idx)?;
                    if reduced != *expected_idx {
                        crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                    } else {
                        None
                    }
                }
            };
        let ctor_app = match crate::source::matcher::non_indexed_ctor_app(&self.txn.env, ctor_idx) {
            Some(app) => Some(app),
            None => {
                let reduced = self.whnf(ctor_idx)?;
                if reduced != *ctor_idx {
                    if let ExprNode::FVar { id } = reduced.node()
                        && let Some(pos) = temp_fields.iter().position(|f| f == id)
                    {
                        if unbound_index_params
                            .iter()
                            .any(|param| mentions(expected_idx, param))
                        {
                            return Ok(true);
                        }
                        if let Some(existing) = solved[pos].clone() {
                            return self.ground_indices_equal(&existing, expected_idx);
                        }
                        solved[pos] = Some(expected_idx.clone());
                        return Ok(true);
                    }
                    crate::source::matcher::non_indexed_ctor_app(&self.txn.env, &reduced)
                } else {
                    None
                }
            }
        };
        if let (Some(c1), Some(c2)) = (exp_ctor, ctor_app) {
            if c1.ctor.base.name != c2.ctor.base.name || c1.fields.len() != c2.fields.len() {
                return Ok(false);
            }
            for (f1, f2) in c1.fields.iter().zip(&c2.fields) {
                if !self.unify_ground_index_fields(
                    f1,
                    f2,
                    temp_fields,
                    unbound_index_params,
                    solved,
                )? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(true)
    }

    fn pre_solve_ctor_fields_from_indices(
        &mut self,
        constructor: &fln_env::constants::ConstructorVal,
        levels: &[Level],
        params: &[Expr],
        expected_indices: &[Expr],
        unbound_index_params: &[FVarId],
    ) -> Result<Vec<Option<Expr>>, NatDefinitionElabError> {
        let num_fields = constructor.num_fields as usize;
        let empty = vec![None; num_fields];
        if expected_indices.is_empty() {
            return Ok(empty);
        }
        let checkpoint = self.txn.lctx.len();
        let result = (|| -> Result<Vec<Option<Expr>>, NatDefinitionElabError> {
            let mut type_ = self.instantiate_params(
                &constructor.base.type_,
                &constructor.base.level_params,
                levels,
            )?;
            for param in params {
                if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                    type_ = self.whnf(&type_)?;
                }
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    return Ok(vec![None; num_fields]);
                };
                type_ = self.substitute(body, param)?;
            }
            let mut temp_fields = Vec::with_capacity(num_fields);
            for _ in 0..num_fields {
                if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                    type_ = self.whnf(&type_)?;
                }
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = type_.node()
                else {
                    return Ok(vec![None; num_fields]);
                };
                let (bname, bty, body, binfo) = (
                    binder_name.clone(),
                    binder_type.clone(),
                    body.clone(),
                    *binder_info,
                );
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(id.clone(), bname, bty, binfo);
                type_ = self.substitute(&body, &Expr::fvar(id.clone()))?;
                temp_fields.push(id);
            }
            let Some((_, _, _, ctor_indices)) = self.indexed_inductive_instance(&type_)? else {
                return Ok(vec![None; num_fields]);
            };
            if ctor_indices.len() != expected_indices.len() {
                return Ok(vec![None; num_fields]);
            }
            let mut solved = vec![None; num_fields];
            for (exp_i, ctor_i) in expected_indices.iter().zip(&ctor_indices) {
                if !self.unify_ground_index_fields(
                    exp_i,
                    ctor_i,
                    &temp_fields,
                    unbound_index_params,
                    &mut solved,
                )? {
                    return Ok(vec![None; num_fields]);
                }
            }
            Ok(solved)
        })();
        self.txn.lctx.truncate(checkpoint);
        result
    }

    fn indexed_constructor_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        constructor: &fln_env::constants::ConstructorVal,
        arguments: &[&Syntax],
        expected: &Expr,
        unbound_index_params: &[FVarId],
    ) -> Result<Option<(Expr, Vec<Expr>)>, NatDefinitionElabError> {
        let Some((inductive, levels, params, expected_indices)) =
            self.indexed_inductive_instance(expected)?
        else {
            return Ok(None);
        };
        if constructor.induct != inductive.base.name {
            return Ok(None);
        }
        let pre_solved = self.pre_solve_ctor_fields_from_indices(
            constructor,
            &levels,
            &params,
            &expected_indices,
            unbound_index_params,
        )?;
        let mut type_ = self.instantiate_params(
            &constructor.base.type_,
            &constructor.base.level_params,
            &levels,
        )?;
        let mut value = Expr::const_(constructor.base.name.clone(), levels);
        let mut remaining = arguments.iter();
        for param in &params {
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE {
                body, binder_info, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if !take_parameter_argument(*binder_info, &mut remaining) {
                return Ok(None);
            }
            type_ = self.substitute(body, param)?;
            value = Expr::app(value, param.clone());
        }
        for pre_val_opt in &pre_solved {
            self.tick()?;
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = type_.node()
            else {
                return Ok(None);
            };
            let (binder_name, binder_type, body) =
                (binder_name.clone(), binder_type.clone(), body.clone());
            let field = if *binder_info == BinderInfo::Default {
                let Some(argument) = remaining.next() else {
                    return Ok(None);
                };
                if is_kind(argument, &hole_kind())
                    && let Some(pre_val) = pre_val_opt
                {
                    pre_val.clone()
                } else {
                    match self.pattern(builder, argument, &binder_type, &binder_name)? {
                        Some(field) => field,
                        None => return Ok(None),
                    }
                }
            } else if let Some(pre_val) = pre_val_opt {
                pre_val.clone()
            } else {
                builder.variable(self, binder_name, binder_type, true)?
            };
            type_ = self.substitute(&body, &field)?;
            value = Expr::app(value, field);
        }
        if remaining.next().is_some() {
            return Ok(None);
        }
        let Some((result_ind, _, _, ctor_indices)) = self.indexed_inductive_instance(&type_)?
        else {
            return Ok(None);
        };
        if result_ind.base.name != inductive.base.name {
            return Ok(None);
        }
        Ok(Some((value, ctor_indices)))
    }

    fn constructor_instance(
        &mut self,
        constructor: &fln_env::constants::ConstructorVal,
        expected: &Expr,
    ) -> Result<Option<Instance<Expr>>, NatDefinitionElabError> {
        let Some((inductive, levels, params)) = self.inductive_instance(expected)? else {
            return Ok(None);
        };
        if constructor.induct != inductive.base.name {
            return Ok(None);
        }
        let type_ = self.instantiate_params(
            &constructor.base.type_,
            &constructor.base.level_params,
            &levels,
        )?;
        Ok(Some((type_, levels, params)))
    }

    /// The constructor `name` resolves to, when it is one of `expected`'s.
    fn pattern_constructor(
        &mut self,
        name: &Name,
        expected: &Expr,
    ) -> Result<Option<fln_env::constants::ConstructorVal>, NatDefinitionElabError> {
        let resolved = match self.resolve_source_name(name) {
            Ok(Some(resolved)) => resolved,
            // `true` and `false` are `Bool`'s, as a term reads them (`Context::atom`).
            _ if *name == Name::from_components(["true"]) => {
                Name::from_components(["Bool", "true"])
            }
            _ if *name == Name::from_components(["false"]) => {
                Name::from_components(["Bool", "false"])
            }
            _ => return Ok(None),
        };
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&resolved).cloned() else {
            return Ok(None);
        };
        Ok(self
            .inductive_instance(expected)?
            .filter(|(inductive, _, _)| inductive.base.name == constructor.induct)
            .map(|_| constructor))
    }

    /// Whether a bare identifier resolves to a constructor (e.g. of an indexed or different
    /// inductive) or a `@[match_pattern]` definition rather than a pattern variable
    /// (`Lean/Elab/PatternVar.lean:344-357`). Capture must refuse rather than silently
    /// misreading a pattern alias like `@[match_pattern] def yellowString` as a wildcard binder.
    fn is_non_variable_pattern_ident(
        &mut self,
        syntax: &Syntax,
        name: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        let erased = name.erase_macro_scopes();
        if scope::components(&erased).is_err() {
            return Ok(false);
        }
        if !name.has_macro_scopes() && self.txn.lctx.find_by_user_name(name).is_some() {
            return Ok(false);
        }
        let tags = crate::match_pattern::read(&self.txn.env)
            .map_err(scope::executable::match_pattern_error)?;
        let resolved = self.resolve_source_candidates(name)?;
        match resolved {
            Ok(Some(resolved))
                if matches!(self.txn.env.find(&resolved), Some(ConstantInfo::Ctor(_)))
                    || tags.contains(&resolved) =>
            {
                return Ok(true);
            }
            Err(candidates)
                if candidates.iter().any(|candidate| {
                    matches!(self.txn.env.find(candidate), Some(ConstantInfo::Ctor(_)))
                        || tags.contains(candidate)
                }) =>
            {
                return Ok(true);
            }
            _ => {}
        }
        if let Syntax::Ident { preresolved, .. } = syntax {
            for entry in preresolved {
                self.tick()?;
                if let fln_syntax::tree::Preresolved::Decl {
                    name: candidate,
                    fields,
                } = entry
                    && fields.is_empty()
                    && (matches!(self.txn.env.find(candidate), Some(ConstantInfo::Ctor(_)))
                        || tags.contains(candidate))
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn dotted_constructor(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<Option<fln_env::constants::ConstructorVal>, NatDefinitionElabError> {
        let Some([_, Syntax::Ident { val, .. }]) =
            node_args(syntax, &parser_kind(&["Term", "dotIdent"]))
        else {
            return Ok(None);
        };
        let Some((inductive, _, _)) = self.inductive_instance(expected)? else {
            return Ok(None);
        };
        let name = inductive.base.name.append_core(val);
        match self.txn.env.find(&name).cloned() {
            Some(ConstantInfo::Ctor(constructor)) => Ok(Some(constructor)),
            _ => Ok(None),
        }
    }

    fn structure_constructor(
        &mut self,
        expected: &Expr,
    ) -> Result<Option<fln_env::constants::ConstructorVal>, NatDefinitionElabError> {
        let Some((inductive, _, _)) = self.inductive_instance(expected)? else {
            return Ok(None);
        };
        let [constructor] = inductive.ctors.as_slice() else {
            return Ok(None);
        };
        match self.txn.env.find(constructor).cloned() {
            Some(ConstantInfo::Ctor(constructor)) => Ok(Some(constructor)),
            _ => Ok(None),
        }
    }

    /// `C a₁ … aₙ` against `expected`: the parameters from the type, a written argument for
    /// each explicit field and a variable for each other.
    fn constructor_pattern(
        &mut self,
        builder: &mut PatternBuilder,
        constructor: &fln_env::constants::ConstructorVal,
        arguments: &[&Syntax],
        expected: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some((mut type_, levels, params)) = self.constructor_instance(constructor, expected)?
        else {
            return Ok(None);
        };
        let mut value = Expr::const_(constructor.base.name.clone(), levels);
        let mut remaining = arguments.iter();
        for param in &params {
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE {
                body, binder_info, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if !take_parameter_argument(*binder_info, &mut remaining) {
                return Ok(None);
            }
            type_ = self.substitute(body, param)?;
            value = Expr::app(value, param.clone());
        }
        for _ in 0..constructor.num_fields {
            self.tick()?;
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = type_.node()
            else {
                return Ok(None);
            };
            let (binder_name, binder_type, body) =
                (binder_name.clone(), binder_type.clone(), body.clone());
            let mut for_domain = None;
            let field = if *binder_info == BinderInfo::Default {
                let Some(argument) = remaining.next() else {
                    return Ok(None);
                };
                let Some(field) = self.pattern(builder, argument, &binder_type, &binder_name)?
                else {
                    return Ok(None);
                };
                // A written offset is compiled as a successor pattern, but
                // later fields (e.g. the proof in Fin.mk) retain its source
                // spelling in their types. An explicit Nat.succ stays one.
                let offset = is_kind(argument, &parser_kind(&["Term", "flnOffsetSucc"]))
                    || matches!(node_args(argument, &Name::from_components(["term_+_"])),
                        Some([_, _, k]) if numeral(k) == Some(1));
                if offset && body.has_loose_bvars() {
                    for_domain = self.nat_add_one_expr(&field);
                } else if is_kind(argument, &parser_kind(&["Term", "flnIntNatCast"]))
                    && body.has_loose_bvars()
                {
                    for_domain = self.int_nat_cast_expr(&field);
                } else if is_kind(argument, &parser_kind(&["Term", "flnIntNegNatCast"]))
                    && body.has_loose_bvars()
                {
                    for_domain = self.int_neg_nat_cast_expr(&field);
                }
                field
            } else {
                builder.variable(self, binder_name, binder_type, true)?
            };
            type_ = self.substitute(&body, for_domain.as_ref().unwrap_or(&field))?;
            value = Expr::app(value, field);
        }
        if remaining.next().is_some() {
            return Ok(None);
        }
        Ok(Some(value))
    }

    fn close_fields(
        &mut self,
        fields: &[LocalDecl],
        body: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut body = body;
        for local in fields.iter().rev() {
            self.tick()?;
            body = Expr::lam(
                local.user_name.clone(),
                local.type_.clone(),
                body.abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }
        Ok(body)
    }

    fn close_parameters(
        &mut self,
        parameters: &[FVarId],
        body: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut body = body;
        for id in parameters.iter().rev() {
            self.tick()?;
            let local = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            body = Expr::lam(
                local.user_name,
                local.type_,
                body.abstract_fvar(id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        if body.has_fvar() || body.has_loose_bvars() {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(body)
    }

    /// The matcher's cache key, up to what `Expr.eqv` ignores: the parts closed over the
    /// parameters they mention, binder names erased, universe parameters by first use.
    fn shape_key(
        &mut self,
        parameters: &[FVarId],
        parts: Vec<Expr>,
        level_params: &[Name],
    ) -> Result<Expr, NatDefinitionElabError> {
        let body = pack(parts);
        let used: Vec<FVarId> = parameters
            .iter()
            .filter(|id| mentions(&body, id))
            .cloned()
            .collect();
        let mut closed = body;
        for id in used.iter().rev() {
            let local = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            closed = Expr::lam(
                Name::anonymous(),
                local.type_,
                closed
                    .abstract_fvar(id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }
        if closed.has_fvar() {
            // A parameter's type mentions an unused parameter: close over every parameter.
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(erase_names(&closed, level_params))
    }
}

#[derive(Default)]
pub(in crate::source) struct PatternBuilder {
    pub fields: Vec<(FVarId, Name)>,
    pub named: Vec<(Name, Expr, Option<Name>)>,
    /// Each `e + k` pattern as its constructor form and as the sum it was written as, the inner
    /// ones first.
    pub offsets: Vec<(Expr, Expr)>,
}

impl PatternBuilder {
    /// In `⟨i+1, h⟩, cons x xs` the second column solves the length in
    /// the first column's bound proof. Refine the pattern and its locals
    /// together, before the RHS can use either the proof or a named pattern.
    fn refine_index(
        &mut self,
        cx: &mut Context,
        start: usize,
        index: &FVarId,
        value: &Expr,
        slots: &mut [Option<Expr>],
    ) -> Result<bool, NatDefinitionElabError> {
        let refine = |expr: &mut Expr| -> Result<(), NatDefinitionElabError> {
            if mentions(expr, index) {
                *expr = replace_fvar(expr, index, value)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            }
            Ok(())
        };
        for pattern in slots.iter_mut().flatten() {
            refine(pattern)?;
        }
        for (_, alias, _) in &mut self.named {
            refine(alias)?;
        }
        for (value, written) in &mut self.offsets {
            refine(value)?;
            refine(written)?;
        }
        let Some(locals) = cx.txn.lctx.decls().get(start..) else {
            return Ok(false);
        };
        if !locals.iter().any(|d| mentions(&d.type_, index)) {
            return Ok(true);
        }
        if locals.len() != self.fields.len() {
            return Ok(false);
        }
        let mut pending = Vec::with_capacity(locals.len());
        for (local, (id, name)) in locals.iter().zip(&self.fields) {
            if &local.id != id || local.value.is_some() {
                return Ok(false);
            }
            let mut local = local.clone();
            refine(&mut local.type_)?;
            pending.push((local, name.clone()));
        }
        // A later constructor field may now precede a proof that depends on
        // it. Preserve written order among available binders and distinguish
        // the inaccessible elaboration names from the public field names.
        self.fields.clear();
        cx.txn.lctx.truncate(start);
        while !pending.is_empty() {
            cx.tick()?;
            let Some(next) = pending
                .iter()
                .position(|(local, _)| !pending.iter().any(|(d, _)| mentions(&local.type_, &d.id)))
            else {
                return Ok(false);
            };
            let (local, name) = pending.remove(next);
            tactics::eliminate::add_local(&mut cx.txn.lctx, &local);
            self.fields.push((local.id, name));
        }
        Ok(true)
    }

    /// Replace an earlier column's `_` by the value a later column's index gives it, and
    /// drop its variable: it is no field of the alternative.
    fn solve_hole(
        &mut self,
        cx: &mut Context,
        start: usize,
        hole: &FVarId,
        value: &Expr,
        slots: &mut [Option<Expr>],
    ) -> Result<bool, NatDefinitionElabError> {
        if !self.refine_index(cx, start, hole, value, slots)? {
            return Ok(false);
        }
        let Some(locals) = cx.txn.lctx.decls().get(start..) else {
            return Ok(false);
        };
        let kept: Vec<LocalDecl> = locals.iter().filter(|d| &d.id != hole).cloned().collect();
        cx.txn.lctx.truncate(start);
        for local in &kept {
            tactics::eliminate::add_local(&mut cx.txn.lctx, local);
        }
        self.fields.retain(|(id, _)| id != hole);
        Ok(true)
    }

    fn variable(
        &mut self,
        cx: &mut Context,
        name: Name,
        type_: Expr,
        inaccessible: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let id = FVarId(cx.fresh_name()?);
        // `_` and inferred constructor fields do not bind source identifiers. Giving
        // them their printed name here could shadow a real outer RHS parameter.
        let user_name = if inaccessible {
            cx.fresh_inaccessible(&name)?
        } else {
            name.clone()
        };
        let type_ = cx.head_beta(type_)?;
        cx.txn
            .lctx
            .add_param(id.clone(), user_name, type_, BinderInfo::Default);
        self.fields.push((id.clone(), name));
        Ok(Expr::fvar(id))
    }
}

fn pack(args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter()
        .fold(Expr::const_(journal::pack_name(), Vec::new()), Expr::app)
}

fn motive_name(name: &Name) -> Name {
    let erased = name.erase_macro_scopes();
    let text = erased.to_display_string();
    if erased.is_anonymous()
        || !erased.parent().is_anonymous()
        || matches!(erased.leaf_view(), LeafView::Num(_))
        || text.starts_with("_fln")
    {
        wildcard()
    } else {
        erased
    }
}

/// Whether `expr` applies or names the constant `name`.
fn mentions_constant(expr: &Expr, name: &Name) -> bool {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr.node() {
            ExprNode::Const { name: found, .. } if found == name => return true,
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

pub(in crate::source) fn mentions(expr: &Expr, id: &FVarId) -> bool {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        if !expr.has_fvar() {
            continue;
        }
        match expr.node() {
            ExprNode::FVar { id: found } if found == id => return true,
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

/// Binder names erased, metadata dropped, universe parameters renamed by first use.
pub(in crate::source) fn erase_names(expr: &Expr, level_params: &[Name]) -> Expr {
    let mut order: Vec<Name> = Vec::new();
    fn level(source: &Level, order: &mut Vec<Name>, params: &[Name]) -> Level {
        use fln_core::level::LevelView;
        match source.view() {
            LevelView::Zero => Level::zero(),
            LevelView::Succ(inner) => level(inner, order, params)
                .succ()
                .unwrap_or_else(|_| inner.clone()),
            LevelView::Max(a, b) => {
                let (a, b) = (level(a, order, params), level(b, order, params));
                Level::max(a.clone(), b).unwrap_or(a)
            }
            LevelView::IMax(a, b) => {
                let (a, b) = (level(a, order, params), level(b, order, params));
                Level::imax(a.clone(), b).unwrap_or(a)
            }
            LevelView::Param(name) if params.contains(name) => {
                let index = order
                    .iter()
                    .position(|seen| seen == name)
                    .unwrap_or_else(|| {
                        order.push(name.clone());
                        order.len() - 1
                    });
                Level::param(Name::num(Name::from_components(["_fln_key"]), index as u64))
            }
            _ => source.clone(),
        }
    }
    fn go(expr: &Expr, order: &mut Vec<Name>, params: &[Name]) -> Expr {
        match expr.node() {
            ExprNode::Sort { level: l } => Expr::sort(level(l, order, params)),
            ExprNode::Const { name, levels } => Expr::const_(
                name.clone(),
                levels.iter().map(|l| level(l, order, params)).collect(),
            ),
            ExprNode::App { f, a } => Expr::app(go(f, order, params), go(a, order, params)),
            ExprNode::Lam {
                binder_type,
                body,
                binder_info,
                ..
            } => Expr::lam(
                Name::anonymous(),
                go(binder_type, order, params),
                go(body, order, params),
                *binder_info,
            ),
            ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => Expr::forall_e(
                Name::anonymous(),
                go(binder_type, order, params),
                go(body, order, params),
                *binder_info,
            ),
            ExprNode::LetE {
                type_,
                value,
                body,
                non_dep,
                ..
            } => Expr::let_e(
                Name::anonymous(),
                go(type_, order, params),
                go(value, order, params),
                go(body, order, params),
                *non_dep,
            ),
            ExprNode::MData { expr, .. } => go(expr, order, params),
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => Expr::proj(struct_name.clone(), *idx, go(expr, order, params)),
            _ => expr.clone(),
        }
    }
    go(expr, &mut order, level_params)
}

/// The names of the `count` lambdas after the first `skip` of `expr`.
fn lambda_names(expr: &Expr, skip: usize, count: usize) -> Vec<Name> {
    let mut names = Vec::new();
    let mut current = expr;
    let mut seen = 0;
    while let ExprNode::Lam {
        binder_name, body, ..
    } = current.node()
    {
        if seen >= skip && names.len() < count {
            names.push(binder_name.clone());
        }
        seen += 1;
        current = body;
    }
    names
}

/// `expr` with the lambdas after the first `skip` renamed to `names`.
fn rename_lambdas(expr: &Expr, skip: usize, names: &[Name]) -> Expr {
    fn go(expr: &Expr, skip: usize, names: &[Name], index: usize) -> Expr {
        match expr.node() {
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } if index < skip + names.len() => {
                let name = if index >= skip {
                    names[index - skip].clone()
                } else {
                    binder_name.clone()
                };
                Expr::lam(
                    name,
                    binder_type.clone(),
                    go(body, skip, names, index + 1),
                    *binder_info,
                )
            }
            _ => expr.clone(),
        }
    }
    go(expr, skip, names, 0)
}

/// A written `match` alternative: its patterns and right-hand side.
pub(in crate::source) type WrittenAlternative<'a> = (Vec<&'a Syntax>, &'a Syntax);

/// An inductive type, or a constructor's type, at the levels and parameters of an instance.
type Instance<T> = (T, Vec<Level>, Vec<Expr>);

/// Bracketed implicit binders are telescope entries, never lambda patterns.
fn implicit_lambda_binder(syntax: &Syntax) -> bool {
    for (kind, left, right) in [
        ("implicitBinder", "{", "}"),
        ("strictImplicitBinder", "⦃", "⦄"),
    ] {
        let Some(parts) = node_args(syntax, &parser_kind(&["Term", kind])) else {
            continue;
        };
        let [open, names, annotation, close] = parts else {
            return false;
        };
        let named = null_args(names).is_some_and(|names| {
            !names.is_empty()
                && names
                    .iter()
                    .all(|name| matches!(name, Syntax::Ident { .. }))
        });
        let annotated = match null_args(annotation) {
            Some([]) => true,
            Some([Syntax::Atom { val, .. }, _]) => val == ":",
            _ => false,
        };
        return named
            && annotated
            && binders::expect_delimiter(open, left, "lambda binder opener").is_ok()
            && binders::expect_delimiter(close, right, "lambda binder closer").is_ok();
    }
    let Some([open, named, _, close]) = node_args(syntax, &parser_kind(&["Term", "instBinder"]))
    else {
        return false;
    };
    let valid_name = match null_args(named) {
        Some([]) => true,
        Some([Syntax::Ident { .. }, Syntax::Atom { val, .. }]) => val == ":",
        _ => false,
    };
    valid_name
        && binders::expect_delimiter(open, "[", "instance binder opener").is_ok()
        && binders::expect_delimiter(close, "]", "instance binder closer").is_ok()
}

/// An ordinary lambda binder whose checked parameter can be captured directly.
/// Other ascribed terms are patterns, whose destructuring changes the telescope.
fn named_lambda_binder(syntax: &Syntax) -> bool {
    if matches!(syntax, Syntax::Ident { .. }) || implicit_lambda_binder(syntax) {
        return true;
    }
    let Some([open, names, colon, type_, close]) =
        node_args(syntax, &parser_kind(&["Term", "typeAscription"]))
    else {
        return false;
    };
    if !matches!(colon, Syntax::Atom { val, .. } if val == ":")
        || !matches!(null_args(type_), Some([_]))
    {
        return false;
    }
    // Validate the same hygienic parentheses as the ordinary lambda elaborator.
    let paren = Syntax::node(
        parser_kind(&["Term", "paren"]),
        vec![open.clone(), names.clone(), close.clone()],
    );
    if !matches!(parenthesized_inner(&paren), Ok(Some(_))) {
        return false;
    }
    if matches!(names, Syntax::Ident { .. }) {
        return true;
    }
    let Some([head, arguments]) = node_args(names, &parser_kind(&["Term", "app"])) else {
        return false;
    };
    matches!(head, Syntax::Ident { .. })
        && null_args(arguments).is_some_and(|arguments| {
            !arguments.is_empty()
                && arguments
                    .iter()
                    .all(|argument| matches!(argument, Syntax::Ident { .. }))
        })
}

/// Peel `@` explicit wrappers around a term (`let_equations_as_value` wraps
/// equation-expanded `let rec` lambdas and discriminants in `@` to preserve
/// implicit binder values).
fn unwrap_explicit(mut syntax: &Syntax) -> &Syntax {
    while let Some([Syntax::Atom { val, .. }, inner]) =
        node_args(syntax, &parser_kind(&["Term", "explicit"]))
        && val == "@"
    {
        syntax = inner;
    }
    syntax
}

pub(in crate::source) struct LeadingLet<'a> {
    name: Name,
    ty: Option<&'a Syntax>,
    value: &'a Syntax,
}

/// Peel leading simple `let x (: T)? := v; ...` and `have x (: T)? := v; ...`
/// bindings wrapping a root `match` (matching `Lean/Elab/PreDefinition/Eqns.lean`'s
/// `expandRHS?` before `splitMatch?`).
pub(in crate::source) fn peel_leading_lets(mut body: &Syntax) -> (Vec<LeadingLet<'_>>, &Syntax) {
    let mut bindings = Vec::new();
    let let_kind = parser_kind(&["Term", "let"]);
    let have_kind = parser_kind(&["Term", "have"]);
    let config_kind = parser_kind(&["Term", "letConfig"]);
    let decl_kind = parser_kind(&["Term", "letDecl"]);
    let id_decl_kind = parser_kind(&["Term", "letIdDecl"]);
    let id_kind = parser_kind(&["Term", "letId"]);
    let hygiene_kind = Name::from_components(["hygieneInfo"]);
    loop {
        let candidate = unwrap_explicit(body);
        let Syntax::Node { kind, args, .. } = candidate else {
            break;
        };
        let is_have = if kind == &let_kind {
            false
        } else if kind == &have_kind {
            true
        } else {
            break;
        };
        let [_, config, decl, _, next_body] = args.as_slice() else {
            break;
        };
        if !matches!(
            node_args(config, &config_kind),
            Some([options]) if null_args(options).is_some_and(<[Syntax]>::is_empty)
        ) {
            break;
        }
        let Some([inner_decl]) = node_args(decl, &decl_kind) else {
            break;
        };
        let Some([id_node, binders, annotation, assign, value]) =
            node_args(inner_decl, &id_decl_kind)
        else {
            break;
        };
        if !null_args(binders).is_some_and(<[Syntax]>::is_empty)
            || !matches!(assign, Syntax::Atom { val, .. } if val == ":=")
        {
            break;
        }
        let Some([id_inner]) = node_args(id_node, &id_kind) else {
            break;
        };
        let name = match id_inner {
            Syntax::Ident { val, .. } if !val.is_anonymous() && val.parent().is_anonymous() => {
                val.clone()
            }
            _ if is_have && is_kind(id_inner, &hygiene_kind) => Name::from_components(["this"]),
            _ => break,
        };
        let Ok(ty) = optional_type_syntax(annotation) else {
            break;
        };
        bindings.push(LeadingLet { name, ty, value });
        body = next_body;
    }
    (bindings, body)
}

/// The written body under ordinary lambdas, including typed, implicit, and
/// `@fun` groups (as emitted for `letEqnsDecl`). Capture opens the checked
/// value's lambdas, retaining every checked domain and binder name. The
/// ordinary elaborator validates all written annotations.
pub(in crate::source) fn under_lambdas(mut body: &Syntax) -> &Syntax {
    loop {
        let candidate = unwrap_explicit(body);
        let Some([keyword, basic]) = node_args(candidate, &parser_kind(&["Term", "fun"])) else {
            break;
        };
        let Some([binders, type_, arrow, inner]) =
            node_args(basic, &parser_kind(&["Term", "basicFun"]))
        else {
            break;
        };
        let named = null_args(binders)
            .is_some_and(|binders| !binders.is_empty() && binders.iter().all(named_lambda_binder));
        if !matches!(keyword, Syntax::Atom { val, .. } if val == "fun")
            || !matches!(arrow, Syntax::Atom { val, .. } if val == "=>")
            || !null_args(type_).is_some_and(<[Syntax]>::is_empty)
            || !named
        {
            break;
        }
        body = inner;
    }
    if let Syntax::Node { kind, args, .. } = body
        && kind == &parser_kind(&["Term", "localRecValue"])
        && let Some(first) = args.first()
    {
        body = first;
    }
    body
}

/// The discriminant term syntaxes and alternatives (patterns, right-hand side) of a `match`
/// with no motive, generalization or `h :` annotations.
#[allow(dead_code)]
pub(in crate::source) fn match_parts(
    body: &Syntax,
) -> Option<(Vec<&Syntax>, Vec<WrittenAlternative<'_>>)> {
    let (discrs, alts) = match_parts_with_eqs(body)?;
    if discrs.iter().any(|discr| discr.h_name.is_some()) {
        return None;
    }
    Some((discrs.into_iter().map(|d| d.term).collect(), alts))
}

/// The discriminants (including optional `h :` equality binder names) and alternatives of a
/// `match` with no explicit motive or `generalizing` modifier, whether of a term or of `do`.
pub(in crate::source) fn match_parts_with_eqs(
    body: &Syntax,
) -> Option<(Vec<WrittenDiscriminant<'_>>, Vec<WrittenAlternative<'_>>)> {
    let args = node_args(body, &parser_kind(&["Term", "match"]))?;
    let [
        keyword,
        generalizing,
        motive,
        discriminants,
        with,
        alternatives,
    ] = args
    else {
        return None;
    };
    if !matches!(keyword, Syntax::Atom { val, .. } if val == "match")
        || !matches!(with, Syntax::Atom { val, .. } if val == "with")
        || !(null_args(generalizing)?.is_empty()
            || crate::source::matching::is_do_match(generalizing))
        || !null_args(motive)?.is_empty()
    {
        return None;
    }
    let mut terms = Vec::new();
    for discriminant in separated(null_args(discriminants)?)? {
        let [binder, term] = node_args(discriminant, &parser_kind(&["Term", "matchDiscr"]))? else {
            return None;
        };
        let h_name = match null_args(binder)? {
            [] => None,
            [name_stx, Syntax::Atom { val, .. }] if val == ":" => match name_stx {
                Syntax::Ident { val, .. } => {
                    let erased = val.erase_macro_scopes();
                    if erased.is_anonymous() || !erased.parent().is_anonymous() {
                        return None;
                    }
                    Some(val.clone())
                }
                _ if is_kind(name_stx, &hole_kind())
                    || matches!(name_stx, Syntax::Atom { val, .. } if val == "_") =>
                {
                    Some(Name::anonymous())
                }
                _ => return None,
            },
            _ => return None,
        };
        terms.push(WrittenDiscriminant { h_name, term });
    }
    let [rows] = node_args(alternatives, &parser_kind(&["Term", "matchAlts"]))? else {
        return None;
    };
    let mut alternatives = Vec::new();
    for row in null_args(rows)? {
        let [bar, patterns, arrow, rhs] = node_args(row, &parser_kind(&["Term", "matchAlt"]))?
        else {
            return None;
        };
        if !matches!(bar, Syntax::Atom { val, .. } if val == "|")
            || !matches!(arrow, Syntax::Atom { val, .. } if val == "=>")
        {
            return None;
        }
        let [patterns] = null_args(patterns)? else {
            return None;
        };
        alternatives.push((separated(null_args(patterns)?)?, rhs));
    }
    (!terms.is_empty() && !alternatives.is_empty()).then_some((terms, alternatives))
}
