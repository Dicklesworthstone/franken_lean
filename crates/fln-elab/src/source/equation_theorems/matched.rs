//! The equations of a definition by pattern matching, from its recorded match (`journal`):
//! the pin's `mkEqnTypes` splitting the definition's matcher with its splitter
//! (vendored `Lean/Elab/PreDefinition/Eqns.lean:224-310`, `Lean/Meta/Tactic/Split.lean:243-301`,
//! `Lean/Meta/Match/MatchEqs.lean:153-250`), replayed on the recorded alternatives.
//!
//! One equation per alternative, in order. Its statement:
//! - the names the split gives its locals, with `tactic.hygienic` off (`mkEqns`): the
//!   generalized discriminants are named after the matcher's motive binders, then each
//!   alternative's fields after the matcher's, then its overlap hypotheses `x`, each the first
//!   name the context does not use (`LocalContext.getUnusedName`, Lean/LocalContext.lean:413);
//! - the alternative's overlap hypotheses: for each earlier alternative whose patterns unify
//!   with this one's, `∀ ys, pattern = earlier pattern → … → False`, simplified as
//!   `Match.simpH?` simplifies it (vendored Lean/Meta/Match/SimpH.lean): an equation of equal
//!   sides is dropped, one whose right side is a variable is substituted, one between
//!   constructor applications is replaced by its fields' equations, and a hypothesis whose
//!   constructors differ is dropped;
//! - `Cases.unifyEqs?` on the discriminants' equations: a parameter matched by a constructor
//!   pattern is replaced by it, a variable pattern by the older local (the parameter);
//! - `saveEqn`: the locals the equation mentions, in context order, then the relevant
//!   hypotheses, and the right-hand side with its head `let`s substituted (`expandRHS?`).
//!
//! The proof is this engine's: the definition is unfolded by the kernel, a local the unfolded
//! term is stuck on is split by its recursor, a literal comparison it is stuck on is split by
//! `Bool` cases (`Nat.eq_of_beq_eq_true`), and a case an earlier alternative covers is
//! discharged by its overlap hypothesis. The kernel checks all of it.
//!
//! Refused: a right-hand side that still contains a `match` after the split (the pin's states
//! it with its matcher), and anything the prover does not reach.
use super::super::*;
use super::journal::{self, Record};
use super::{NotGenerated, Unsupported, cleanup_annotations, equation_name};
use fln_core::expr::Literal;
use fln_env::constants::{ConstantInfo, ConstantVal, DefinitionVal, TheoremVal};

/// Splits one proof may make before it is refused: a literal pattern this engine compiles to
/// one `Nat` layer per unit costs one split each.
const MAX_DEPTH: usize = 160;

/// Reconstruct the family selected by an explicit simp argument for
/// comparison with the admitted theorems. Unlike persistent registration,
/// this can also reuse structural equations. They need not be reflexive
/// even when the original match reaches an alternative.
pub(in crate::source) fn explicit_pattern_equation_candidates(
    env: &Environment,
    name: &Name,
    kernel: Budget,
) -> Result<Option<Vec<Declaration>>, NatDefinitionElabError> {
    if !scope::structurally_recursive(env, name) {
        return super::pattern_equation_candidates(env, name, kernel);
    }
    let Some(definition) = super::safe_definition(env, name) else {
        return Ok(None);
    };
    if super::is_matcher_name(name) {
        return Ok(None);
    }
    let Some(record) = journal::find(env, name)? else {
        return Ok(None);
    };
    let mut context = Context::new(env, kernel);
    if context.proposition_typed(definition)? {
        return Ok(None);
    }
    context.matched_equations(definition, &record).map(Some)
}

fn scope_error() -> NatDefinitionElabError {
    failure(SourceInferenceError::Scope)
}

/// `Name.appendIndexAfter`.
fn append_index(name: &Name, index: usize) -> Name {
    match name.leaf_view() {
        LeafView::Str(text) => Name::str(name.parent(), format!("{text}_{index}")),
        _ => Name::str(name.clone(), format!("_{index}")),
    }
}

/// `LocalContext.getUnusedName` over the user names `used`, which it extends.
fn unused_name(used: &mut Vec<Name>, suggestion: &Name) -> Name {
    let suggestion = suggestion.erase_macro_scopes();
    let name = if used.contains(&suggestion) {
        (1..)
            .map(|index| append_index(&suggestion, index))
            .find(|candidate| !used.contains(candidate))
            .expect("an unused name")
    } else {
        suggestion
    };
    used.push(name.clone());
    name
}

fn app_n(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn spine(expr: &Expr) -> (&Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprNode::App { f, a } = head.node() {
        args.push(a.clone());
        head = f;
    }
    args.reverse();
    (head, args)
}

fn replace(expr: &Expr, id: &FVarId, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
    expr.abstract_fvar(id, 0)
        .map_err(|_| scope_error())?
        .subst_loose(0, std::slice::from_ref(value))
        .map_err(|_| scope_error())
}

fn mentions(expr: &Expr, id: &FVarId) -> bool {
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

fn as_fvar(expr: &Expr) -> Option<&FVarId> {
    match expr.node() {
        ExprNode::FVar { id } => Some(id),
        _ => None,
    }
}

/// A pattern's head as a constructor: `Nat` literals (raw or `OfNat`) as `zero`/`succ`.
enum Head {
    Constructor {
        name: Name,
        fields: Vec<Expr>,
    },
    /// A natural number literal.
    Nat(u64),
    Other,
}

fn nat_literal(expr: &Expr) -> Option<u64> {
    match expr.node() {
        ExprNode::Lit {
            literal: Literal::Nat(value),
        } => value.to_u64(),
        _ => {
            let (head, args) = spine(expr);
            match (head.node(), args.as_slice()) {
                (ExprNode::Const { name, .. }, [ty, literal, _])
                    if *name == Name::from_components(["OfNat", "ofNat"])
                        && matches!(ty.node(), ExprNode::Const { name, .. }
                            if *name == Name::from_components(["Nat"])) =>
                {
                    nat_literal(literal)
                }
                (ExprNode::Const { name, .. }, [])
                    if *name == Name::from_components(["Nat", "zero"]) =>
                {
                    Some(0)
                }
                _ => None,
            }
        }
    }
}

fn raw_nat(value: u64) -> Expr {
    Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
}

impl Context {
    /// Use a pointwise equation for a closed application. Under binders we
    /// need equality of the functions so the arguments stay in their scope.
    /// Reuse an admitted equation only after checking its statement against
    /// the recorded matcher. Inline any unpublished proof for kernel checking.
    pub(in crate::source) fn structural_unfold_rule(
        &mut self,
        call: &Expr,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let mut head = call;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let env = self.txn.env.clone();
        let Some(definition) = super::safe_definition(&env, name) else {
            return Ok(None);
        };
        let companion = match super::structural_matcher(&env, definition)? {
            Some(companion) => companion,
            None if super::super::scope::structurally_recursive(&env, name) => {
                let Some(companion) = super::structural_unfold_companion(&env, definition) else {
                    return Ok(None);
                };
                companion
            }
            None => return Ok(None),
        };
        let suffix = if call.has_loose_bvars() {
            super::Suffix::Unfold
        } else {
            super::Suffix::Def
        };
        let saved = std::mem::take(&mut self.txn.lctx);
        let saved_reductions = self.simp_reductions.take();
        let saved_active = self.simp_active_reductions.take();
        let result = self.structural_unfold(definition, companion, suffix);
        self.simp_reductions = saved_reductions;
        self.simp_active_reductions = saved_active;
        self.txn.lctx = saved;
        let declarations = result?;
        let params = &definition.base.level_params;
        let (value, ty) = match declarations.as_slice() {
            [] => {
                let lemma = Name::str(name.clone(), "eq_def");
                let Some(ConstantInfo::Thm(theorem)) = env.find(&lemma) else {
                    return Err(scope_error());
                };
                (Expr::const_(lemma, levels.to_vec()), &theorem.base.type_)
            }
            [Declaration::Thm(theorem)] => {
                let proof = self.instantiate_params(&theorem.value, params, levels)?;
                (proof, &theorem.base.type_)
            }
            [Declaration::Thm(pointwise), Declaration::Thm(function)] => {
                // const_unfold refers to eq_def by name. Here neither
                // theorem has been published, so close that reference.
                let (proof, replaced) = self.transform_subterms(&function.value, |cx, term| {
                    let ExprNode::Const { name, levels } = term.node() else {
                        return Ok(None);
                    };
                    if name != &pointwise.base.name {
                        return Ok(None);
                    }
                    cx.instantiate_params(&pointwise.value, params, levels)
                        .map(Some)
                })?;
                if !replaced {
                    return Err(scope_error());
                }
                (
                    self.instantiate_params(&proof, params, levels)?,
                    &function.base.type_,
                )
            }
            _ => return Err(scope_error()),
        };
        Ok(Some(Typed {
            value,
            type_: self.instantiate_params(ty, params, levels)?,
        }))
    }

    fn head(&self, expr: &Expr) -> Head {
        if let Some(value) = nat_literal(expr) {
            return Head::Nat(value);
        }
        let (head, args) = spine(expr);
        let ExprNode::Const { name, .. } = head.node() else {
            return Head::Other;
        };
        // Mirror `Match.SimpH`'s `isConstructorApp?` on canonical `Int` numerals
        // (`@OfNat.ofNat Int k (@instOfNat k)` == `Int.ofNat k`) so overlapping
        // equations like `Int.fmod.eq_2` simplify `Int.ofNat m = 0 → False` to
        // `m = 0 → False` and drop impossible `Int.ofNat (m + 1) = 0` guards.
        if *name == Name::from_components(["OfNat", "ofNat"])
            && let [ty, literal, inst] = args.as_slice()
            && matches!(ty.node(), ExprNode::Const { name, levels }
                if *name == Name::from_components(["Int"]) && levels.is_empty())
            && let Some(value) = nat_literal(literal)
            && matches!(spine(inst).0.node(), ExprNode::Const { name, .. }
                if *name == Name::from_components(["instOfNat"])
                    || *name == Name::from_components(["Int", "instOfNat"]))
            && self
                .txn
                .env
                .contains(&Name::from_components(["Int", "ofNat"]))
        {
            return Head::Constructor {
                name: Name::from_components(["Int", "ofNat"]),
                fields: vec![raw_nat(value)],
            };
        }
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(name) else {
            return Head::Other;
        };
        if args.len() != (constructor.num_params + constructor.num_fields) as usize {
            return Head::Other;
        }
        Head::Constructor {
            name: name.clone(),
            fields: args[constructor.num_params as usize..].to_vec(),
        }
    }

    /// `C a = C b` as its fields' equations, `None` when the constructors differ, and the
    /// equation itself when a side is not a constructor (injection fails). A literal is its
    /// `Nat.succ` when compared with one.
    fn injection(&self, lhs: &Expr, rhs: &Expr) -> Option<Result<Vec<(Expr, Expr)>, ()>> {
        let succ = Name::from_components(["Nat", "succ"]);
        match (self.head(lhs), self.head(rhs)) {
            (Head::Nat(a), Head::Nat(b)) => Some(if a == b { Ok(Vec::new()) } else { Err(()) }),
            (Head::Nat(a), Head::Constructor { name, fields }) => {
                if name != succ {
                    return Some(if a == 0 && fields.is_empty() {
                        Ok(Vec::new())
                    } else {
                        Err(())
                    });
                }
                Some(if a == 0 {
                    Err(())
                } else {
                    Ok(vec![(raw_nat(a - 1), fields[0].clone())])
                })
            }
            (Head::Constructor { name, fields }, Head::Nat(b)) => {
                if name != succ {
                    return Some(if b == 0 && fields.is_empty() {
                        Ok(Vec::new())
                    } else {
                        Err(())
                    });
                }
                Some(if b == 0 {
                    Err(())
                } else {
                    Ok(vec![(fields[0].clone(), raw_nat(b - 1))])
                })
            }
            (
                Head::Constructor {
                    name: left,
                    fields: a,
                },
                Head::Constructor {
                    name: right,
                    fields: b,
                },
            ) => Some(if left == right {
                Ok(a.into_iter().zip(b).collect())
            } else {
                Err(())
            }),
            _ => None,
        }
    }

    /// Whether two patterns can match one value, their variables independent.
    fn patterns_unify(&self, left: &Expr, right: &Expr, variables: &[FVarId]) -> bool {
        let mut pending = vec![(left.clone(), right.clone())];
        while let Some((a, b)) = pending.pop() {
            if as_fvar(&a).is_some_and(|id| variables.contains(id))
                || as_fvar(&b).is_some_and(|id| variables.contains(id))
            {
                continue;
            }
            match self.injection(&a, &b) {
                Some(Ok(fields)) => pending.extend(fields),
                Some(Err(())) => return false,
                None => {
                    if a != b {
                        // Not a pattern shape this compares: assume it may match.
                        continue;
                    }
                }
            }
        }
        true
    }

    /// Whether `a` and `b` are definitionally equal: the kernel, closed over the context.
    pub(in crate::source) fn closed_defeq(
        &mut self,
        a: &Expr,
        b: &Expr,
        level_params: &[Name],
    ) -> Result<bool, NatDefinitionElabError> {
        if a == b {
            return Ok(true);
        }
        let a = self.close_context(a.clone(), false)?;
        let b = self.close_context(b.clone(), false)?;
        Ok(matches!(
            fln_kernel::check_def_eq(&self.txn.env, level_params, &a, &b, self.kernel),
            Outcome::Complete(Verdict::Accepted { .. })
        ))
    }

    /// `expr` closed over the whole local context, as lambdas (or `∀`s).
    fn close_context(
        &mut self,
        mut expr: Expr,
        forall: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            let body = expr
                .abstract_fvar(&local.id, 0)
                .map_err(|_| scope_error())?;
            expr = match &local.value {
                Some(value) => {
                    Expr::let_e(local.user_name, local.type_, value.clone(), body, false)
                }
                None if forall => {
                    Expr::forall_e(local.user_name, local.type_, body, local.binder_info)
                }
                None => Expr::lam(local.user_name, local.type_, body, local.binder_info),
            };
        }
        Ok(expr)
    }

    /// `simpH?` (vendored Lean/Meta/Match/SimpH.lean:126-160): `∀ xs, eqs → False`, simplified;
    /// `None` when it holds (two different constructors).
    pub(in crate::source) fn simp_hypothesis(
        &mut self,
        mut variables: Vec<FVarId>,
        equations: Vec<(Expr, Expr)>,
        level_params: &[Name],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut pending: std::collections::VecDeque<(Expr, Expr)> = equations.into();
        let mut kept: Vec<(Expr, Expr)> = Vec::new();
        while let Some((lhs, rhs)) = pending.pop_front() {
            self.tick()?;
            if self.closed_defeq(&lhs, &rhs, level_params)? {
                continue;
            }
            if let Some(id) = as_fvar(&rhs).cloned()
                && variables.contains(&id)
                && !mentions(&lhs, &id)
            {
                let substitute = |cx: &mut Self,
                                  (a, b): (Expr, Expr)|
                 -> Result<(Expr, Expr), NatDefinitionElabError> {
                    cx.tick()?;
                    Ok((replace(&a, &id, &lhs)?, replace(&b, &id, &lhs)?))
                };
                pending = pending
                    .into_iter()
                    .map(|eq| substitute(self, eq))
                    .collect::<Result<_, _>>()?;
                kept = kept
                    .into_iter()
                    .map(|eq| substitute(self, eq))
                    .collect::<Result<_, _>>()?;
                variables.retain(|variable| variable != &id);
                continue;
            }
            match self.injection(&lhs, &rhs) {
                Some(Err(())) => return Ok(None),
                Some(Ok(fields)) => {
                    for field in fields.into_iter().rev() {
                        pending.push_front(field);
                    }
                }
                None => kept.push((lhs, rhs)),
            }
        }
        let mut body = Expr::const_(Name::from_components(["False"]), Vec::new());
        for (lhs, rhs) in kept.into_iter().rev() {
            let equality = self.equation_type(&lhs, &rhs)?;
            body = Expr::forall_e(Name::anonymous(), equality, body, BinderInfo::Default);
        }
        for id in variables.iter().rev() {
            if !mentions(&body, id) {
                continue;
            }
            let local = self.txn.lctx.find(id).cloned().ok_or_else(scope_error)?;
            body = Expr::forall_e(
                local.user_name,
                local.type_,
                body.abstract_fvar(id, 0).map_err(|_| scope_error())?,
                BinderInfo::Default,
            );
        }
        Ok(Some(body))
    }

    /// `@Eq α a b`, `α` the type of `a`.
    fn equation_type(&mut self, a: &Expr, b: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let Some(type_) = self.known_type(a)? else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let level = self.sort_level_of(&type_)?;
        Ok(app_n(
            Expr::const_(Name::from_components(["Eq"]), vec![level]),
            [type_, a.clone(), b.clone()],
        ))
    }

    pub(in crate::source) fn sort_level_of(
        &mut self,
        type_: &Expr,
    ) -> Result<Level, NatDefinitionElabError> {
        let Some(sort) = self.known_type(type_)? else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let sort = self.whnf(&sort)?;
        match sort.node() {
            ExprNode::Sort { level } => Ok(level.clone()),
            _ => Err(failure(SourceInferenceError::ExpectedType)),
        }
    }

    /// The equation theorems of `definition`, from `record`, in order.
    pub(super) fn matched_equations(
        &mut self,
        definition: &DefinitionVal,
        record: &Record,
    ) -> Result<Vec<Declaration>, NatDefinitionElabError> {
        let refuse = |reason| {
            failure(SourceInferenceError::EquationTheorem(Box::new(
                NotGenerated {
                    name: equation_name(&definition.base.name, 1),
                    declaration: definition.base.name.clone(),
                    reason,
                },
            )))
        };
        let levels: Vec<Level> = definition
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let level_params = definition.base.level_params.clone();
        // The definition's parameters, as `lambdaTelescope` opens its value. The generated
        // binders of equations are the pin's `x✝`.
        let saved = self.txn.lctx.clone();
        let mut value = definition.value.clone();
        let mut type_ = definition.base.type_.clone();
        let mut parameters = Vec::new();
        let mut used: Vec<Name> = Vec::new();
        while parameters.len() < record.arity {
            let ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = value.node()
            else {
                return Err(refuse(Unsupported::CompiledMatch));
            };
            let name = if matches!(binder_name.leaf_view(), LeafView::Num(_))
                || binder_name.to_display_string().starts_with("_fln")
                || binder_name.is_anonymous()
            {
                // The pin's generated binders: `inst✝` for an anonymous instance, else `x✝`.
                let stem = if *binder_info == BinderInfo::InstImplicit {
                    "inst"
                } else {
                    "x"
                };
                // The statement is reconstructed in a separate context for
                // simp. Earlier inspections can have consumed fresh names in
                // just one of them. Scope these binders by their original
                // telescope positions, before specializing the discriminants.
                self.tick()?;
                fln_core::name::hygiene::add_macro_scope(
                    &Name::from_components(["_internal"]),
                    &Name::from_components([stem]),
                    u64::try_from(parameters.len()).map_err(|_| scope_error())?,
                )
                .map_err(|_| scope_error())?
            } else {
                binder_name.clone()
            };
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                name.clone(),
                cleanup_annotations(binder_type.clone()),
                *binder_info,
            );
            used.push(name);
            let local = Expr::fvar(id.clone());
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_)?;
            }
            let ExprNode::ForallE { body: codomain, .. } = type_.node() else {
                return Err(refuse(Unsupported::CompiledMatch));
            };
            type_ = self.substitute(codomain, &local)?;
            value = self.substitute(body, &local)?;
            parameters.push(id);
        }
        // The generalized discriminants (`generalizeTargetsEq`, then `introN`).
        for name in &record.motive_names {
            unused_name(&mut used, name);
        }
        let base_lctx = self.txn.lctx.clone();
        let mut declarations = Vec::new();
        for (index, alternative) in record.alternatives.iter().enumerate() {
            self.tick()?;
            self.txn.lctx = base_lctx.clone();
            let mut used = used.clone();
            // Earlier alternatives' patterns over their own fresh fields, for the hypotheses.
            let (fields, patterns, rhs) =
                self.open_alternative(alternative, &parameters, record, Some(&mut used))?;
            let mut hypotheses = Vec::new();
            for earlier in 0..index {
                let (variables, others, _) = self.open_alternative(
                    &record.alternatives[earlier],
                    &parameters,
                    record,
                    None,
                )?;
                if !self.patterns_unify_columns(&patterns, &others, &fields, &variables) {
                    continue;
                }
                let equations: Vec<(Expr, Expr)> = patterns
                    .iter()
                    .cloned()
                    .zip(others.iter().cloned())
                    .collect();
                if let Some(hypothesis) =
                    self.simp_hypothesis(variables, equations, &level_params)?
                {
                    hypotheses.push(hypothesis);
                }
            }
            let mut hypothesis_locals = Vec::new();
            for hypothesis in hypotheses {
                let name = unused_name(&mut used, &Name::from_components(["x"]));
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), name, hypothesis, BinderInfo::Default);
                hypothesis_locals.push(id);
            }
            // `Cases.unifyEqs?` on the discriminants' equations.
            let mut substitution: Vec<(FVarId, Expr)> = Vec::new();
            let apply = |cx: &mut Self, expr: &Expr, substitution: &[(FVarId, Expr)]| {
                let mut expr = expr.clone();
                for (id, value) in substitution {
                    cx.tick()?;
                    expr = replace(&expr, id, value)?;
                }
                Ok::<Expr, NatDefinitionElabError>(expr)
            };
            let mut equations: std::collections::VecDeque<(Expr, Expr)> = record
                .discriminants
                .iter()
                .zip(&patterns)
                .map(|(position, pattern)| {
                    (Expr::fvar(parameters[*position].clone()), pattern.clone())
                })
                .collect();
            while let Some((lhs, rhs)) = equations.pop_front() {
                self.tick()?;
                let lhs = apply(self, &lhs, &substitution)?;
                let rhs = apply(self, &rhs, &substitution)?;
                // Peeling a constructor index can leave a reducible expression
                // such as k + 0. When that denotes a pattern field, unify it
                // as a variable to retain the older parameter's binder info.
                let rhs = if as_fvar(&lhs).is_some()
                    && rhs.has_fvar()
                    && as_fvar(&rhs).is_none()
                    && let reduced = self.whnf(&rhs)?
                    && as_fvar(&reduced).is_some_and(|id| fields.contains(id))
                {
                    reduced
                } else {
                    rhs
                };
                match (as_fvar(&lhs).cloned(), as_fvar(&rhs).cloned()) {
                    (Some(a), Some(b)) => {
                        if a == b {
                            continue;
                        }
                        let index = |id: &FVarId| self.txn.lctx.find(id).map(|local| local.index);
                        let (older, newer) = if index(&a) < index(&b) {
                            (a, b)
                        } else {
                            (b, a)
                        };
                        // If `older`'s type mentions any already-substituted variable
                        // (e.g. a generalized dependent parameter `h : n = n` after
                        // `n := Nat.succ k`), keeping `older` at its earlier telescope
                        // position would make its retyped domain reference newer pattern
                        // fields like `k`. Keep `newer` (which already lives after the
                        // pattern fields with the refined type) instead.
                        let older_retyped = self.txn.lctx.find(&older).is_some_and(|local| {
                            substitution
                                .iter()
                                .any(|(sub_id, _)| mentions(&local.type_, sub_id))
                        });
                        if older_retyped {
                            substitution.push((older, Expr::fvar(newer)));
                        } else {
                            substitution.push((newer, Expr::fvar(older)));
                        }
                    }
                    (Some(a), None) if !mentions(&rhs, &a) => substitution.push((a, rhs)),
                    (None, Some(b)) if !mentions(&lhs, &b) => substitution.push((b, lhs)),
                    _ => match self.injection(&lhs, &rhs) {
                        Some(Ok(fields)) => {
                            for field in fields.into_iter().rev() {
                                equations.push_front(field);
                            }
                        }
                        _ if self.closed_defeq(&lhs, &rhs, &level_params)? => {}
                        _ => return Err(refuse(Unsupported::CompiledMatch)),
                    },
                }
            }
            let arguments: Vec<Expr> = parameters
                .iter()
                .map(|id| apply(self, &Expr::fvar(id.clone()), &substitution))
                .collect::<Result<_, _>>()?;
            let lhs = app_n(
                Expr::const_(definition.base.name.clone(), levels.clone()),
                arguments,
            );
            let mut rhs = apply(self, &rhs, &substitution)?;
            if super::compiled_match(&self.txn.env, &rhs) {
                self.txn.lctx = saved;
                return Err(refuse(Unsupported::MatchInStatement));
            }
            loop {
                rhs = match rhs.node() {
                    ExprNode::LetE { value, body, .. } => self.substitute(body, value)?,
                    ExprNode::MData { expr, .. } => expr.clone(),
                    _ => break,
                };
            }
            if super::compiled_match(&self.txn.env, &rhs) {
                self.txn.lctx = saved;
                return Err(refuse(Unsupported::MatchInStatement));
            }
            for local in self.txn.lctx.decls().to_vec() {
                if substitution.iter().any(|(sub_id, _)| *sub_id == local.id) {
                    continue;
                }
                if substitution
                    .iter()
                    .any(|(sub_id, _)| mentions(&local.type_, sub_id))
                {
                    let type_ = apply(self, &local.type_, &substitution)?;
                    self.retype_local(&local.id, type_);
                }
            }
            // `saveEqn`: the locals the equation mentions, with their types' locals, in context
            // order, then the hypotheses that mention one of them.
            let statement = self.equation_type(&lhs, &rhs)?;
            let mut selected: Vec<FVarId> = Vec::new();
            let mut pending = vec![statement.clone()];
            while let Some(expr) = pending.pop() {
                self.tick()?;
                for local in self.txn.lctx.decls().to_vec() {
                    if !selected.contains(&local.id)
                        && !hypothesis_locals.contains(&local.id)
                        && mentions(&expr, &local.id)
                    {
                        selected.push(local.id.clone());
                        pending.push(local.type_.clone());
                    }
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for id in &hypothesis_locals {
                    if selected.contains(id) {
                        continue;
                    }
                    let local = self.txn.lctx.find(id).cloned().ok_or_else(scope_error)?;
                    if selected
                        .iter()
                        .any(|selected| mentions(&local.type_, selected))
                    {
                        selected.push(id.clone());
                        changed = true;
                    }
                }
            }
            let mut remaining: Vec<FVarId> = self
                .txn
                .lctx
                .decls()
                .iter()
                .filter(|local| selected.contains(&local.id))
                .map(|local| local.id.clone())
                .collect();
            remaining.dedup();
            // Ensure the final local telescope is topologically valid after
            // substitution/retyping (e.g. out-of-order dependent discriminants
            // `match h, n with | h', .succ k => ...` retype `h` to depend on `k`,
            // so `k` must precede `h`). Preserves original lctx order whenever
            // dependencies allow.
            let mut order: Vec<FVarId> = Vec::with_capacity(remaining.len());
            while !remaining.is_empty() {
                self.tick()?;
                let mut picked = None;
                for (idx, id) in remaining.iter().enumerate() {
                    let local = self.txn.lctx.find(id).ok_or_else(scope_error)?;
                    let blocked = remaining
                        .iter()
                        .any(|other| other != id && mentions(&local.type_, other));
                    if !blocked {
                        picked = Some(idx);
                        break;
                    }
                }
                let Some(idx) = picked else {
                    self.txn.lctx = saved;
                    return Err(refuse(Unsupported::CompiledMatch));
                };
                order.push(remaining.remove(idx));
            }
            // The proof, in a context of exactly these locals.
            let context = self.txn.lctx.clone();
            let mut lctx = LocalContext::new();
            for id in &order {
                let local = context.find(id).cloned().ok_or_else(scope_error)?;
                lctx.add_param(local.id, local.user_name, local.type_, local.binder_info);
            }
            self.txn.lctx = lctx;
            let hypotheses_in_scope: Vec<FVarId> = order
                .iter()
                .filter(|id| hypothesis_locals.contains(id))
                .cloned()
                .collect();
            let proof = self.prove(&lhs, &rhs, &hypotheses_in_scope, &level_params, 0)?;
            let Some(proof) = proof else {
                self.txn.lctx = saved;
                // A recorded local matcher can sometimes be proved by
                // reduction. If that fails, report the same nested match
                // boundary as for a branch compiled directly to a recursor.
                let reason = if super::applies_local_matcher(&self.txn.env, &rhs) {
                    Unsupported::MatchInStatement
                } else {
                    Unsupported::Unproved
                };
                return Err(refuse(reason));
            };
            let type_ = self.close_context(statement, true)?;
            let value = self.close_context(proof, false)?;
            self.txn.lctx = context;
            if type_.has_fvar() || value.has_fvar() || type_.has_loose_bvars() {
                self.txn.lctx = saved;
                return Err(scope_error());
            }
            let name = equation_name(&definition.base.name, index + 1);
            declarations.push(Declaration::Thm(TheoremVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: level_params.clone(),
                    type_,
                },
                value,
                all: vec![name],
            }));
        }
        self.txn.lctx = saved;
        Ok(declarations)
    }

    fn retype_local(&mut self, id: &FVarId, type_: Expr) {
        let decls = self.txn.lctx.decls().to_vec();
        let mut lctx = LocalContext::new();
        for mut local in decls {
            if &local.id == id {
                local.type_ = type_.clone();
            }
            match local.value {
                Some(value) => {
                    lctx.add_let(local.id, local.user_name, local.type_, value);
                }
                None => {
                    lctx.add_param(local.id, local.user_name, local.type_, local.binder_info);
                }
            }
        }
        self.txn.lctx = lctx;
    }

    pub(in crate::source) fn patterns_unify_columns(
        &self,
        patterns: &[Expr],
        others: &[Expr],
        fields: &[FVarId],
        variables: &[FVarId],
    ) -> bool {
        let all: Vec<FVarId> = fields.iter().chain(variables).cloned().collect();
        patterns
            .iter()
            .zip(others)
            .all(|(a, b)| self.patterns_unify(a, b, &all))
    }

    /// An alternative's fields as locals, named by `used` when it is given (and otherwise by
    /// the matcher), and its patterns and right-hand side over them.
    fn open_alternative(
        &mut self,
        alternative: &Expr,
        parameters: &[FVarId],
        record: &Record,
        mut used: Option<&mut Vec<Name>>,
    ) -> Result<(Vec<FVarId>, Vec<Expr>, Expr), NatDefinitionElabError> {
        let mut body = alternative.clone();
        for id in parameters {
            let ExprNode::Lam { body: inner, .. } = body.node() else {
                return Err(scope_error());
            };
            body = self.substitute(inner, &Expr::fvar(id.clone()))?;
        }
        let mut fields = Vec::new();
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            body: inner,
            ..
        } = body.node()
        {
            let name = match used.as_deref_mut() {
                Some(used) => unused_name(used, binder_name),
                None => binder_name.clone(),
            };
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), BinderInfo::Default);
            body = self.substitute(inner, &Expr::fvar(id.clone()))?;
            fields.push(id);
        }
        let parts = journal::unpack(&body).ok_or_else(scope_error)?;
        let columns = record.discriminants.len();
        if parts.len() != columns + 1 {
            return Err(scope_error());
        }
        Ok((fields, parts[..columns].to_vec(), parts[columns].clone()))
    }

    /// A proof of `lhs = rhs` in the current context, `None` when it is not found.
    pub(in crate::source) fn prove_match_equation(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.prove(lhs, rhs, hypotheses, level_params, 0)
    }

    fn prove(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if self.closed_defeq(lhs, rhs, level_params)? {
            let Some(type_) = self.known_type(lhs)? else {
                return Ok(None);
            };
            let level = self.sort_level_of(&type_)?;
            return Ok(Some(app_n(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                [type_, lhs.clone()],
            )));
        }
        let goal = self.equation_type(lhs, rhs)?;
        if let Some(contradiction) = self.refute(hypotheses, level_params)? {
            return Ok(Some(app_n(
                Expr::const_(
                    Name::from_components(["False", "elim"]),
                    vec![Level::zero()],
                ),
                [goal, contradiction],
            )));
        }
        if depth >= MAX_DEPTH {
            return Ok(None);
        }
        if let Some((dite_levels, dite_args)) = self.unfold_head_to_dite(lhs)?
            && let Some(proof) = self.split_dite(
                &dite_levels,
                &dite_args,
                lhs,
                rhs,
                hypotheses,
                level_params,
                depth,
            )?
        {
            return Ok(Some(proof));
        }
        let unfolded = self.unfold_head(lhs)?;
        if let Some(proof) = self.prove_from_empty_eliminator(&unfolded, &goal)? {
            return Ok(Some(proof));
        }
        let stuck = self.stuck(&unfolded)?;
        match stuck {
            Some(Stuck::Variable(id)) => {
                self.split_variable(&id, lhs, rhs, hypotheses, level_params, depth)
            }
            Some(Stuck::Comparison(comparison)) => {
                self.split_comparison(&comparison, &unfolded, rhs, hypotheses, level_params, depth)
            }
            None => {
                let unfolded_rhs = self.unfold_head(rhs)?;
                self.prove_from_empty_eliminator(&unfolded_rhs, &goal)
            }
        }
    }

    /// When a branch reduces to an elimination of a 0-constructor inductive (e.g.
    /// `False.rec` from an impossible-branch `absurd`/`False.elim`), reuse that
    /// exact witness to discharge `goal` directly without needing the two sides'
    /// `False.rec` motives to be definitionally identical.
    fn prove_from_empty_eliminator(
        &mut self,
        term: &Expr,
        goal: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut current = term.clone();
        for _ in 0..MAX_DEPTH {
            self.tick()?;
            let (head, args) = spine(&current);
            if let ExprNode::Proj { expr, .. } = head.node() {
                current = self.whnf(expr)?;
                continue;
            }
            let ExprNode::Const { name, levels } = head.node() else {
                return Ok(None);
            };
            let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(name).cloned() else {
                return Ok(None);
            };
            let num_params = recursor.num_params as usize;
            let num_motives = recursor.num_motives as usize;
            let num_minors = recursor.num_minors as usize;
            let num_indices = recursor.num_indices as usize;
            let major_idx = num_params + num_motives + num_minors + num_indices;
            let Some(major) = args.get(major_idx) else {
                return Ok(None);
            };
            if recursor.rules.is_empty() && num_motives == 1 && num_indices == 0 {
                let Some(ind_name) = recursor.all.first() else {
                    return Ok(None);
                };
                let Some(ConstantInfo::Induct(ind)) = self.txn.env.find(ind_name).cloned() else {
                    return Ok(None);
                };
                if levels.len() != recursor.base.level_params.len() {
                    return Ok(None);
                }
                let mut new_levels = levels.clone();
                if recursor.base.level_params.len() == ind.base.level_params.len() + 1 {
                    new_levels[0] = Level::zero();
                } else if recursor.base.level_params.len() != ind.base.level_params.len() {
                    return Ok(None);
                }
                let major_ty = match args[num_params].node() {
                    ExprNode::Lam { binder_type, .. } => binder_type.clone(),
                    _ => {
                        let Some(ty) = self.known_type(major)? else {
                            return Ok(None);
                        };
                        ty
                    }
                };
                let new_motive = Expr::lam(
                    Name::anonymous(),
                    major_ty,
                    goal.clone(),
                    BinderInfo::Default,
                );
                return Ok(Some(app_n(
                    Expr::const_(name.clone(), new_levels),
                    args[..num_params]
                        .iter()
                        .cloned()
                        .chain([new_motive, major.clone()]),
                )));
            }
            current = self.whnf(major)?;
        }
        Ok(None)
    }

    /// `term` in weak head normal form, its head definition unfolded once by delta even where
    /// smart unfolding keeps a stuck recursive application folded.
    fn unfold_head(&mut self, term: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let (head, args) = spine(term);
        if let ExprNode::Const { name, levels } = head.node()
            && let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned()
            && definition.base.level_params.len() == levels.len()
        {
            let value =
                self.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
            let mut value = value;
            let mut rest = args.as_slice();
            while let (ExprNode::Lam { body, .. }, Some((first, tail))) =
                (value.node(), rest.split_first())
            {
                value = self.substitute(body, first)?;
                rest = tail;
            }
            let reduced = self.whnf(&app_n(value, rest.iter().cloned()))?;
            return self.unfold_stuck_matchers(reduced);
        }
        self.whnf(term)
    }

    /// A `match` that reduction leaves stuck (`reduceMatcher?`), opened into its matcher's
    /// case tree by hand, so the proof splits what the tree is stuck on.
    fn unfold_stuck_matchers(&mut self, mut term: Expr) -> Result<Expr, NatDefinitionElabError> {
        for _ in 0..16 {
            let (head, args) = spine(&term);
            let ExprNode::Const { name, levels } = head.node() else {
                break;
            };
            let Some(row) = super::super::matcher::journal::find(&self.txn.env, name)? else {
                break;
            };
            let Some(ConstantInfo::Defn(matcher)) = self.txn.env.find(name).cloned() else {
                break;
            };
            if args.len() < row.arity() || matcher.base.level_params.len() != levels.len() {
                break;
            }
            let mut value =
                self.instantiate_params(&matcher.value, &matcher.base.level_params, levels)?;
            let mut rest = args.as_slice();
            while let (ExprNode::Lam { body, .. }, Some((first, tail))) =
                (value.node(), rest.split_first())
            {
                value = self.substitute(body, first)?;
                rest = tail;
            }
            term = self.whnf(&app_n(value, rest.iter().cloned()))?;
        }
        Ok(term)
    }

    /// Unfold the head definition / stuck matchers without unfolding `dite` (which is
    /// `@[implicit_reducible]`), returning its universe levels and 5 arguments when the
    /// case tree is stuck on a literal-test `dite`.
    fn unfold_head_to_dite(
        &mut self,
        term: &Expr,
    ) -> Result<Option<DiteHead>, NatDefinitionElabError> {
        let dite_name = Name::from_components(["dite"]);
        let mut current = term.clone();
        for step in 0..16 {
            self.tick()?;
            current =
                self.whnf_with_transparency(&current, UnificationTransparency::None, false)?;
            let (head, args) = spine(&current);
            let ExprNode::Const { name, levels } = head.node() else {
                return Ok(None);
            };
            if *name == dite_name && levels.len() == 1 && args.len() == 5 {
                return Ok(Some((levels.clone(), args)));
            }
            let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned() else {
                return Ok(None);
            };
            if definition.base.level_params.len() != levels.len() {
                return Ok(None);
            }
            let is_matcher = super::super::matcher::journal::find(&self.txn.env, name)?.is_some()
                || (matches!(name.leaf_view(), LeafView::Str(s) if s.starts_with("_sparseCasesOn_"))
                    && crate::eliminator_tags::read(
                        &self.txn.env,
                        crate::eliminator_tags::TagKind::SparseCasesOn,
                    )
                    .is_ok_and(|set| set.contains(name)));
            if step > 0 && !is_matcher {
                return Ok(None);
            }
            let mut value =
                self.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
            let mut rest = args.as_slice();
            while let (ExprNode::Lam { body, .. }, Some((first, tail))) =
                (value.node(), rest.split_first())
            {
                value = self.substitute(body, first)?;
                rest = tail;
            }
            current = app_n(value, rest.iter().cloned());
        }
        Ok(None)
    }

    /// Split a literal-test `dite` node directly via `Decidable.byCases`, `dite_eq_left`,
    /// `dite_eq_right`, and `Eq.rec` (when the condition is `x = v` on a local `x`).
    #[allow(clippy::too_many_arguments)]
    fn split_dite(
        &mut self,
        dite_levels: &[Level],
        dite_args: &[Expr],
        lhs: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let [alpha, cond, dec, then_fn, else_fn] = dite_args else {
            return Ok(None);
        };
        let [u] = dite_levels else {
            return Ok(None);
        };
        for required in [
            &["Decidable", "byCases"][..],
            &["dite_eq_left"],
            &["dite_eq_right"],
            &["Eq", "trans"],
            &["Eq", "symm"],
            &["Not"],
        ] {
            if !self
                .txn
                .env
                .contains(&Name::from_components(required.iter().copied()))
            {
                return Ok(None);
            }
        }
        let goal = self.equation_type(lhs, rhs)?;

        // True branch: `fun (hc : cond) => Eq.trans (dite_eq_left hc) rest_proof`.
        let (cond_head, cond_args) = spine(cond);
        let subst_var = match (cond_head.node(), cond_args.as_slice()) {
            (ExprNode::Const { name, levels }, [ty, eq_lhs, eq_rhs])
                if *name == Name::from_components(["Eq"]) && levels.len() == 1 =>
            {
                if let Some(x_id) = as_fvar(eq_lhs)
                    && !mentions(eq_rhs, x_id)
                    && let Some(local_x) = self.txn.lctx.find(x_id).cloned()
                    && !local_x.is_let()
                {
                    let dependents: Vec<FVarId> = self
                        .txn
                        .lctx
                        .decls()
                        .iter()
                        .filter(|other| {
                            other.index > local_x.index
                                && (mentions(&other.type_, x_id)
                                    || other.value.as_ref().is_some_and(|v| mentions(v, x_id)))
                        })
                        .map(|other| other.id.clone())
                        .collect();
                    if dependents.iter().all(|other| hypotheses.contains(other)) {
                        Some((
                            local_x,
                            ty.clone(),
                            eq_rhs.clone(),
                            levels[0].clone(),
                            dependents,
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };

        let true_branch = if let Some((local_x, ty, val, u_eq, dependents)) = subst_var {
            let x_id = local_x.id.clone();
            let generalized: Vec<LocalDecl> = dependents
                .iter()
                .map(|other| self.txn.lctx.find(other).cloned().ok_or_else(scope_error))
                .collect::<Result<_, _>>()?;
            let then_at_val = {
                let (th_head, th_args) = spine(then_fn);
                let ndrec_inner = match (th_head.node(), th_args.as_slice()) {
                    (ExprNode::Const { name, .. }, [_, v, _, inner, b])
                        if *name == Name::from_components(["Eq", "ndrec_symm"])
                            && as_fvar(b) == Some(&x_id)
                            && !mentions(inner, &x_id)
                            && self.closed_defeq(v, &val, level_params)? =>
                    {
                        Some(inner.clone())
                    }
                    _ => None,
                };
                if let Some(inner) = ndrec_inner {
                    inner
                } else {
                    let refl = app_n(
                        Expr::const_(Name::from_components(["Eq", "refl"]), vec![u_eq.clone()]),
                        [ty.clone(), val.clone()],
                    );
                    let tf_v = replace(then_fn, &x_id, &val)?;
                    match tf_v.node() {
                        ExprNode::Lam { body, .. } => self.substitute(body, &refl)?,
                        _ => Expr::app(tf_v, refl),
                    }
                }
            };
            let rhs_at_val = replace(rhs, &x_id, &val)?;
            let saved = self.txn.lctx.clone();
            let mut lctx = LocalContext::new();
            for local in saved.decls() {
                if generalized.iter().any(|g| g.id == local.id) {
                    continue;
                }
                match &local.value {
                    Some(value) => {
                        lctx.add_let(
                            local.id.clone(),
                            local.user_name.clone(),
                            local.type_.clone(),
                            value.clone(),
                        );
                    }
                    None => {
                        lctx.add_param(
                            local.id.clone(),
                            local.user_name.clone(),
                            local.type_.clone(),
                            local.binder_info,
                        );
                    }
                }
            }
            self.txn.lctx = lctx;
            let mut new_hypotheses: Vec<FVarId> = hypotheses
                .iter()
                .filter(|other| !generalized.iter().any(|g| &g.id == *other))
                .cloned()
                .collect();
            let mut new_generalized = Vec::with_capacity(generalized.len());
            for hyp in &generalized {
                let id = FVarId(self.fresh_name()?);
                let type_ = replace(&hyp.type_, &x_id, &val)?;
                self.txn.lctx.add_param(
                    id.clone(),
                    hyp.user_name.clone(),
                    type_.clone(),
                    BinderInfo::Default,
                );
                new_generalized.push((id.clone(), hyp.user_name.clone(), type_));
                new_hypotheses.push(id);
            }
            let base = self.prove(
                &then_at_val,
                &rhs_at_val,
                &new_hypotheses,
                level_params,
                depth + 1,
            )?;
            self.txn.lctx = saved;
            let Some(mut base_proof) = base else {
                return Ok(None);
            };
            for (id, user_name, type_) in new_generalized.into_iter().rev() {
                base_proof = Expr::lam(
                    user_name,
                    type_,
                    base_proof
                        .abstract_fvar(&id, 0)
                        .map_err(|_| scope_error())?,
                    BinderInfo::Default,
                );
            }
            let y_id = FVarId(self.fresh_name()?);
            let h_vy_id = FVarId(self.fresh_name()?);
            let symm_h_vy = app_n(
                Expr::const_(Name::from_components(["Eq", "symm"]), vec![u_eq.clone()]),
                [
                    ty.clone(),
                    val.clone(),
                    Expr::fvar(y_id.clone()),
                    Expr::fvar(h_vy_id.clone()),
                ],
            );
            let then_y = replace(then_fn, &x_id, &Expr::fvar(y_id.clone()))?;
            let alpha_y = replace(alpha, &x_id, &Expr::fvar(y_id.clone()))?;
            let rhs_y = replace(rhs, &x_id, &Expr::fvar(y_id.clone()))?;
            let mut motive_body = app_n(
                Expr::const_(Name::from_components(["Eq"]), vec![u.clone()]),
                [alpha_y, Expr::app(then_y, symm_h_vy), rhs_y],
            );
            for hyp in generalized.iter().rev() {
                let hyp_ty_y = replace(&hyp.type_, &x_id, &Expr::fvar(y_id.clone()))?;
                motive_body = Expr::forall_e(
                    hyp.user_name.clone(),
                    hyp_ty_y,
                    motive_body
                        .abstract_fvar(&hyp.id, 0)
                        .map_err(|_| scope_error())?,
                    BinderInfo::Default,
                );
            }
            let eq_val_y = app_n(
                Expr::const_(Name::from_components(["Eq"]), vec![u_eq.clone()]),
                [ty.clone(), val.clone(), Expr::fvar(y_id.clone())],
            );
            let inner_lam = Expr::lam(
                Name::from_components(["h"]),
                eq_val_y,
                motive_body
                    .abstract_fvar(&h_vy_id, 0)
                    .map_err(|_| scope_error())?,
                BinderInfo::Default,
            );
            let motive_eq = Expr::lam(
                local_x.user_name,
                ty.clone(),
                inner_lam
                    .abstract_fvar(&y_id, 0)
                    .map_err(|_| scope_error())?,
                BinderInfo::Default,
            );
            let hc_id = FVarId(self.fresh_name()?);
            let eq_left = app_n(
                Expr::const_(Name::from_components(["dite_eq_left"]), vec![u.clone()]),
                [
                    cond.clone(),
                    dec.clone(),
                    Expr::fvar(hc_id.clone()),
                    alpha.clone(),
                    then_fn.clone(),
                    else_fn.clone(),
                ],
            );
            let symm_hc = app_n(
                Expr::const_(Name::from_components(["Eq", "symm"]), vec![u_eq.clone()]),
                [
                    ty.clone(),
                    Expr::fvar(x_id.clone()),
                    val.clone(),
                    Expr::fvar(hc_id.clone()),
                ],
            );
            let eq_rec = app_n(
                Expr::const_(
                    Name::from_components(["Eq", "rec"]),
                    vec![Level::zero(), u_eq],
                ),
                [ty, val, motive_eq, base_proof, Expr::fvar(x_id), symm_hc],
            );
            let rest_proof = app_n(
                eq_rec,
                generalized.iter().map(|hyp| Expr::fvar(hyp.id.clone())),
            );
            let true_body = app_n(
                Expr::const_(Name::from_components(["Eq", "trans"]), vec![u.clone()]),
                [
                    alpha.clone(),
                    lhs.clone(),
                    Expr::app(then_fn.clone(), Expr::fvar(hc_id.clone())),
                    rhs.clone(),
                    eq_left,
                    rest_proof,
                ],
            );
            Expr::lam(
                Name::from_components(["hc"]),
                cond.clone(),
                true_body
                    .abstract_fvar(&hc_id, 0)
                    .map_err(|_| scope_error())?,
                BinderInfo::Default,
            )
        } else {
            let hc_id = FVarId(self.fresh_name()?);
            let saved = self.txn.lctx.len();
            self.txn.lctx.add_param(
                hc_id.clone(),
                Name::from_components(["hc"]),
                cond.clone(),
                BinderInfo::Default,
            );
            let then_applied = match then_fn.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, &Expr::fvar(hc_id.clone()))?,
                _ => Expr::app(then_fn.clone(), Expr::fvar(hc_id.clone())),
            };
            let rest = self.prove(&then_applied, rhs, hypotheses, level_params, depth + 1)?;
            self.txn.lctx.truncate(saved);
            let Some(rest_proof) = rest else {
                return Ok(None);
            };
            let eq_left = app_n(
                Expr::const_(Name::from_components(["dite_eq_left"]), vec![u.clone()]),
                [
                    cond.clone(),
                    dec.clone(),
                    Expr::fvar(hc_id.clone()),
                    alpha.clone(),
                    then_fn.clone(),
                    else_fn.clone(),
                ],
            );
            let true_body = app_n(
                Expr::const_(Name::from_components(["Eq", "trans"]), vec![u.clone()]),
                [
                    alpha.clone(),
                    lhs.clone(),
                    then_applied,
                    rhs.clone(),
                    eq_left,
                    rest_proof,
                ],
            );
            Expr::lam(
                Name::from_components(["hc"]),
                cond.clone(),
                true_body
                    .abstract_fvar(&hc_id, 0)
                    .map_err(|_| scope_error())?,
                BinderInfo::Default,
            )
        };

        // False branch: `fun (hnc : ¬cond) => Eq.trans (dite_eq_right hnc) rest_proof`.
        let not_cond = Expr::app(
            Expr::const_(Name::from_components(["Not"]), Vec::new()),
            cond.clone(),
        );
        let hnc_id = FVarId(self.fresh_name()?);
        let saved = self.txn.lctx.len();
        let else_applied = match else_fn.node() {
            ExprNode::Lam { body, .. } => self.substitute(body, &Expr::fvar(hnc_id.clone()))?,
            _ => Expr::app(else_fn.clone(), Expr::fvar(hnc_id.clone())),
        };
        // The outer dite_eq_right proof uses hnc. Keep it out of the next
        // literal's substitution context when the subtree does not use it.
        // Otherwise an irrelevant x ≠ v blocks generalization of x.
        if mentions(&else_applied, &hnc_id) {
            self.txn.lctx.add_param(
                hnc_id.clone(),
                Name::from_components(["hnc"]),
                not_cond.clone(),
                BinderInfo::Default,
            );
        }
        let rest = self.prove(&else_applied, rhs, hypotheses, level_params, depth + 1);
        self.txn.lctx.truncate(saved);
        let Some(rest_proof) = rest? else {
            return Ok(None);
        };
        let eq_right = app_n(
            Expr::const_(Name::from_components(["dite_eq_right"]), vec![u.clone()]),
            [
                cond.clone(),
                dec.clone(),
                Expr::fvar(hnc_id.clone()),
                alpha.clone(),
                then_fn.clone(),
                else_fn.clone(),
            ],
        );
        let false_body = app_n(
            Expr::const_(Name::from_components(["Eq", "trans"]), vec![u.clone()]),
            [
                alpha.clone(),
                lhs.clone(),
                else_applied,
                rhs.clone(),
                eq_right,
                rest_proof,
            ],
        );
        let false_branch = Expr::lam(
            Name::from_components(["hnc"]),
            not_cond,
            false_body
                .abstract_fvar(&hnc_id, 0)
                .map_err(|_| scope_error())?,
            BinderInfo::Default,
        );
        Ok(Some(app_n(
            Expr::const_(
                Name::from_components(["Decidable", "byCases"]),
                vec![Level::zero()],
            ),
            [cond.clone(), goal, dec.clone(), true_branch, false_branch],
        )))
    }

    /// A hypothesis `∀ ys, a = b → … → False` whose equations hold here by reflexivity, applied:
    /// a proof of `False`.
    fn refute(
        &mut self,
        hypotheses: &[FVarId],
        level_params: &[Name],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        for id in hypotheses {
            self.tick()?;
            let Some(local) = self.txn.lctx.find(id).cloned() else {
                continue;
            };
            // Open the `∀ ys` as holes to be matched, then the equations.
            let mut type_ = local.type_.clone();
            let mut holes: Vec<(FVarId, Option<Expr>)> = Vec::new();
            let mut equations = Vec::new();
            let saved = self.txn.lctx.len();
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = type_.node()
            {
                if body.has_loose_bvar(0) {
                    let hole = FVarId(self.fresh_name()?);
                    self.txn.lctx.add_param(
                        hole.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        BinderInfo::Default,
                    );
                    holes.push((hole.clone(), None));
                    type_ = self.substitute(body, &Expr::fvar(hole))?;
                } else {
                    equations.push(binder_type.clone());
                    type_ = self.substitute(body, &Expr::const_(Name::anonymous(), Vec::new()))?;
                }
            }
            let mut matched = true;
            for equation in &equations {
                let (head, args) = spine(equation);
                let (ExprNode::Const { name, .. }, [_, a, b]) = (head.node(), args.as_slice())
                else {
                    matched = false;
                    break;
                };
                if *name != Name::from_components(["Eq"]) {
                    matched = false;
                    break;
                }
                if !self.match_pattern(b, a, &mut holes)? {
                    matched = false;
                    break;
                }
            }
            let assignments: Option<Vec<Expr>> = holes.iter().map(|(_, v)| v.clone()).collect();
            let hole_ids: Vec<FVarId> = holes.iter().map(|(id, _)| id.clone()).collect();
            self.txn.lctx.truncate(saved);
            let (true, Some(assignments)) = (matched, assignments) else {
                continue;
            };
            // Every equation, instantiated, must hold by reflexivity.
            let mut proofs = Vec::new();
            let mut ok = true;
            for equation in &equations {
                let mut equation = equation.clone();
                for (hole, value) in hole_ids.iter().zip(&assignments) {
                    equation = replace(&equation, hole, value)?;
                }
                let (_, args) = spine(&equation);
                let [type_, a, b] = args.as_slice() else {
                    ok = false;
                    break;
                };
                if !self.closed_defeq(a, b, level_params)? {
                    ok = false;
                    break;
                }
                let level = self.sort_level_of(type_)?;
                proofs.push(app_n(
                    Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                    [type_.clone(), a.clone()],
                ));
            }
            if ok {
                return Ok(Some(app_n(
                    Expr::fvar(id.clone()),
                    assignments.into_iter().chain(proofs),
                )));
            }
        }
        Ok(None)
    }

    /// First-order matching of `pattern` (over `holes`) against `term`.
    fn match_pattern(
        &mut self,
        pattern: &Expr,
        term: &Expr,
        holes: &mut [(FVarId, Option<Expr>)],
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if let Some(id) = as_fvar(pattern)
            && let Some(slot) = holes.iter_mut().find(|(hole, _)| hole == id)
        {
            return Ok(match &slot.1 {
                Some(value) => value == term,
                None => {
                    slot.1 = Some(term.clone());
                    true
                }
            });
        }
        match self.injection(pattern, term) {
            Some(Ok(fields)) => {
                for (a, b) in fields {
                    if !self.match_pattern(&a, &b, holes)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Some(Err(())) => Ok(false),
            None => Ok(pattern == term),
        }
    }

    /// What `term` (in weak head normal form) is stuck on: a local a recursor eliminates, or a
    /// `Nat.beq` comparison with a literal.
    fn stuck(&mut self, term: &Expr) -> Result<Option<Stuck>, NatDefinitionElabError> {
        let mut current = term.clone();
        for _ in 0..MAX_DEPTH {
            self.tick()?;
            let (head, args) = spine(&current);
            if let ExprNode::Proj { expr, .. } = head.node() {
                current = self.whnf(expr)?;
                // A recursor eliminating a field of a pair is stuck on the
                // pair itself. Split its local so the projection can reduce.
                if let Some(id) = as_fvar(&current) {
                    return Ok(Some(Stuck::Variable(id.clone())));
                }
                continue;
            }
            let ExprNode::Const { name, .. } = head.node() else {
                return Ok(None);
            };
            if let Some(comparison) = self.literal_comparison(&current)? {
                return Ok(Some(self.comparison_or_variable(comparison)?));
            }
            let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(name).cloned() else {
                return Ok(None);
            };
            let major = (recursor.num_params
                + recursor.num_motives
                + recursor.num_minors
                + recursor.num_indices) as usize;
            let Some(major) = args.get(major) else {
                return Ok(None);
            };
            if let Some(comparison) = self.literal_comparison(major)? {
                return Ok(Some(self.comparison_or_variable(comparison)?));
            }
            let major = self.whnf(major)?;
            if let Some(id) = as_fvar(&major) {
                return Ok(Some(Stuck::Variable(id.clone())));
            }
            current = major;
        }
        Ok(None)
    }

    /// A comparison split by `Bool` cases when `Nat.eq_of_beq_eq_true` is declared, and by cases
    /// on its local otherwise.
    fn comparison_or_variable(
        &mut self,
        comparison: Expr,
    ) -> Result<Stuck, NatDefinitionElabError> {
        if self
            .txn
            .env
            .contains(&Name::from_components(["Nat", "eq_of_beq_eq_true"]))
        {
            return Ok(Stuck::Comparison(comparison));
        }
        let (_, args) = spine(&comparison);
        let left = self.whnf(&args[0])?;
        match as_fvar(&left) {
            Some(id) => Ok(Stuck::Variable(id.clone())),
            None => Err(scope_error()),
        }
    }

    /// `term` as `Nat.beq x n`, `x` a local and `n` a literal, when it is one.
    fn literal_comparison(&mut self, term: &Expr) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (head, args) = spine(term);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if *name != Name::from_components(["Nat", "beq"]) {
            return Ok(None);
        }
        let [left, right] = args.as_slice() else {
            return Ok(None);
        };
        let left = self.whnf(left)?;
        let right = self.whnf(right)?;
        Ok(match (as_fvar(&left), nat_literal(&right)) {
            (Some(_), Some(_)) => Some(term.clone()),
            _ => None,
        })
    }

    /// Cases on the local `id` by its type's recursor: each case proved with `id` replaced by
    /// the constructor applied to its fields, the hypotheses that mention it generalized.
    fn split_variable(
        &mut self,
        id: &FVarId,
        lhs: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(local) = self.txn.lctx.find(id).cloned() else {
            return Ok(None);
        };
        let type_ = self.whnf(&local.type_)?;
        let (head, arguments) = spine(&type_);
        let ExprNode::Const {
            name: inductive_name,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(inductive)) = self.txn.env.find(inductive_name).cloned()
        else {
            return Ok(None);
        };
        let num_params = inductive.num_params as usize;
        if arguments.len() != num_params + inductive.num_indices as usize {
            return Ok(None);
        }
        let (params, indices) = arguments.split_at(num_params);
        let recursor_name = Name::str(inductive_name.clone(), "rec");
        let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(&recursor_name).cloned() else {
            return Ok(None);
        };
        if recursor.num_motives != 1 || recursor.num_indices != inductive.num_indices {
            return Ok(None);
        }
        // A split on V α n varies n as well as the value. Only distinct
        // index variables can be abstracted directly. A fixed index or a
        // parameter depending on an index needs equality transport.
        let mut varying = Vec::with_capacity(indices.len() + 1);
        for index in indices {
            self.tick()?;
            let Some(index) = as_fvar(index) else {
                return Ok(None);
            };
            if varying.contains(index) || params.iter().any(|p| mentions(p, index)) {
                return Ok(None);
            }
            varying.push(index.clone());
        }
        varying.push(id.clone());
        let motive_arity = varying.len();
        let context = self.txn.lctx.clone();
        let mut generalized = Vec::new();
        for decl in context.decls() {
            self.tick()?;
            if let Some(position) = varying.iter().position(|v| *v == decl.id) {
                if decl.value.is_some()
                    || varying[position..].iter().any(|v| mentions(&decl.type_, v))
                {
                    return Ok(None);
                }
            } else if varying.iter().any(|v| mentions(&decl.type_, v)) {
                // Revert the transitive dependents in telescope order. For
                // example a bound proof in a Fin pattern or dependent arguments
                // `(h : j < n + 1) (h2 : i ≤ j) (x : motive ⟨j, h⟩)` must get
                // specialized types in each constructor case.
                if decl.value.is_some() {
                    return Ok(None);
                }
                varying.push(decl.id.clone());
                generalized.push(decl.clone());
            }
        }
        let mut goal = self.equation_type(lhs, rhs)?;
        for dependent in generalized.iter().rev() {
            goal = Expr::forall_e(
                dependent.user_name.clone(),
                dependent.type_.clone(),
                goal.abstract_fvar(&dependent.id, 0)
                    .map_err(|_| scope_error())?,
                dependent.binder_info,
            );
        }
        let mut motive = goal;
        for variable in varying[..motive_arity].iter().rev() {
            let binder = self.txn.lctx.find(variable).ok_or_else(scope_error)?;
            motive = Expr::lam(
                binder.user_name.clone(),
                binder.type_.clone(),
                motive
                    .abstract_fvar(variable, 0)
                    .map_err(|_| scope_error())?,
                binder.binder_info,
            );
        }
        // `T.rec.{0, us}`: the motive's universe first, when the recursor has one.
        let mut recursor_levels = levels.clone();
        if recursor.base.level_params.len() == levels.len() + 1 {
            recursor_levels.insert(0, Level::zero());
        } else if recursor.base.level_params.len() != levels.len() {
            return Ok(None);
        }
        let mut recursor_type = self.instantiate_params(
            &recursor.base.type_,
            &recursor.base.level_params,
            &recursor_levels,
        )?;
        let mut term = Expr::const_(recursor_name, recursor_levels);
        for argument in params.iter().chain(std::iter::once(&motive)) {
            let ExprNode::ForallE { body, .. } = recursor_type.node() else {
                return Ok(None);
            };
            recursor_type = self.substitute(body, argument)?;
            term = Expr::app(term, argument.clone());
        }
        for rule in &recursor.rules {
            let ExprNode::ForallE {
                binder_type: minor_type,
                body,
                ..
            } = recursor_type.node()
            else {
                return Ok(None);
            };
            let (minor_type, body) = (minor_type.clone(), body.clone());
            let minor = self.minor_premise(
                &minor_type,
                rule.nfields as usize,
                &generalized,
                hypotheses,
                level_params,
                depth,
            );
            self.txn.lctx = context.clone();
            let Some(minor) = minor? else {
                return Ok(None);
            };
            recursor_type = self.substitute(&body, &minor)?;
            term = Expr::app(term, minor);
        }
        term = Expr::app(app_n(term, indices.iter().cloned()), Expr::fvar(id.clone()));
        Ok(Some(app_n(
            term,
            generalized
                .iter()
                .map(|hypothesis| Expr::fvar(hypothesis.id.clone())),
        )))
    }

    /// One recursor minor premise: `fun fields ihs dependents => proof`.
    fn minor_premise(
        &mut self,
        minor_type: &Expr,
        fields: usize,
        generalized: &[LocalDecl],
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        // Generalized locals are replaced in the case by their instances.
        let mut lctx = LocalContext::new();
        for local in self.txn.lctx.decls() {
            if !generalized.iter().any(|g| g.id == local.id) {
                tactics::eliminate::add_local(&mut lctx, local);
            }
        }
        self.txn.lctx = lctx;
        let mut type_ = minor_type.clone();
        let mut binders: Vec<LocalDecl> = Vec::new();
        let start = self.txn.lctx.len();
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = type_.node()
        {
            let name = if binders.len() < fields {
                binder_name.clone()
            } else {
                Name::from_components(["ih"])
            };
            let local = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(local.clone(), name, binder_type.clone(), *binder_info);
            binders.push(
                self.txn
                    .lctx
                    .find(&local)
                    .cloned()
                    .ok_or_else(scope_error)?,
            );
            type_ = self.substitute(body, &Expr::fvar(local))?;
        }
        if binders.len() < fields {
            return Ok(None);
        }
        // This is case analysis. Bind the induction hypotheses in the minor
        // but keep only the constructor fields in scope for proof search.
        self.txn.lctx.truncate(start + fields);
        // The recursor supplies the constructor's actual indices. Reducing
        // its motive specializes the whole telescope, including earlier
        // dependent binders used in later domains and both sides of the goal.
        let mut goal = self.head_beta(type_)?;
        let mut new_hypotheses: Vec<FVarId> = hypotheses
            .iter()
            .filter(|other| !generalized.iter().any(|g| &g.id == *other))
            .cloned()
            .collect();
        for dependent in generalized {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = goal.node()
            else {
                return Ok(None);
            };
            let local = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                local.clone(),
                dependent.user_name.clone(),
                binder_type.clone(),
                dependent.binder_info,
            );
            goal = self.substitute(body, &Expr::fvar(local.clone()))?;
            binders.push(
                self.txn
                    .lctx
                    .find(&local)
                    .cloned()
                    .ok_or_else(scope_error)?,
            );
            if hypotheses.contains(&dependent.id) {
                new_hypotheses.push(local);
            }
        }
        let (head, args) = spine(&goal);
        let (ExprNode::Const { name, .. }, [_, lhs, rhs]) = (head.node(), args.as_slice()) else {
            return Ok(None);
        };
        if *name != Name::from_components(["Eq"]) {
            return Ok(None);
        }
        let Some(mut proof) = self.prove(lhs, rhs, &new_hypotheses, level_params, depth + 1)?
        else {
            return Ok(None);
        };
        for local in binders.iter().rev() {
            proof = Expr::lam(
                local.user_name.clone(),
                local.type_.clone(),
                proof
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| scope_error())?,
                local.binder_info,
            );
        }
        Ok(Some(proof))
    }

    /// `Bool` cases on a literal comparison `Nat.beq x n` the unfolded left side is stuck on:
    /// `true` gives `x = n` (`Nat.eq_of_beq_eq_true`), which a hypothesis refutes or which is
    /// substituted; `false` reduces the comparison.
    fn split_comparison(
        &mut self,
        comparison: &Expr,
        unfolded: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (_, args) = spine(comparison);
        let [variable, literal] = args.as_slice() else {
            return Ok(None);
        };
        let variable = self.whnf(variable)?;
        let literal = self.whnf(literal)?;
        let (variable, literal) = (&variable, &literal);
        let Some(id) = as_fvar(variable).cloned() else {
            return Ok(None);
        };
        let bool_type = Expr::const_(Name::from_components(["Bool"]), Vec::new());
        let bool_value =
            |text: &str| Expr::const_(Name::from_components(["Bool", text]), Vec::new());
        // Generalize the comparison in the unfolded goal.
        let hole = FVarId(self.fresh_name()?);
        let saved = self.txn.lctx.clone();
        self.txn.lctx.add_param(
            hole.clone(),
            Name::from_components(["b"]),
            bool_type.clone(),
            BinderInfo::Default,
        );
        let abstracted = abstract_term(unfolded, comparison, &Expr::fvar(hole.clone()));
        let goal = self.equation_type(&abstracted, rhs)?;
        let one = Level::zero().succ().map_err(|_| scope_error())?;
        let equation = app_n(
            Expr::const_(Name::from_components(["Eq"]), vec![one.clone()]),
            [
                bool_type.clone(),
                comparison.clone(),
                Expr::fvar(hole.clone()),
            ],
        );
        let motive_body = Expr::forall_e(
            Name::from_components(["h"]),
            equation,
            goal,
            BinderInfo::Default,
        );
        let motive = Expr::lam(
            Name::from_components(["b"]),
            bool_type.clone(),
            motive_body
                .abstract_fvar(&hole, 0)
                .map_err(|_| scope_error())?,
            BinderInfo::Default,
        );
        self.txn.lctx = saved.clone();
        let mut cases = Vec::new();
        for value in ["false", "true"] {
            let constant = bool_value(value);
            let h = FVarId(self.fresh_name()?);
            let equation = app_n(
                Expr::const_(Name::from_components(["Eq"]), vec![one.clone()]),
                [bool_type.clone(), comparison.clone(), constant.clone()],
            );
            self.txn.lctx.add_param(
                h.clone(),
                Name::from_components(["h"]),
                equation,
                BinderInfo::Default,
            );
            let lhs = abstract_term(unfolded, comparison, &constant);
            let proof = if value == "true" {
                // `x = n`, then the hypotheses with `x` replaced by `n`.
                let equal = app_n(
                    Expr::const_(
                        Name::from_components(["Nat", "eq_of_beq_eq_true"]),
                        Vec::new(),
                    ),
                    [variable.clone(), literal.clone(), Expr::fvar(h.clone())],
                );
                self.prove_with_equation(
                    &id,
                    literal,
                    &equal,
                    &lhs,
                    rhs,
                    hypotheses,
                    level_params,
                    depth,
                )?
            } else {
                self.prove(&lhs, rhs, hypotheses, level_params, depth + 1)?
            };
            let Some(proof) = proof else {
                self.txn.lctx = saved;
                return Ok(None);
            };
            cases.push(Expr::lam(
                Name::from_components(["h"]),
                self.txn
                    .lctx
                    .find(&h)
                    .map(|l| l.type_.clone())
                    .ok_or_else(scope_error)?,
                proof.abstract_fvar(&h, 0).map_err(|_| scope_error())?,
                BinderInfo::Default,
            ));
            self.txn.lctx = saved.clone();
        }
        let refl = app_n(
            Expr::const_(Name::from_components(["Eq", "refl"]), vec![one]),
            [bool_type, comparison.clone()],
        );
        let recursor = app_n(
            Expr::const_(Name::from_components(["Bool", "rec"]), vec![Level::zero()]),
            [
                motive,
                cases[0].clone(),
                cases[1].clone(),
                comparison.clone(),
                refl,
            ],
        );
        Ok(Some(recursor))
    }

    /// With `equal : x = n`, a hypothesis instantiated at `n` refutes the case, or the goal at
    /// `n` is proved and transported back along `equal`.
    #[allow(clippy::too_many_arguments)]
    fn prove_with_equation(
        &mut self,
        id: &FVarId,
        literal: &Expr,
        equal: &Expr,
        lhs: &Expr,
        rhs: &Expr,
        hypotheses: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        // Each hypothesis at `x := n`, as `h (eq ▸ …)`: refute with the specialized types.
        let saved = self.txn.lctx.clone();
        let mut specialized = Vec::new();
        let mut definitions = Vec::new();
        for hypothesis in hypotheses {
            let Some(local) = self.txn.lctx.find(hypothesis).cloned() else {
                continue;
            };
            if !mentions(&local.type_, id) {
                specialized.push(hypothesis.clone());
                continue;
            }
            let type_ = replace(&local.type_, id, literal)?;
            // `Eq.mpr`-free: `@Eq.rec Nat x (fun y _ => T[y]) h n equal : T[n]`.
            let motive = {
                let y = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    y.clone(),
                    Name::from_components(["y"]),
                    nat_type(),
                    BinderInfo::Default,
                );
                let body = replace(&local.type_, id, &Expr::fvar(y.clone()))?;
                let one = Level::zero().succ().map_err(|_| scope_error())?;
                let eq_type = app_n(
                    Expr::const_(Name::from_components(["Eq"]), vec![one]),
                    [nat_type(), Expr::fvar(id.clone()), Expr::fvar(y.clone())],
                );
                let inner = Expr::lam(
                    Name::from_components(["h"]),
                    eq_type,
                    body.lift_loose(0, 1).map_err(|_| scope_error())?,
                    BinderInfo::Default,
                );
                let motive = Expr::lam(
                    Name::from_components(["y"]),
                    nat_type(),
                    inner.abstract_fvar(&y, 0).map_err(|_| scope_error())?,
                    BinderInfo::Default,
                );
                self.txn.lctx.truncate(self.txn.lctx.len() - 1);
                motive
            };
            let value = app_n(
                Expr::const_(
                    Name::from_components(["Eq", "rec"]),
                    vec![
                        Level::zero(),
                        Level::zero().succ().map_err(|_| scope_error())?,
                    ],
                ),
                [
                    nat_type(),
                    Expr::fvar(id.clone()),
                    motive,
                    Expr::fvar(hypothesis.clone()),
                    literal.clone(),
                    equal.clone(),
                ],
            );
            let new = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_let(new.clone(), local.user_name.clone(), type_, value);
            definitions.push(new.clone());
            specialized.push(new);
        }
        let refuted = self.refute(&specialized, level_params)?;
        let result = match refuted {
            Some(contradiction) => {
                let goal = self.equation_type(lhs, rhs)?;
                let mut proof = app_n(
                    Expr::const_(
                        Name::from_components(["False", "elim"]),
                        vec![Level::zero()],
                    ),
                    [goal, contradiction],
                );
                for definition in definitions.iter().rev() {
                    let local = self
                        .txn
                        .lctx
                        .find(definition)
                        .cloned()
                        .ok_or_else(scope_error)?;
                    proof = Expr::let_e(
                        local.user_name,
                        local.type_,
                        local
                            .value
                            .unwrap_or_else(|| Expr::fvar(definition.clone())),
                        proof
                            .abstract_fvar(definition, 0)
                            .map_err(|_| scope_error())?,
                        false,
                    );
                }
                Some(proof)
            }
            None => {
                let _ = depth;
                None
            }
        };
        self.txn.lctx = saved;
        Ok(result)
    }
}

type DiteHead = (Vec<Level>, Vec<Expr>);

enum Stuck {
    Variable(FVarId),
    /// `Nat.beq x n`, `x` a local and `n` a literal.
    Comparison(Expr),
}

fn nat_type() -> Expr {
    Expr::const_(Name::from_components(["Nat"]), Vec::new())
}

/// `expr` with each occurrence of `term` (outside binders that capture its locals) replaced.
fn abstract_term(expr: &Expr, term: &Expr, replacement: &Expr) -> Expr {
    if expr == term {
        return replacement.clone();
    }
    match expr.node() {
        ExprNode::App { f, a } => Expr::app(
            abstract_term(f, term, replacement),
            abstract_term(a, term, replacement),
        ),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            abstract_term(binder_type, term, replacement),
            abstract_term(body, term, replacement),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            abstract_term(binder_type, term, replacement),
            abstract_term(body, term, replacement),
            *binder_info,
        ),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Expr::let_e(
            decl_name.clone(),
            abstract_term(type_, term, replacement),
            abstract_term(value, term, replacement),
            abstract_term(body, term, replacement),
            *non_dep,
        ),
        ExprNode::MData { data, expr } => {
            Expr::mdata(data.clone(), abstract_term(expr, term, replacement))
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => Expr::proj(
            struct_name.clone(),
            *idx,
            abstract_term(expr, term, replacement),
        ),
        _ => expr.clone(),
    }
}
