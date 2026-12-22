//! Proof irrelevance for the native equation worklist (plan §10.2).
//!
//! Candidate type synthesis only selects this rung. K1 checks an application
//! of `(fun (P : Prop) (x y : P) => x)` to the original proposition and BOTH
//! proofs before the equation can disappear. This checks `P : Prop` and each
//! proof's type, rather than mistaking a syntactic result type for evidence.
//! No proof metavariable is assigned or generalized here. Open proof obligations
//! stay open; later assignments can make a postponed equation checkable.
use super::*;
use fln_core::expr::BinderInfo;
use fln_core::options::KVMap;

pub(super) enum ProofIrrelevance {
    Solved,
    NotAProof,
    Unresolved,
}

enum PropClassification {
    Prop,
    NonProp,
    Unknown,
}

impl Engine<'_> {
    /// Assignment-free proof-irrelevance check for singleton-recursor K-reduction:
    /// if both `left` and `right` are proofs whose synthesized types classify as
    /// `Prop`, return `Some((left_type, right_type))` so K-reduction can compare
    /// their propositions on its pending stack.
    pub(super) fn k_proof_irrelevance_types(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        if self.k_proof_irrelevance_depth >= 4
            || left.has_expr_mvar()
            || right.has_expr_mvar()
            || self.is_definitely_non_prop(left, locals)?
            || self.is_definitely_non_prop(right, locals)?
        {
            return Ok(None);
        }
        self.k_proof_irrelevance_depth += 1;
        let result = (|| {
            let Some(left_type) = self.eta_neutral_type(left, locals)? else {
                return Ok(None);
            };
            if !matches!(
                self.classify_proof_type(&left_type, locals)?,
                PropClassification::Prop
            ) {
                return Ok(None);
            }
            let Some(right_type) = self.eta_neutral_type(right, locals)? else {
                return Ok(None);
            };
            if !matches!(
                self.classify_proof_type(&right_type, locals)?,
                PropClassification::Prop
            ) {
                return Ok(None);
            }
            Ok(Some((left_type, right_type)))
        })();
        self.k_proof_irrelevance_depth -= 1;
        result
    }

    pub(super) fn proof_irrelevance(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<ProofIrrelevance, UnificationError> {
        // Fast syntactic check (analogous to Lean's `isProofQuick`): terms whose
        // type is syntactically a `Sort` or a `Type`-valued inductive (e.g.
        // structure constructors, class projections, and `Type`-valued instances)
        // can never inhabit `Prop` by the CIC `imax` law. Skipping `eta_neutral_type`
        // avoids repeated `eta_specialize`/`substitute`/`whnf` walks on deep
        // typeclass diamonds.
        if self.is_definitely_non_prop(left, locals)?
            || self.is_definitely_non_prop(right, locals)?
        {
            return Ok(ProofIrrelevance::NotAProof);
        }
        // Neutral synthesis is a hint; the final guard still checks BOTH original
        // proofs. In particular, synthesizing an application type does not prove
        // that its arguments are well-typed.
        let mut left_type = self.eta_neutral_type(left, locals)?;
        let left_neutral = left_type.is_some();
        // A known non-proof type rules this rung out. In particular, do not
        // reconstruct the other side's entire recursor telescope for each
        // impossible rewrite occurrence. The final guard is unchanged for
        // every pair that can actually select proof irrelevance.
        if let Some(type_) = &left_type {
            match self.classify_proof_type(type_, locals)? {
                PropClassification::Prop => {}
                PropClassification::NonProp => return Ok(ProofIrrelevance::NotAProof),
                PropClassification::Unknown => return Ok(ProofIrrelevance::Unresolved),
            }
        }
        let mut right_type = self.eta_neutral_type(right, locals)?;
        if left_type.is_none() {
            let Some(right_type) = &right_type else {
                return Ok(ProofIrrelevance::Unresolved);
            };
            match self.classify_proof_type(right_type, locals)? {
                PropClassification::Prop => {}
                PropClassification::NonProp => return Ok(ProofIrrelevance::NotAProof),
                PropClassification::Unknown => return Ok(ProofIrrelevance::Unresolved),
            }
        }
        // A proof lambda has no neutral type hint. Infer its actual telescope
        // before using K1 as a guard; borrowing the other proof's type would
        // let unrestricted kernel conversion hide a forbidden opaque domain.
        if left_type.is_none() {
            left_type = self.assignment_value_type(left, locals)?;
        }
        if right_type.is_none() {
            right_type = self.assignment_value_type(right, locals)?;
        }
        let (Some(proposition), Some(_)) = (left_type.as_ref(), right_type.as_ref()) else {
            return Ok(ProofIrrelevance::Unresolved);
        };
        // A Pi can itself be a proposition by impredicativity. Opening its
        // codomain also lets type-directed inference work below dependent binders.
        if !left_neutral {
            match self.classify_proof_type(proposition, locals)? {
                PropClassification::Prop => {}
                PropClassification::NonProp => return Ok(ProofIrrelevance::NotAProof),
                PropClassification::Unknown => return Ok(ProofIrrelevance::Unresolved),
            }
        }
        let mut closed_type_equation = None;
        let mut level_only_type_equation = None;
        if let (Some(left_type), Some(right_type)) = (&left_type, &right_type) {
            let left_type = self.instantiate(left_type)?;
            let right_type = self.instantiate(right_type)?;
            if !same_terms(&left_type, &right_type, &mut self.meter)? {
                if !matches!(
                    self.classify_proof_type(&right_type, locals)?,
                    PropClassification::Prop
                ) {
                    return Ok(ProofIrrelevance::Unresolved);
                }
                if left_type.has_expr_mvar() || right_type.has_expr_mvar() {
                    // The original proof pair must return through the guard
                    // after assignments advance; no unresolved proof disappears.
                    pending.push_front((left_type, right_type, locals.clone()));
                    return Err(UnificationError::Deferred(
                        UnificationDeferred::UnsupportedEquation,
                    ));
                }
                if left_type.has_level_mvar() || right_type.has_level_mvar() {
                    level_only_type_equation = Some((left_type, right_type, locals.clone()));
                } else {
                    closed_type_equation = Some((left_type, right_type, locals.clone()));
                }
            }
        }
        let proposition = self.instantiate(proposition)?;
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        if proposition.has_expr_mvar()
            || proposition.has_loose_bvars()
            || left.has_loose_bvars()
            || right.has_loose_bvars()
        {
            // Type inference cannot erase a residual proof obligation.
            return Ok(ProofIrrelevance::Unresolved);
        }
        let checked = if left.has_expr_mvar() || right.has_expr_mvar() {
            // Never bypass an assignable metavariable-headed equation (bare `?m =?= v`
            // or applied `?f a₁ ... aₖ =?= v`): Lean 4's `isDefEqQuick`
            // (`Lean/Meta/ExprDefEq.lean:2066-2074`) routes assignable mvar heads to
            // `processAssignment'` and only falls back to `isDefEqProofIrrel` when
            // neither head is assignable (e.g. postponed `SyntheticOpaque` `by simp`
            // tactic holes in `Option.get_pbind` / `Option.get_ite`, or non-mvar-headed
            // compound proof terms carrying unassigned proof metavariables). Abstracting
            // each mvar with a closed declared type into a hypothetical `FVar` strictly
            // for the K1 check then proves both terms inhabit `proposition : Prop` for
            // every future assignment while leaving the mvars unassigned for their
            // owning tactics / declaration checking to discharge.
            let has_assignable_mvar_head = |mut expr: &Expr| -> bool {
                loop {
                    match expr.node() {
                        ExprNode::App { f, .. } => expr = f,
                        ExprNode::MData { expr: inner, .. } => expr = inner,
                        ExprNode::MVar { id } => {
                            return self.work.mvars.get_decl(id).is_some_and(|decl| {
                                decl.kind != MetavarKind::SyntheticOpaque
                                    && self.work.mvars.assignment_permitted(id)
                                    && decl.depth <= self.budget.max_metavar_depth
                            });
                        }
                        _ => return false,
                    }
                }
            };
            if has_assignable_mvar_head(&left) || has_assignable_mvar_head(&right) {
                return Ok(ProofIrrelevance::Unresolved);
            }
            let Some((check_left, check_right, check_locals)) =
                self.abstract_proof_mvars(&left, &right, locals)?
            else {
                return Ok(ProofIrrelevance::Unresolved);
            };
            self.check_typed_pair(
                proposition,
                Level::zero(),
                check_left,
                check_right,
                &check_locals,
            )?
        } else {
            self.check_typed_pair(proposition, Level::zero(), left, right, locals)?
        };
        if !checked && let Some(equation) = level_only_type_equation {
            // Distinct universe metavariables across `left_type` and
            // `right_type` could not be validated with independent generalized
            // universes; defer so the unifier equates those universe holes.
            pending.push_front(equation);
            return Err(UnificationError::Deferred(
                UnificationDeferred::UnsupportedEquation,
            ));
        }
        if checked && let Some(equation) = closed_type_equation.or(level_only_type_equation) {
            // K1 validates both original proofs but has broader delta rules.
            // Publication also requires their types to compare at the caller's
            // transparency, except that under `.reducible` / `.instances` /
            // `.implicit` transparency we mirror Lean 4's `isDefEqProofIrrel` /
            // `withProofIrrelTransparency` (`Lean/Meta/ExprDefEq.lean:1925-1944`),
            // checking the closed type equation at `.default` transparency so
            // semireducible and `implicit_reducible` definitions (`Option.bind`,
            // `Option.unattach`, `List.length`) unfold while `@[irreducible]`
            // definitions remain opaque.
            if matches!(
                self.budget.transparency,
                UnificationTransparency::Abbreviations
                    | UnificationTransparency::Instances
                    | UnificationTransparency::Implicit
            ) {
                let (left_ty, right_ty, eq_locals) = equation;
                if !self.try_frozen_query(
                    left_ty,
                    right_ty,
                    eq_locals,
                    UnificationTransparency::Default,
                )? {
                    return Ok(ProofIrrelevance::Unresolved);
                }
            } else {
                pending.push_front(equation);
            }
        }
        Ok(if checked {
            ProofIrrelevance::Solved
        } else {
            ProofIrrelevance::Unresolved
        })
    }

    /// O(1) syntactic non-proof filter: returns `true` only when CIC typing
    /// guarantees `expr` cannot inhabit `Prop` (i.e., its type is `Sort _` or a
    /// `Π`-chain ending in `Sort _` or an inductive whose sort is `is_never_zero`).
    fn is_definitely_non_prop(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let mut head = expr;
        let mut arity = 0usize;
        loop {
            self.meter.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arity += 1;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        // By CIC's Pi-formation `imax` law, `(fun x => body) : ∀ x, T` inhabits
        // `Prop` iff `T : Prop` (i.e., `body` is a proof). Peeling unapplied
        // lambdas to their body rejects predicates (`fun x => Exists ...`,
        // `fun x => And ...`, `fun x => Eq ...`) in O(1) without calling
        // `assignment_value_type`.
        let mut peeled_lam = false;
        if arity == 0 && matches!(head.node(), ExprNode::Lam { .. }) {
            peeled_lam = true;
            loop {
                self.meter.tick()?;
                match head.node() {
                    ExprNode::Lam { body, .. } => head = body,
                    ExprNode::MData { expr, .. } => head = expr,
                    _ => break,
                }
            }
            loop {
                self.meter.tick()?;
                match head.node() {
                    ExprNode::App { f, .. } => {
                        arity += 1;
                        head = f;
                    }
                    ExprNode::MData { expr, .. } => head = expr,
                    _ => break,
                }
            }
        }
        let mut binder_types: Vec<&Expr> = Vec::new();
        let head_type: &Expr = match head.node() {
            ExprNode::Sort { .. } | ExprNode::ForallE { .. } | ExprNode::Lit { .. } => {
                return Ok(true);
            }
            ExprNode::FVar { id } => {
                let Some(local) = locals.find(id) else {
                    return Ok(false);
                };
                &local.type_
            }
            ExprNode::MVar { id } if !peeled_lam => {
                let Some(decl) = self.work.mvars.get_decl(id) else {
                    return Ok(false);
                };
                &decl.type_
            }
            ExprNode::Const { name, .. } => {
                let Some(info) = self.work.env.find(name) else {
                    return Ok(false);
                };
                if matches!(info, ConstantInfo::Induct(_)) {
                    return Ok(true);
                }
                &info.constant_val().type_
            }
            ExprNode::Proj {
                struct_name, idx, ..
            } => {
                let Some(ConstantInfo::Induct(family)) = self.work.env.find(struct_name) else {
                    return Ok(false);
                };
                let [ctor_name] = family.ctors.as_slice() else {
                    return Ok(false);
                };
                let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(ctor_name) else {
                    return Ok(false);
                };
                let target = (ctor.num_params as usize).saturating_add(*idx as usize);
                let mut cursor = &ctor.base.type_;
                let mut seen = 0usize;
                loop {
                    self.meter.tick()?;
                    match cursor.node() {
                        ExprNode::MData { expr, .. } => cursor = expr,
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            if seen == target {
                                break binder_type;
                            }
                            binder_types.push(binder_type);
                            seen += 1;
                            cursor = body;
                        }
                        _ => return Ok(false),
                    }
                }
            }
            _ => return Ok(false),
        };
        let mut cursor = head_type;
        let mut foralls = 0usize;
        loop {
            self.meter.tick()?;
            match cursor.node() {
                ExprNode::MData { expr, .. } => cursor = expr,
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    binder_types.push(binder_type);
                    foralls += 1;
                    cursor = body;
                }
                _ => break,
            }
        }
        let mut codomain_head = cursor;
        loop {
            self.meter.tick()?;
            match codomain_head.node() {
                ExprNode::App { f, .. } => codomain_head = f,
                ExprNode::MData { expr, .. } => codomain_head = expr,
                _ => break,
            }
        }
        // A Type-valued codomain (Sort (never_zero), Type-valued inductive, or a
        // type-constructor binder `f : ... → Sort (never_zero)`) guarantees by CIC
        // `imax` that neither the expression nor any application of it inhabits `Prop`.
        match codomain_head.node() {
            ExprNode::Sort { .. } if arity <= foralls => Ok(true),
            ExprNode::Const { name, .. } => {
                let Some(ConstantInfo::Induct(induct)) = self.work.env.find(name) else {
                    return Ok(false);
                };
                let mut ind_cursor = &induct.base.type_;
                loop {
                    self.meter.tick()?;
                    match ind_cursor.node() {
                        ExprNode::MData { expr, .. } => ind_cursor = expr,
                        ExprNode::ForallE { body, .. } => ind_cursor = body,
                        ExprNode::Sort { level } => return Ok(level.is_never_zero()),
                        _ => return Ok(false),
                    }
                }
            }
            ExprNode::FVar { id } => {
                let Some(local) = locals.find(id) else {
                    return Ok(false);
                };
                let mut local_cursor = &local.type_;
                loop {
                    self.meter.tick()?;
                    match local_cursor.node() {
                        ExprNode::MData { expr, .. } => local_cursor = expr,
                        ExprNode::ForallE { body, .. } => local_cursor = body,
                        ExprNode::Sort { level } => return Ok(level.is_never_zero()),
                        _ => return Ok(false),
                    }
                }
            }
            ExprNode::BVar { idx } => {
                let Some(mut binder_cursor) = usize::try_from(*idx)
                    .ok()
                    .and_then(|offset| {
                        binder_types
                            .len()
                            .checked_sub(1)
                            .and_then(|last| last.checked_sub(offset))
                    })
                    .and_then(|pos| binder_types.get(pos).copied())
                else {
                    return Ok(false);
                };
                loop {
                    self.meter.tick()?;
                    match binder_cursor.node() {
                        ExprNode::MData { expr, .. } => binder_cursor = expr,
                        ExprNode::ForallE { body, .. } => binder_cursor = body,
                        ExprNode::Sort { level } => return Ok(level.is_never_zero()),
                        _ => return Ok(false),
                    }
                }
            }
            _ => Ok(false),
        }
    }

    /// A metered selection hint, never a typing judgment. A definite Prop result
    /// is required: this cannot default an unknown universe to zero. Domains and
    /// application arguments are validated later by the ordinary K1 guard.
    fn classify_proof_type(
        &mut self,
        proposition: &Expr,
        locals: &LocalContext,
    ) -> Result<PropClassification, UnificationError> {
        let mut type_ = if proposition.has_expr_mvar() || proposition.has_level_mvar() {
            self.instantiate(proposition)?
        } else {
            proposition.clone()
        };
        let mut context = locals.clone();
        loop {
            self.meter.node()?;
            if !matches!(
                type_.node(),
                ExprNode::Sort { .. } | ExprNode::ForallE { .. }
            ) {
                type_ = self.whnf(&type_, &context)?;
            }
            if let ExprNode::Sort { .. } = type_.node() {
                // `Sort u : Sort (succ u)`, which is never `Prop`.
                return Ok(PropClassification::NonProp);
            }
            if let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = type_.node()
            {
                if !body.has_loose_bvars() {
                    type_ = body.clone();
                    continue;
                }
                let id = self.fresh()?;
                let argument = Expr::fvar(id.clone());
                let domain = self.instantiate(binder_type)?;
                let body = self.substitute(body, &argument)?;
                context.add_param(id.clone(), id.0, domain, *binder_info);
                type_ = body;
                continue;
            }
            let Some(sort) = self.eta_neutral_type(&type_, &context)? else {
                return Ok(PropClassification::Unknown);
            };
            let ExprNode::Sort { level } = sort.node() else {
                return Ok(PropClassification::Unknown);
            };
            let simplified = normalize::simplify(level, &mut self.meter)?;
            return Ok(if simplified.is_zero() {
                PropClassification::Prop
            } else if simplified.is_never_zero() {
                PropClassification::NonProp
            } else {
                PropClassification::Unknown
            });
        }
    }

    /// Check both original inhabitants, not merely their synthesized types.
    /// Also shared by zero-field structure eta, where the sort need not be Prop.
    /// This is a typing guard, not a conversion or declaration-publication API.
    pub(super) fn check_typed_pair(
        &mut self,
        type_: Expr,
        sort: Level,
        left: Expr,
        right: Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let bv = |index| Expr::bvar(index).expect("fixed proof guard indices pack");
        let anonymous = Name::anonymous();
        let guard = Expr::lam(
            anonymous.clone(),
            Expr::sort(sort),
            Expr::lam(
                anonymous.clone(),
                bv(0),
                Expr::lam(anonymous, bv(1), bv(1), BinderInfo::Default),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let value = Expr::app(Expr::app(Expr::app(guard, type_.clone()), left), right);
        if [&type_, &value]
            .iter()
            .any(|term| term.has_expr_mvar() || term.has_loose_bvars())
        {
            return Ok(false);
        }
        // Close only the transitive closure of locals referenced by `type_`,
        // `left`, and `right`, retaining lets as lets. An unrelated hypothesis
        // whose type still holds an unassigned metavariable (such as `simpa`'s
        // synthetic `using` local carrying a postponed `by ...` tactic hole)
        // must not block a closed K1 proof-irrelevance check.
        let mut seen = HashSet::new();
        for local in locals.decls() {
            self.meter.node()?;
            if !seen.insert(local.id.clone()) {
                return Ok(false);
            }
        }
        let mut needed: HashSet<FVarId> = HashSet::new();
        needed.extend(self.scan(&type_)?.fvars);
        needed.extend(self.scan(&value)?.fvars);
        let mut selected: Vec<(FVarId, Name, BinderInfo, Expr, Option<Expr>)> = Vec::new();
        for local in locals.decls().iter().rev() {
            self.meter.node()?;
            if !needed.contains(&local.id) {
                continue;
            }
            let domain = self.instantiate(&local.type_)?;
            if domain.has_expr_mvar() || domain.has_loose_bvars() {
                return Ok(false);
            }
            needed.extend(self.scan(&domain)?.fvars);
            let local_value = if let Some(raw_val) = &local.value {
                let instantiated = self.instantiate(raw_val)?;
                if instantiated.has_expr_mvar() || instantiated.has_loose_bvars() {
                    return Ok(false);
                }
                needed.extend(self.scan(&instantiated)?.fvars);
                Some(instantiated)
            } else {
                None
            };
            selected.push((
                local.id.clone(),
                local.user_name.clone(),
                local.binder_info,
                domain,
                local_value,
            ));
        }
        let mut telescope = LocalContext::new();
        for (id, user_name, binder_info, domain, local_value) in selected.into_iter().rev() {
            self.meter.node()?;
            if let Some(local_value) = local_value {
                telescope.add_let(id, user_name, domain, local_value);
            } else {
                telescope.add_param(id, user_name, domain, binder_info);
            }
        }
        let mut parameters = Vec::new();
        let mut seen_params = HashSet::new();
        let mut record_params =
            |found: Vec<Name>, meter: &mut Meter<'_>| -> Result<(), UnificationError> {
                for parameter in found {
                    meter.node()?;
                    if seen_params.insert(parameter.clone()) {
                        parameters.push(parameter);
                    }
                }
                Ok(())
            };
        let (value, type_) = residual::closure::close(value, type_, &telescope, &mut self.meter)?;
        let (value, type_, _) = self.generalize_assignment_universes(value, type_)?;
        if type_.has_fvar()
            || value.has_fvar()
            || type_.has_expr_mvar()
            || value.has_expr_mvar()
            || type_.has_level_mvar()
            || value.has_level_mvar()
        {
            return Ok(false);
        }
        let type_facts = self.scan(&type_)?;
        record_params(type_facts.params, &mut self.meter)?;
        let value_facts = self.scan(&value)?;
        record_params(value_facts.params, &mut self.meter)?;
        let mut ordinal = 0_u64;
        let name = loop {
            self.meter.tick()?;
            let name = Name::num(
                Name::from_components(["_fln_proof_irrelevance_check"]),
                ordinal,
            );
            if !self.work.env.contains(&name) {
                break name;
            }
            ordinal = ordinal
                .checked_add(1)
                .ok_or(UnificationError::ExpressionScope)?;
        };
        let declaration = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: parameters,
                type_,
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name],
        });
        self.meter.tick()?;
        self.kernel_checks += 1;
        match check(&self.work.env, &declaration, self.budget.kernel) {
            Outcome::Complete(Verdict::Accepted { .. }) => Ok(true),
            Outcome::Complete(Verdict::Rejected { .. }) => Ok(false),
            outcome => Err(UnificationError::ConversionCheck {
                outcome: Box::new(outcome),
            }),
        }
    }

    /// Replace every unassigned expression metavariable occurring in `left` or
    /// `right` with a fresh hypothetical `FVar` of its closed declared type in
    /// `check_locals` strictly for K1 proof-irrelevance validation. Returns
    /// `Ok(None)` if any metavariable lacks a closed type in `locals` or
    /// a compound proof hides an opaque goal without a postponed owner.
    fn abstract_proof_mvars(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<(Expr, Expr, LocalContext)>, UnificationError> {
        let mut mvars = self.work.mvars.collect_mvars(left);
        mvars.extend(self.work.mvars.collect_mvars(right));
        if mvars.is_empty() {
            return Ok(None);
        }
        let mut sorted: Vec<MVarId> = mvars.into_iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        let mut check_locals = locals.clone();
        let mut replacements: HashMap<MVarId, Expr> = HashMap::with_capacity(sorted.len());
        for id in sorted {
            self.meter.node()?;
            let Some(decl) = self.work.mvars.get_decl(&id).cloned() else {
                return Ok(None);
            };
            // A bare proof hole can itself be a rigid argument of a
            // function. K1 checks conversion for every inhabitant of its
            // declared type and the hole stays unassigned. Never use this
            // to hide an unowned goal inside a compound proof.
            if decl.kind == MetavarKind::SyntheticOpaque
                && !self.pending.owns_postponed_proof(&id)
                && !(self.first_order_trial
                    && [left, right].iter().any(
                        |term| matches!(term.node(), ExprNode::MVar { id: bare } if bare == &id),
                    ))
            {
                return Ok(None);
            }
            let mvar_ty = self.instantiate(&decl.type_)?;
            if mvar_ty.has_expr_mvar() || mvar_ty.has_loose_bvars() {
                return Ok(None);
            }
            if !self
                .scan(&mvar_ty)?
                .fvars
                .iter()
                .all(|fvar| locals.contains(fvar))
            {
                return Ok(None);
            }
            let fvar = self.fresh()?;
            check_locals.add_param(fvar.clone(), decl.user_name, mvar_ty, BinderInfo::Default);
            replacements.insert(id, Expr::fvar(fvar));
        }
        let check_left = self.replace_proof_mvars(left, &replacements)?;
        let check_right = self.replace_proof_mvars(right, &replacements)?;
        Ok(Some((check_left, check_right, check_locals)))
    }

    fn replace_proof_mvars(
        &mut self,
        root: &Expr,
        replacements: &HashMap<MVarId, Expr>,
    ) -> Result<Expr, UnificationError> {
        enum Task {
            Visit(Expr),
            BuildApp,
            BuildLam(Name, BinderInfo),
            BuildForall(Name, BinderInfo),
            BuildLet(Name, bool),
            BuildProj(Name, u64),
            BuildMData(KVMap),
        }
        let mut tasks = vec![Task::Visit(root.clone())];
        let mut built: Vec<Expr> = Vec::new();
        while let Some(task) = tasks.pop() {
            self.meter.node()?;
            match task {
                Task::Visit(expr) => {
                    if !expr.has_expr_mvar() {
                        built.push(expr);
                        continue;
                    }
                    match expr.node() {
                        ExprNode::MVar { id } => {
                            let replacement = replacements
                                .get(id)
                                .cloned()
                                .ok_or(UnificationError::ExpressionScope)?;
                            built.push(replacement);
                        }
                        ExprNode::App { f, a } => {
                            tasks.push(Task::BuildApp);
                            tasks.push(Task::Visit(a.clone()));
                            tasks.push(Task::Visit(f.clone()));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            tasks.push(Task::BuildLam(binder_name.clone(), *binder_info));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(binder_type.clone()));
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            tasks.push(Task::BuildForall(binder_name.clone(), *binder_info));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(binder_type.clone()));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            tasks.push(Task::BuildLet(decl_name.clone(), *non_dep));
                            tasks.push(Task::Visit(body.clone()));
                            tasks.push(Task::Visit(value.clone()));
                            tasks.push(Task::Visit(type_.clone()));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            tasks.push(Task::BuildProj(struct_name.clone(), *idx));
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        ExprNode::MData { data, expr } => {
                            tasks.push(Task::BuildMData(data.clone()));
                            tasks.push(Task::Visit(expr.clone()));
                        }
                        _ => built.push(expr),
                    }
                }
                Task::BuildApp => {
                    let a = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    let f = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::app(f, a));
                }
                Task::BuildLam(name, info) => {
                    let body = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    let ty = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::lam(name, ty, body, info));
                }
                Task::BuildForall(name, info) => {
                    let body = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    let ty = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::forall_e(name, ty, body, info));
                }
                Task::BuildLet(name, non_dep) => {
                    let body = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    let val = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    let ty = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::let_e(name, ty, val, body, non_dep));
                }
                Task::BuildProj(struct_name, idx) => {
                    let inner = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::proj(struct_name, idx, inner));
                }
                Task::BuildMData(data) => {
                    let inner = built.pop().ok_or(UnificationError::ExpressionScope)?;
                    built.push(Expr::mdata(data, inner));
                }
            }
        }
        built.pop().ok_or(UnificationError::ExpressionScope)
    }
}
