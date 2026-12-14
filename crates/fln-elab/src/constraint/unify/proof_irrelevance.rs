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
                if left_type.has_expr_mvar()
                    || left_type.has_level_mvar()
                    || right_type.has_expr_mvar()
                    || right_type.has_level_mvar()
                {
                    // The original proof pair must return through the guard
                    // after assignments advance; no unresolved proof disappears.
                    pending.push_front((left_type, right_type, locals.clone()));
                    return Err(UnificationError::Deferred(
                        UnificationDeferred::UnsupportedEquation,
                    ));
                }
                closed_type_equation = Some((left_type, right_type, locals.clone()));
            }
        }
        let proposition = self.instantiate(proposition)?;
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        if [&proposition, &left, &right]
            .iter()
            .any(|term| term.has_expr_mvar() || term.has_level_mvar() || term.has_loose_bvars())
        {
            // Type inference cannot erase a residual proof obligation.
            return Ok(ProofIrrelevance::Unresolved);
        }
        let checked = self.check_typed_pair(proposition, Level::zero(), left, right, locals)?;
        if checked && let Some(equation) = closed_type_equation {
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
            ExprNode::MVar { id } => {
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
            .any(|term| term.has_expr_mvar() || term.has_level_mvar() || term.has_loose_bvars())
        {
            return Ok(false);
        }
        // Close the exact context, retaining lets as lets. Replacing a local's
        // declared type by the type of that type would change the judgment.
        // Build the instantiated telescope once and close in linear time via
        // `residual::closure::close` rather than rescanning and re-abstracting
        // every inner binding per local.
        let mut seen = HashSet::new();
        let mut telescope = LocalContext::new();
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
        for local in locals.decls() {
            self.meter.node()?;
            if !seen.insert(local.id.clone()) {
                return Ok(false);
            }
            let domain = self.instantiate(&local.type_)?;
            if domain.has_expr_mvar() || domain.has_level_mvar() || domain.has_loose_bvars() {
                return Ok(false);
            }
            let domain_facts = self.scan(&domain)?;
            record_params(domain_facts.params, &mut self.meter)?;
            if let Some(local_value) = &local.value {
                let local_value = self.instantiate(local_value)?;
                if local_value.has_expr_mvar()
                    || local_value.has_level_mvar()
                    || local_value.has_loose_bvars()
                {
                    return Ok(false);
                }
                let value_facts = self.scan(&local_value)?;
                record_params(value_facts.params, &mut self.meter)?;
                telescope.add_let(
                    local.id.clone(),
                    local.user_name.clone(),
                    domain,
                    local_value,
                );
            } else {
                telescope.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    domain,
                    local.binder_info,
                );
            }
        }
        let type_facts = self.scan(&type_)?;
        record_params(type_facts.params, &mut self.meter)?;
        let value_facts = self.scan(&value)?;
        record_params(value_facts.params, &mut self.meter)?;
        let (value, type_) = residual::closure::close(value, type_, &telescope, &mut self.meter)?;
        if type_.has_fvar() || value.has_fvar() {
            return Ok(false);
        }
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
}
