//! Coercion insertion uses the ordinary instance engine and produces ordinary
//! projection applications. Neither finding a path nor reconstructing its type
//! grants proof authority: the final declaration still needs kernel admission.
use super::instances::{nonmatch, registry_error};
use super::*;
use fln_env::constants::ConstantInfo;

mod expand;
mod function;
mod monad;
mod postponed;
mod result_hint;
mod settled;

pub(super) use postponed::PostponedCoercion;

/// A native probe can be blocked before a closed kernel query is possible.
/// Keep that distinct from a completed query's concrete conversion refusal.
pub(super) enum Conversion {
    Equal,
    Refuted(Verdict),
    Deferred,
}

impl Context {
    /// Expected function types expose domain/codomain universe constraints that
    /// a single sort equality can hide behind max/imax. Generate them inside
    /// the same speculative context as ordinary conversion, before coercions.
    fn constrain_expected_type(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.constrain_telescope_universes(actual, expected)?;
        self.constrain_type(actual, expected)
    }

    pub(in crate::source) fn has_coercion_class(
        &self,
        name: &str,
    ) -> Result<bool, NatDefinitionElabError> {
        let name = Name::from_components([name]);
        if !self.txn.env.contains(&name) {
            return Ok(false);
        }
        Ok(self.instance_registry()?.is_class(&name))
    }

    /// Probe one isolated equation without publishing a failed assignment or
    /// consuming the caller's unrelated suspended source equations.
    pub(in crate::source) fn coercion_eq(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.coercion_eq_with_univ_approx(actual, expected, true)
    }

    pub(in crate::source) fn coercion_eq_with_univ_approx(
        &mut self,
        actual: &Expr,
        expected: &Expr,
        allow_univ_approx: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        Ok(matches!(
            self.coercion_conversion_with_univ_approx(actual, expected, allow_univ_approx)?,
            Conversion::Equal
        ))
    }

    pub(super) fn coercion_conversion(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<Conversion, NatDefinitionElabError> {
        self.coercion_conversion_with_univ_approx(actual, expected, true)
    }

    fn coercion_conversion_with_univ_approx(
        &mut self,
        actual: &Expr,
        expected: &Expr,
        allow_univ_approx: bool,
    ) -> Result<Conversion, NatDefinitionElabError> {
        let actual = self.instantiate(actual)?;
        let expected = self.instantiate(expected)?;
        // Mirror Lean 4's `isDefEqQuick` (`Lean/Meta/ExprDefEq.lean:2065`): alpha-equivalent
        // terms are definitionally equal without submitting them to K1 or the unifier.
        // Final declaration admission still independently typechecks every term in K1 and K2.
        if actual.is_alpha_equiv(&expected) {
            return Ok(Conversion::Equal);
        }
        // Ground equations need no assignments. Use the existing query under
        // Default's unfolding policy before entering the metavariable solver:
        // dependent recursor telescopes can otherwise be repeatedly rebuilt
        // by native conversion's type hints. The query sees original terms,
        // including native Nat operations, and retains the caller's budget.
        // A closure still mentioning a local type hole has not run a kernel
        // query; only that Deferred case proceeds to ordinary unification.
        if !actual.has_expr_mvar()
            && !actual.has_level_mvar()
            && !expected.has_expr_mvar()
            && !expected.has_level_mvar()
        {
            match self.coercion_kernel_conversion(actual.clone(), expected.clone())? {
                Conversion::Deferred => {}
                result => return Ok(result),
            }
        }
        // Compare the original terms with the ordinary Default reducer. Its
        // quick assignments preserve named carriers, and its native Nat rung
        // runs before delta (the pin's WHNF.lean). Source WHNF here would first
        // expand Nat.add's course-of-values body, hiding arithmetic from that
        // bounded evaluator and exhausting small nested reflexivity proofs.
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::Default;
        budget.solve_self_max = true;
        budget.univ_approx = allow_univ_approx;
        budget.infer_alias_levels = true;
        budget.direct_types = true;
        // The pin's `isDefEq` here synthesizes an instance its unification has
        // determined (`change 5 = 5` meets `(2 : Int) + 3 = 5` with `?α := Int`).
        match self.unify_pending(&[(actual.clone(), expected.clone())], budget)? {
            Ok(_) => Ok(Conversion::Equal),
            Err(error) => {
                let error = failure(SourceInferenceError::Unification(Box::new(error)));
                if nonmatch(&error) {
                    self.coercion_kernel_conversion(actual, expected)
                } else {
                    Err(error)
                }
            }
        }
    }

    /// The pin's `validateDefEqAttr` (vendored `Lean/DefEqAttrib.lean:52-69`) for a refused
    /// `:= rfl` value: the sides of its `Eq` statement compared with every definition unfoldable
    /// (`isDefEqCareful`'s `.all`) and theorem bodies opaque. The kernel's `NotDefEq` rejection
    /// of the sides, closed over the declaration's parameters, is the refusal the pin reports.
    /// Any other answer is `None`, and so is a statement that is not an `Eq` after this `whnf`,
    /// where the pin also looks through the statement's `∀`s and `.all` unfoldings
    /// (`withEqLhsRhs`).
    pub(in crate::source) fn rfl_value_refutation(
        &mut self,
        expected: Option<&Expr>,
    ) -> Result<Option<Verdict>, NatDefinitionElabError> {
        let Some(expected) = expected else {
            return Ok(None);
        };
        let statement = self.instantiate(expected)?;
        let statement = self.whnf(&statement)?;
        let mut arguments = Vec::new();
        let mut head = &statement;
        while let ExprNode::App { f, a } = head.node() {
            arguments.push(a.clone());
            head = f;
        }
        let is_eq = matches!(head.node(), ExprNode::Const { name, .. }
            if *name == Name::from_components(["Eq"]));
        let [rhs, lhs, _] = arguments.as_slice() else {
            return Ok(None);
        };
        if !is_eq {
            return Ok(None);
        }
        Ok(
            match self.kernel_conversion(lhs.clone(), rhs.clone(), true)? {
                Conversion::Refuted(
                    verdict @ Verdict::Rejected {
                        class: fln_kernel::verdict::RejectClass::NotDefEq,
                        ..
                    },
                ) => Some(verdict),
                _ => None,
            },
        )
    }

    /// Complete a closed conversion with the kernel's equality machinery under
    /// the same Default delta restrictions. Theorem bodies stay opaque too,
    /// matching Meta/GetUnfoldableConst.lean. This grants no declaration
    /// authority and retains spent work, including inconclusive outcomes.
    pub(in crate::source) fn coercion_kernel_eq(
        &mut self,
        left: Expr,
        right: Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        Ok(matches!(
            self.coercion_kernel_conversion(left, right)?,
            Conversion::Equal
        ))
    }

    fn coercion_kernel_conversion(
        &mut self,
        left: Expr,
        right: Expr,
    ) -> Result<Conversion, NatDefinitionElabError> {
        self.kernel_conversion(left, right, false)
    }

    /// [`Self::coercion_kernel_conversion`] under a chosen delta policy: `unfold_all` unfolds
    /// every definition, irreducible ones included, as the pin's `.all` transparency does.
    /// Theorem bodies stay opaque under both (`Meta/GetUnfoldableConst.lean`).
    pub(in crate::source) fn kernel_conversion(
        &mut self,
        mut left: Expr,
        mut right: Expr,
        unfold_all: bool,
    ) -> Result<Conversion, NatDefinitionElabError> {
        if left.has_expr_mvar()
            || left.has_level_mvar()
            || right.has_expr_mvar()
            || right.has_level_mvar()
        {
            return Ok(Conversion::Deferred);
        }
        if left.is_alpha_equiv(&right) {
            return Ok(Conversion::Equal);
        }
        let mut needed = self.elimination_reads(&left)?;
        needed.extend(self.elimination_reads(&right)?);
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            if !needed.remove(&local.id) {
                continue;
            }
            let domain = self.instantiate(&local.type_)?;
            let value = local
                .value
                .as_ref()
                .map(|v| self.instantiate(v))
                .transpose()?;
            if domain.has_expr_mvar()
                || domain.has_level_mvar()
                || value
                    .as_ref()
                    .is_some_and(|v| v.has_expr_mvar() || v.has_level_mvar())
            {
                return Ok(Conversion::Deferred);
            }
            needed.extend(self.elimination_reads(&domain)?);
            if let Some(value) = &value {
                needed.extend(self.elimination_reads(value)?);
            }
            for term in [&mut left, &mut right] {
                self.tick()?;
                let body = term
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                *term = match &value {
                    Some(value) => Expr::let_e(
                        local.user_name.clone(),
                        domain.clone(),
                        value.clone(),
                        body,
                        false,
                    ),
                    None => Expr::lam(
                        local.user_name.clone(),
                        domain.clone(),
                        body,
                        local.binder_info,
                    ),
                };
            }
        }
        if !needed.is_empty() || left.has_fvar() || right.has_fvar() {
            return Err(failure(SourceInferenceError::Scope));
        }
        let mut params = std::collections::BTreeSet::new();
        let mut expressions = vec![&left, &right];
        let mut seen = std::collections::HashSet::new();
        let mut levels = Vec::new();
        while let Some(expr) = expressions.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level),
                ExprNode::Const { levels: ls, .. } => levels.extend(ls),
                ExprNode::App { f, a } => expressions.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => expressions.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => expressions.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    expressions.push(expr)
                }
                _ => {}
            }
        }
        let mut seen = std::collections::HashSet::new();
        while let Some(level) = levels.pop() {
            self.tick()?;
            if !seen.insert(std::ptr::from_ref(level)) {
                continue;
            }
            match level.view() {
                fln_core::level::LevelView::Param(name) => {
                    params.insert(name.clone());
                }
                fln_core::level::LevelView::Succ(inner) => levels.push(inner),
                fln_core::level::LevelView::Max(a, b) | fln_core::level::LevelView::IMax(a, b) => {
                    levels.extend([a, b])
                }
                _ => {}
            }
        }
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let equation = settled::Equation {
            left,
            right,
            unfold_all,
            allow_unsafe: self.txn.allow_unsafe,
        };
        let kernel = self
            .kernel
            .narrowed(self.kernel.steps.min(remaining), self.kernel.depth);
        if let Some(steps) = settled::steps(&self.txn.env, self.kernel, kernel, &equation) {
            self.spend(steps)?;
            return Ok(Conversion::Equal);
        }
        let none = std::collections::BTreeSet::new();
        let reducibility = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let outcome = fln_kernel::check_def_eq_with_unfolding(
            &self.txn.env,
            &params.into_iter().collect::<Vec<_>>(),
            &equation.left,
            &equation.right,
            kernel,
            fln_kernel::DefEqUnfolding {
                opaque_definitions: if unfold_all {
                    &none
                } else {
                    reducibility.opaque_definitions()
                },
                unfold_theorems: false,
                allow_unsafe: self.txn.allow_unsafe,
            },
        );
        // A step-limited query reports actual work even without a verdict.
        // Retain that work before returning the original typed nonanswer;
        // restoring the enclosing proof choice must not refund kernel steps.
        if let Outcome::Inconclusive(problem) = &outcome
            && let fln_core::outcome::InconclusiveCause::ResourceExhausted { usage } =
                &problem.cause
            && matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps)
        {
            self.txn.budget.heartbeats_consumed = self
                .txn
                .budget
                .heartbeats_consumed
                .saturating_add(usage.observed);
        }
        match outcome {
            Outcome::Complete(verdict) => {
                let consumed = match &verdict {
                    Verdict::Accepted { consumption } | Verdict::Rejected { consumption, .. } => {
                        consumption.steps_used
                    }
                };
                self.spend(consumed)?;
                Ok(match verdict {
                    Verdict::Accepted { .. } => {
                        settled::keep(&self.txn.env, self.kernel, equation, consumed);
                        Conversion::Equal
                    }
                    rejected @ Verdict::Rejected { .. } => Conversion::Refuted(rejected),
                })
            }
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    /// Charge the `steps` of one decided kernel query.
    fn spend(&mut self, steps: u64) -> Result<(), NatDefinitionElabError> {
        let budget = &mut self.txn.budget;
        budget.heartbeats_consumed = budget
            .heartbeats_consumed
            .checked_add(steps)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        self.tick()
    }

    /// The last argument can constrain a polymorphic result, but this is only
    /// a hint. A rigidly different result may need a coercion after application.
    pub(in crate::source) fn constrain_result_hint(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        // A last written argument can still precede implicit binders. They
        // belong to the application, not its result. Comparing this telescope
        // with a function-backed expected carrier can wrongly identify its
        // binders with the carrier's state argument. The ordinary application
        // finisher inserts these holes and compares the actual result later.
        // Strict implicits are not consumed at application end and stay out.
        let instantiated = self.instantiate(actual)?;
        if matches!(
            instantiated.node(),
            ExprNode::ForallE {
                binder_info: BinderInfo::Implicit | BinderInfo::InstImplicit,
                ..
            }
        ) {
            return Ok(());
        }
        // App.propagateExpectedType compares the expected type first
        // (vendored Lean/Elab/App.lean:595). With two unknown carriers,
        // that orientation leaves the application's carrier unassigned
        // for its remaining arguments to determine.
        if self.contextual_result_hint(expected, actual)? {
            return Ok(());
        }
        if !self.has_coercion_class("CoeT")?
            && !self.has_coercion_class("CoeFun")?
            && !self.has_coercion_class("MonadLiftT")?
            && !self.has_coercion_class("Monad")?
        {
            // Keep the written applications for ordinary unification: try
            // `Abbreviations` before `Default` so `Id ?A =?= Id Nat` chooses
            // `?A := Nat` without unfolding `Id`. As in the pin's
            // `propagateExpectedType` (`Lean/Elab/App.lean:599-607`), a result
            // hint is strictly advisory: if the isolated probe defers or
            // mismatches before later arguments determine its holes (e.g.
            // `List.noConfusionType ?P ?α ?v1 ?α ?v2 =?= False`), do not push
            // a stuck hint onto `self.equations` to be re-unfolded on every
            // subsequent `flush`. The real obligation runs when the application
            // completes and at declaration admission.
            let actual = self.instantiate(actual)?;
            let expected = self.instantiate(expected)?;
            if actual.has_expr_mvar()
                || expected.has_expr_mvar()
                || actual.has_level_mvar()
                || expected.has_level_mvar()
            {
                match self.unify_pending_batch(&[(expected, actual)], true, false)? {
                    Ok(()) => return Ok(()),
                    Err(error) => {
                        let wrapped = failure(SourceInferenceError::Unification(Box::new(error)));
                        if !nonmatch(&wrapped) {
                            return Err(wrapped);
                        }
                    }
                }
            }
        } else if self.coercion_eq_with_univ_approx(expected, actual, false)? {
            return Ok(());
        }
        self.first_order_result_hint(actual, expected).map(|_| ())
    }

    fn coercion_level(&mut self, type_: &Expr) -> Result<Option<Level>, NatDefinitionElabError> {
        let Some(sort) = self.known_type(type_)? else {
            return Ok(None);
        };
        let sort = self.whnf(&sort)?;
        Ok(match sort.node() {
            ExprNode::Sort { level } => Some(level.clone()),
            _ => None,
        })
    }

    /// Called only inside a speculative coercion context. The root's search
    /// can solve its own prerequisites without requiring unrelated dictionaries.
    pub(in crate::source) fn coercion_instance(
        &mut self,
        target: Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        let saved = self.txn.lctx.clone();
        let suspended = std::mem::take(&mut self.equations);
        let hole = self.instance_hole(target)?;
        let ExprNode::MVar { id } = hole.node() else {
            unreachable!("instance hole");
        };
        let result = self.search_instance(id.clone(), &registry);
        self.txn.lctx = saved;
        self.equations = suspended;
        if result? == instances::SearchResult::Solved {
            self.instantiate(&hole).map(Some)
        } else {
            Ok(None)
        }
    }

    fn coercion_projection(
        &mut self,
        class: &str,
        levels: Vec<Level>,
        args: Vec<Expr>,
        value: Option<Expr>,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !self.has_coercion_class(class)? {
            return Ok(None);
        }
        let target = args.iter().cloned().fold(
            Expr::const_(Name::from_components([class]), levels.clone()),
            Expr::app,
        );
        let Some(dict) = self.coercion_instance(target)? else {
            return Ok(None);
        };
        let mut term = args.into_iter().chain([dict]).fold(
            Expr::const_(Name::from_components([class, "coe"]), levels),
            Expr::app,
        );
        if let Some(value) = value {
            term = Expr::app(term, value);
        }
        term = self.instantiate(&term)?;
        term = self.expand_coercions(&term)?;
        let Some(type_) = self.known_type(&term)? else {
            return Ok(None);
        };
        Ok(Some(Typed {
            value: term,
            type_: self.whnf(&type_)?,
        }))
    }

    pub(in crate::source) fn coerce_value(
        &mut self,
        term: &Typed,
        expected: &Expr,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let actual = self.instantiate(&term.type_)?;
        let expected = self.instantiate(expected)?;
        if actual.has_expr_mvar() || expected.has_expr_mvar() {
            return Ok(None);
        }
        let Some(u) = self.coercion_level(&actual)? else {
            return Ok(None);
        };
        let Some(v) = self.coercion_level(&expected)? else {
            return Ok(None);
        };
        let value = self.instantiate(&term.value)?;
        self.coercion_projection("CoeT", vec![u, v], vec![actual, value, expected], None)
    }

    fn coerce_shape(
        &mut self,
        term: &Typed,
        function: bool,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let actual = self.instantiate(&term.type_)?;
        // The carrier must be known, but its universes need not be. The
        // pin's coerceToFunction? and coerceToSort? let instance search
        // solve level holes in the same trial as the output family.
        if actual.has_expr_mvar() {
            return Ok(None);
        }
        let Some(u) = self.coercion_level(&actual)? else {
            return Ok(None);
        };
        let v = self.level()?;
        let output_type = if function {
            Expr::forall_e(
                Name::anonymous(),
                actual.clone(),
                Expr::sort(v.clone()),
                BinderInfo::Default,
            )
        } else {
            Expr::sort(v.clone())
        };
        let output = self.hole(output_type)?;
        let result = self.coercion_projection(
            if function { "CoeFun" } else { "CoeSort" },
            vec![u, v],
            vec![actual, output],
            Some(term.value.clone()),
        )?;
        Ok(result.filter(|result| {
            if function {
                matches!(result.type_.node(), ExprNode::ForallE { .. })
            } else {
                matches!(result.type_.node(), ExprNode::Sort { .. })
            }
        }))
    }

    pub(in crate::source) fn coerce_function(
        &mut self,
        mut term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.resolve_instances(false)?;
        term.type_ = self.whnf(&term.type_)?;
        if matches!(term.type_.node(), ExprNode::ForallE { .. }) {
            return Ok(term);
        }
        // A later application argument may determine this carrier, including
        // a bundled value with its own CoeFun dictionary. Do not select that
        // carrier by coercion search before it is known.
        let mut head = &term.type_;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        if matches!(head.node(), ExprNode::MVar { .. }) {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        }
        let mut trial = self.clone();
        let result = trial.coerce_shape(&term, true);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result? {
            Some(term) => {
                *self = trial;
                self.insert_implicits(term, ImplicitInsertion::ExplicitArgument)
            }
            None => {
                self.synth_instance_cache = trial.synth_instance_cache;
                Err(failure(SourceInferenceError::ExpectedFunction))
            }
        }
    }

    /// The pin's application loop distinguishes an unavailable *initial*
    /// function type (`elabAppArgs.tryPostponeIfMVar`) from a telescope that
    /// runs out during argument processing. The latter first synthesizes
    /// pending instances, then calls `coerceToFunction?` and fails if it cannot
    /// produce a function (`App.synthesizePendingAndNormalizeFunType`).
    ///
    /// Unknown inputs alone are NOT failure evidence: a generic CoeFun provider
    /// can match without assigning them. Only an empty provider population is
    /// decisive here. Read active scoped registrations too; a possible local
    /// instance or an unknown local type vetoes the proof. A seed class, a rigid
    /// carrier and every nonempty/unsupported coercion search give no evidence.
    /// Pending arguments (including a caller's queue), eliminators or equations
    /// also veto it: the pin synthesizes those before trying CoeFun, and they
    /// may still reveal a function without any coercion.
    /// Call only after ordinary synthesis/coercion failed, and never for the
    /// initial application postponement.
    pub(in crate::source) fn function_coercion_is_absent(
        &mut self,
        type_: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.pending_source_arguments
            || !self.postponed_eliminators.is_empty()
            || !self.postponed_fields.is_empty()
            || !self.postponed_coercions.is_empty()
            || !self.postponed_substs.is_empty()
            || !self.equations.is_empty()
            || self.application_type_unavailable(type_)?.is_none()
        {
            return Ok(false);
        }
        let class = Name::from_components(["CoeFun"]);
        let registry = self
            .registry_cache
            .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
            .map_err(registry_error)?;
        if !self.txn.env.contains(&class)
            || registry.imported_class_parameters(&class).is_none()
            || !registry.candidates(&class).is_empty()
        {
            return Ok(false);
        }
        for local in self.txn.lctx.decls().to_vec() {
            self.tick()?;
            if local.binder_info == BinderInfo::InstImplicit {
                return Ok(false);
            }
            let type_ = self.whnf_with_transparency(
                &local.type_,
                UnificationTransparency::Abbreviations,
                false,
            )?;
            if type_.has_expr_mvar() || type_.has_level_mvar() {
                return Ok(false);
            }
            // Ordinary function parameters are not local instances. Every
            // other local must have a known head outside the CoeFun class.
            if matches!(
                type_.node(),
                ExprNode::ForallE { .. } | ExprNode::Sort { .. }
            ) {
                continue;
            }
            match operators::spine(&type_).0.node() {
                ExprNode::Const { name, .. } if name != &class => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    pub(in crate::source) fn coerce_expected(
        &mut self,
        term: Typed,
        expected: &Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Equal types without holes need no coercion and settle nothing else.
        if self.tactic_transparency.is_none() && !self.has_waiting_instances(0, false) {
            let actual = self.instantiate(&term.type_)?;
            let target = self.instantiate(expected)?;
            if !has_holes(&actual) && !has_holes(&target) && actual.is_alpha_equiv(&target) {
                self.tick()?;
                return Ok(term);
            }
        }
        // An ascribed argument can constrain an applied expected hole such
        // as `?m sigma`. Preserve its named carrier before type conversion
        // opens a function-backed definition into an anonymous telescope.
        self.contextual_result_hint(&term.type_, expected)?;
        if !self.has_coercion_class("CoeT")?
            && !self.has_coercion_class("CoeSort")?
            && !self.has_coercion_class("CoeFun")?
            && !self.has_coercion_class("MonadLiftT")?
            && !self.has_coercion_class("Monad")?
        {
            // No coercion can exist: a rigid mismatch is final here.
            self.refute_rigid_mismatch(&term.type_, expected)?;
            self.constrain_expected_type(&term.type_, expected)?;
            return Ok(term);
        }
        self.coerce_with_classes(term, expected)
    }

    // Keep speculative contexts off the recursive elaboration stack until
    // there is a coercion class to try, including during Prelude bootstrap.
    fn coerce_with_classes(
        &mut self,
        term: Typed,
        expected: &Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let mut trial = self.clone();
        let normal = (|| {
            trial.constrain_expected_type(&term.type_, expected)?;
            trial.resolve_instances(false)?;
            let actual = trial.instantiate(&term.type_)?;
            let target = trial.instantiate(expected)?;
            // Preserve normal postponement instead of repeatedly solving an
            // open equation. A known monad lift gets its own isolated attempt
            // below; unrelated holes must not start broader conversion work.
            if actual.has_expr_mvar() || target.has_expr_mvar() {
                return Ok(None);
            }
            trial.coercion_eq(&actual, &target).map(Some)
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match normal {
            Ok(Some(true)) => {
                *self = trial;
                return Ok(term);
            }
            Ok(None) => {
                // A known MonadLiftT m n can determine the result element in
                // n ?A even though direct equality with m A is stuck. The pin's
                // coerceMonadLift? deliberately handles this case before an
                // ordinary coercion search (Lean/Meta/Coe.lean). Start from the
                // original context, not the failed direct-typing equations.
                if let Some(lifted) = self.try_monad_lift(&term, expected)? {
                    return Ok(lifted);
                }
                // A CoeFun dictionary can likewise determine holes in an
                // expected Pi type. Its own shape/type probe is transactional;
                // a failed attempt must retain the original deferred equation.
                if let Some(function) = self.try_expected_function(&term, expected)? {
                    return Ok(function);
                }
                // No coercion: retain the original postponed typing obligations.
                // In particular, never select an unknown monad by search and
                // never refund the failed alternative's work.
                trial.txn.budget.heartbeats_consumed = self.txn.budget.heartbeats_consumed;
                *self = trial;
                return Ok(term);
            }
            Ok(Some(false)) => {
                self.synth_instance_cache = trial.synth_instance_cache;
            }
            Err(error) if nonmatch(&error) => {
                self.synth_instance_cache = trial.synth_instance_cache;
            }
            Err(error) => return Err(error),
        }
        // The pin tries a registered monad lift before ordinary value coercions.
        if let Some(lifted) = self.try_monad_lift(&term, expected)? {
            return Ok(lifted);
        }
        // Function-shape coercions precede CoeT, but only a matching function
        // type commits the speculative output-family assignments.
        if let Some(function) = self.try_expected_function(&term, expected)? {
            return Ok(function);
        }
        let mut trial = self.clone();
        let expected_head = trial.whnf(expected)?;
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        let is_sort = matches!(expected_head.node(), ExprNode::Sort { .. });
        let is_sort_hole =
            matches!(expected_head.node(), ExprNode::Sort { level } if level.has_mvar());
        if !is_sort_hole {
            let mut trial = self.clone();
            let result = (|| {
                let Some(candidate) = trial.coerce_value(&term, expected)? else {
                    return Ok(None);
                };
                if !trial.coercion_eq(&candidate.type_, expected)? {
                    return Ok(None);
                }
                Ok(Some(candidate))
            })();
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            if let Some(candidate) = result? {
                *self = trial;
                return Ok(candidate);
            }
            self.synth_instance_cache = trial.synth_instance_cache;
        }
        if is_sort {
            let mut trial = self.clone();
            let result = (|| {
                let Some(candidate) = trial.coerce_shape(&term, false)? else {
                    return Ok(None);
                };
                if !trial.coercion_eq(&candidate.type_, expected)? {
                    return Ok(None);
                }
                Ok(Some(candidate))
            })();
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            if let Some(candidate) = result? {
                *self = trial;
                return Ok(candidate);
            }
            self.synth_instance_cache = trial.synth_instance_cache;
        }
        // No path yet. While the value is open, the pin postpones a coercion
        // (`mkCoe`'s `.undef`); instance synthesis resumes it.
        if let Some(postponed) = self.postpone_coercion(&term, expected)? {
            return Ok(postponed);
        }
        // No path. A rigid mismatch is the pin's elaboration-time `Type mismatch`; any
        // other closed mismatch still reaches K1, while an unification/resource
        // nonanswer stays typed.
        self.refute_rigid_mismatch(&term.type_, expected)?;
        self.constrain_expected_type(&term.type_, expected)?;
        Ok(term)
    }

    /// Refuse, with the pin's `Type mismatch`, a term whose type is rigidly not its expected
    /// type (see [`Self::rigid_type_mismatch`]); any other pair is left to the caller.
    fn refute_rigid_mismatch(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        match self.rigid_type_mismatch(actual, expected)? {
            Some((actual, expected)) => Err(failure(SourceInferenceError::TypeMismatch {
                actual,
                expected,
            })),
            None => Ok(()),
        }
    }

    /// Whether `actual` and `expected` are certainly not definitionally equal, described for
    /// the message. With no expression holes, compare the rigid heads of the weak head
    /// normal forms (safe definitions and local lets unfolded). A universe assignment
    /// cannot turn an inductive carrier into a function or change its head name.
    /// The heads must differ: two distinct
    /// constants that never reduce (inductive types and axioms), or two of a sort, a Π-type and
    /// such a constant. Once reduction reaches
    /// such a head the kernel's own reduction ends at the same head, and distinct rigid heads
    /// are never definitionally equal, so every pair refuted here is one K1 would reject too:
    /// refutation moves the refusal to elaboration and never changes a verdict. Anything else,
    /// a `Sort u` against a `Sort v` or a head that is not rigid, is `None`.
    pub(in crate::source) fn rigid_type_mismatch(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<Option<(String, String)>, NatDefinitionElabError> {
        let actual = self.instantiate(actual)?;
        let expected = self.instantiate(expected)?;
        if actual.is_alpha_equiv(&expected) {
            return Ok(None);
        }
        if actual.has_expr_mvar() || expected.has_expr_mvar() {
            return Ok(None);
        }
        let actual = self.whnf(&actual)?;
        let expected = self.whnf(&expected)?;
        if actual.has_expr_mvar() || expected.has_expr_mvar() {
            return Ok(None);
        }
        Ok(self.distinct_rigid_shapes(&actual, &expected))
    }

    /// Compare only heads that cannot reduce. Arguments and universes may
    /// still contain holes, so equal heads say nothing about conversion.
    pub(in crate::source) fn distinct_rigid_shapes(
        &self,
        actual: &Expr,
        expected: &Expr,
    ) -> Option<(String, String)> {
        let left = self.rigid_shape(actual)?;
        let right = self.rigid_shape(expected)?;
        let distinct = match (&left, &right) {
            (RigidShape::Constant(a, _), RigidShape::Constant(b, _)) => a != b,
            (RigidShape::Sort, RigidShape::Sort) | (RigidShape::Pi, RigidShape::Pi) => false,
            _ => true,
        };
        distinct.then(|| (left.describe(), right.describe()))
    }

    fn rigid_shape(&self, type_: &Expr) -> Option<RigidShape> {
        match type_.node() {
            ExprNode::Sort { .. } => return Some(RigidShape::Sort),
            ExprNode::ForallE { .. } => return Some(RigidShape::Pi),
            _ => {}
        }
        let mut head = type_;
        let mut applied = false;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
            applied = true;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return None;
        };
        // An inductive type or an axiom (the source seed's `String`) never reduces. Anything
        // else (a definition whnf stopped at, an opaque, a quotient) is left undecided.
        matches!(
            self.txn.env.find(name),
            Some(ConstantInfo::Induct(_) | ConstantInfo::Axiom(_))
        )
        .then(|| RigidShape::Constant(name.clone(), applied))
    }
}

/// A type's head after reduction, when it is rigid: no reduction can change it.
enum RigidShape {
    Sort,
    Pi,
    /// An inductive type or an axiom, and whether it is applied to arguments.
    Constant(Name, bool),
}

impl RigidShape {
    fn describe(&self) -> String {
        match self {
            Self::Sort => "Sort …".to_owned(),
            Self::Pi => "… → …".to_owned(),
            Self::Constant(name, false) => name.to_display_string(),
            Self::Constant(name, true) => format!("{} …", name.to_display_string()),
        }
    }
}
