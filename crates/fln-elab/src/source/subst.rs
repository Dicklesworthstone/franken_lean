//! `h ▸ e`: the pin's `Term.subst` (`Lean/Parser/Term.lean:973`, `trailing_parser:75 " ▸ "
//! >> sepBy1 (termParser 75) " ▸ "`), elaborated by `elabSubst`
//! (`Lean/Elab/BuiltinNotation.lean:457`).
//!
//! `h : a = b` rewrites `e`. With an expected type `T`, the motive abstracts `b` in `T`, or
//! failing that `a` (with `h` reversed by an ordinary equality recursor); `e` is elaborated against the motive at
//! the other side, and the result is `@Eq.rec α a motive e b h`. Without an expected type,
//! `e`'s own type is abstracted at `a`, or failing that at `b`.
//!
//! A failed operand check retries the pin's reverse transport for a fully inferred local
//! value or explicitly type-ascribed operand. Expected-type-dependent syntax is
//! not reinterpreted without its expected type. When the abstracted `Eq.rec`
//! motive is ill-typed (for example because the expected type mentions the
//! equality witness itself), `elabSubst` falls back to `subst` on a free-
//! variable endpoint before refusing with `SubstError::BadMotive`. Abstraction
//! follows `Meta.kabstract`: equal head keys and arities admit a Default-
//! transparency conversion that may infer missing equality arguments.
//! Successful assignments constrain later occurrences.
use super::*;

mod fallback;
mod operand;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PostponedKind {
    Subst,
    ModCast,
    CoeNotation,
}

/// `h ▸ e` or `mod_cast e` waiting for metavariables in its expected type to settle
/// (`tryPostponeIfHasMVars?`, `Lean/Elab/BuiltinNotation.lean:458`,
/// `Lean/Elab/Tactic/NormCast.lean:222`).
#[derive(Clone)]
pub(in crate::source) struct PostponedSubst {
    kind: PostponedKind,
    hole: Expr,
    expected: Expr,
    wait_heq_type: Option<Expr>,
    args: Vec<Syntax>,
    lctx: LocalContext,
    options: KVMap,
}

impl PostponedSubst {
    pub(in crate::source) fn hole(&self) -> &Expr {
        &self.hole
    }

    pub(in crate::source) fn mod_cast(
        hole: Expr,
        expected: Expr,
        args: Vec<Syntax>,
        lctx: LocalContext,
        options: KVMap,
    ) -> Self {
        Self {
            kind: PostponedKind::ModCast,
            hole,
            expected,
            wait_heq_type: None,
            args,
            lctx,
            options,
        }
    }

    pub(in crate::source) fn coe_notation(
        hole: Expr,
        expected: Expr,
        args: Vec<Syntax>,
        lctx: LocalContext,
        options: KVMap,
    ) -> Self {
        Self {
            kind: PostponedKind::CoeNotation,
            hole,
            expected,
            wait_heq_type: None,
            args,
            lctx,
            options,
        }
    }
}

/// Why `▸` was refused: the pin's messages' first lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubstError {
    /// `h`'s type is not an equality.
    NotEquality,
    /// Neither side of `h` occurs in the expected type.
    ExpectedNotMentioned,
    /// Neither side of `h` occurs in `e`'s type.
    NotMentioned,
    /// The abstracted `Eq.rec` motive is not type-correct and `subst` cannot apply.
    BadMotive,
}

impl std::fmt::Display for SubstError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotEquality => f.write_str("invalid `▸` notation, argument"),
            Self::ExpectedNotMentioned => {
                f.write_str("invalid `▸` notation, expected result type of cast is ")
            }
            Self::NotMentioned => f.write_str("invalid `▸` notation, the equality"),
            Self::BadMotive => {
                f.write_str("invalid `▸` notation, failed to compute motive for the substitution")
            }
        }
    }
}

fn refuse(error: SubstError) -> NatDefinitionElabError {
    failure(SourceInferenceError::Subst(error))
}

fn expr_head_is_mvar(mut expr: &Expr) -> bool {
    while let ExprNode::App { f, .. } = expr.node() {
        expr = f;
    }
    matches!(expr.node(), ExprNode::MVar { .. })
}

fn is_subst_non_recoverable(error: &NatDefinitionElabError) -> bool {
    matches!(
        error,
        NatDefinitionElabError::Inference(
            SourceInferenceError::ObservationComplete
                | SourceInferenceError::ResourceLimit
                | SourceInferenceError::TypeObligation(_)
        )
    ) || matches!(
        error,
        NatDefinitionElabError::Inference(SourceInferenceError::Unification(reason))
            if matches!(
                reason.as_ref(),
                UnificationError::Cancelled
                    | UnificationError::StepLimit { .. }
                    | UnificationError::NodeLimit { .. }
            )
    )
}

/// `Eq.{u} α a b`'s parts.
struct Equality {
    level: Level,
    alpha: Expr,
    lhs: Expr,
    rhs: Expr,
}

fn equality(type_: &Expr) -> Option<Equality> {
    let (head, args) = operators::spine(type_);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if *name != Name::from_components(["Eq"]) || args.len() != 3 || levels.len() != 1 {
        return None;
    }
    Some(Equality {
        level: levels[0].clone(),
        alpha: args[0].clone(),
        lhs: args[1].clone(),
        rhs: args[2].clone(),
    })
}

fn eq(level: &Level, alpha: &Expr, lhs: Expr, rhs: Expr) -> Expr {
    Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Eq"]), vec![level.clone()]),
                alpha.clone(),
            ),
            lhs,
        ),
        rhs,
    )
}

impl Context {
    /// The pin fixes its syntactic head key before traversing and only then
    /// calls `isDefEq`. A bare metavariable is therefore not a wildcard for
    /// arbitrary subterms, and a convertible expression with a different head
    /// does not count as an occurrence. Failed conversion rolls back its
    /// assignments while retaining spent work and resource failures.
    fn substitution_abstract(
        &mut self,
        expression: &Expr,
        pattern: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.kabstract_defeq(expression, pattern)
    }

    /// `Term.subst`'s arguments (`Lean/Parser/Term.lean:1110` at v4.36.0): `h`, `"▸"`, and `e`.
    pub(super) fn substitution(
        &mut self,
        args: &[Syntax],
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let [_, arrow, _] = args else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(arrow, "▸", "substitution arrow")?;
        // `tryPostponeIfHasMVars?`: when the expected type still holds
        // expression metavariables (e.g. an outer `Eq.trans` whose second
        // argument determines the midpoint), postpone `h ▸ e` until later
        // constraints instantiate those metavariables; if they never settle,
        // the final pass retries with `expected = None`.
        let expected = match expected {
            Some(expected) => {
                let expected = self.instantiate(expected)?;
                if expected.has_expr_mvar() {
                    let hole = self.hole(expected.clone())?;
                    self.postponed_substs.push(PostponedSubst {
                        kind: PostponedKind::Subst,
                        hole: hole.clone(),
                        expected: expected.clone(),
                        wait_heq_type: None,
                        args: args.to_vec(),
                        lctx: self.txn.lctx.clone(),
                        options: self.txn.options.clone(),
                    });
                    return Ok(Typed {
                        value: hole,
                        type_: expected,
                    });
                }
                Some(expected)
            }
            None => None,
        };
        self.substitution_now(args, expected, true)
    }

    pub(super) fn resume_postponed_substs(&mut self) -> Result<bool, NatDefinitionElabError> {
        let pending = std::mem::take(&mut self.postponed_substs);
        if pending.is_empty() {
            return Ok(false);
        }
        let mut waiting = Vec::new();
        let mut progressed = false;
        for record in pending {
            self.tick()?;
            let expected = self.instantiate(&record.expected)?;
            if let Some(wait_heq_type) = &record.wait_heq_type {
                let heq_inst = self.instantiate(wait_heq_type)?;
                let saved_lctx = std::mem::replace(&mut self.txn.lctx, record.lctx.clone());
                let saved_options =
                    std::mem::replace(&mut self.txn.options, record.options.clone());
                let heq_reduced = self.whnf(&heq_inst);
                self.txn.lctx = saved_lctx;
                self.txn.options = saved_options;
                let heq_reduced = heq_reduced?;
                if expr_head_is_mvar(&heq_reduced) {
                    waiting.push(record);
                    continue;
                }
            }
            let still_waiting = match record.kind {
                PostponedKind::CoeNotation => matches!(expected.node(), ExprNode::MVar { .. }),
                PostponedKind::Subst | PostponedKind::ModCast => expected.has_expr_mvar(),
            };
            if still_waiting {
                waiting.push(record);
                continue;
            }
            let saved_lctx = std::mem::replace(&mut self.txn.lctx, record.lctx);
            let saved_options = std::mem::replace(&mut self.txn.options, record.options);
            let result = (|| {
                let term = match record.kind {
                    PostponedKind::Subst => {
                        self.substitution_now(&record.args, Some(expected.clone()), false)?
                    }
                    PostponedKind::ModCast => {
                        self.mod_cast_now(&record.args, Some(expected.clone()), false)?
                    }
                    PostponedKind::CoeNotation => {
                        let inner = self.term(&record.args[1], None)?;
                        self.finish_term(inner, Some(&expected))?
                    }
                };
                self.constrain(&record.hole, &term.value)?;
                self.constrain_type(&term.type_, &expected)?;
                Ok(())
            })();
            self.txn.lctx = saved_lctx;
            self.txn.options = saved_options;
            result?;
            progressed = true;
        }
        self.postponed_substs.extend(waiting);
        Ok(progressed)
    }

    pub(super) fn finish_postponed_substs(&mut self) -> Result<bool, NatDefinitionElabError> {
        let mut progressed = false;
        loop {
            self.tick()?;
            if self.resume_postponed_substs()? {
                progressed = true;
                self.flush(false)?;
                continue;
            }
            let Some(record) =
                (!self.postponed_substs.is_empty()).then(|| self.postponed_substs.remove(0))
            else {
                return Ok(progressed);
            };
            let expected = self.instantiate(&record.expected)?;
            let chosen_expected = (!expected.has_expr_mvar()).then_some(expected.clone());
            let saved_lctx = std::mem::replace(&mut self.txn.lctx, record.lctx);
            let saved_options = std::mem::replace(&mut self.txn.options, record.options);
            let result = (|| {
                let term = match record.kind {
                    PostponedKind::Subst => {
                        self.substitution_now(&record.args, chosen_expected, false)?
                    }
                    PostponedKind::ModCast => {
                        self.mod_cast_now(&record.args, Some(expected.clone()), false)?
                    }
                    PostponedKind::CoeNotation => {
                        let inner = self.term(&record.args[1], None)?;
                        self.finish_term(inner, Some(&expected))?
                    }
                };
                self.constrain(&record.hole, &term.value)?;
                self.constrain_type(&term.type_, &expected)?;
                Ok(())
            })();
            self.txn.lctx = saved_lctx;
            self.txn.options = saved_options;
            result?;
            progressed = true;
            self.flush(false)?;
        }
    }

    /// Force-finish only postponed `h ▸ e` records whose hole is in `holes`
    /// (used by `simpa using ...` without prematurely forcing outer substitutions).
    pub(super) fn finish_postponed_substs_for(
        &mut self,
        holes: &[MVarId],
    ) -> Result<bool, NatDefinitionElabError> {
        let mut progressed = false;
        loop {
            self.tick()?;
            if self.resume_postponed_substs()? {
                progressed = true;
                self.flush(false)?;
                continue;
            }
            let position = self.postponed_substs.iter().position(
                |record| matches!(record.hole.node(), ExprNode::MVar { id } if holes.contains(id)),
            );
            let Some(index) = position else {
                return Ok(progressed);
            };
            let record = self.postponed_substs.remove(index);
            let expected = self.instantiate(&record.expected)?;
            let chosen_expected = (!expected.has_expr_mvar()).then_some(expected.clone());
            let saved_lctx = std::mem::replace(&mut self.txn.lctx, record.lctx);
            let saved_options = std::mem::replace(&mut self.txn.options, record.options);
            let result = (|| {
                let term = match record.kind {
                    PostponedKind::Subst => {
                        self.substitution_now(&record.args, chosen_expected, false)?
                    }
                    PostponedKind::ModCast => {
                        self.mod_cast_now(&record.args, Some(expected.clone()), false)?
                    }
                    PostponedKind::CoeNotation => {
                        let inner = self.term(&record.args[1], None)?;
                        self.finish_term(inner, Some(&expected))?
                    }
                };
                self.constrain(&record.hole, &term.value)?;
                self.constrain_type(&term.type_, &expected)?;
                Ok(())
            })();
            self.txn.lctx = saved_lctx;
            self.txn.options = saved_options;
            result?;
            progressed = true;
            self.flush(false)?;
        }
    }

    fn substitution_now(
        &mut self,
        args: &[Syntax],
        expected: Option<Expr>,
        allow_postpone: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        let [heq_syntax, arrow, operand] = args else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(arrow, "▸", "substitution arrow")?;
        let mut heq = self.term(heq_syntax, None)?;
        let (head, explicit) = self.explicit_application_head(heq_syntax)?;
        if !explicit
            && (matches!(head, Syntax::Ident { .. })
                || head.kind() == Some(&parser_kind(&["Term", "explicitUniv"]))
                || head.kind() == Some(&parser_kind(&["Term", "proj"])))
        {
            // At the pin even a bare identifier is an application with no
            // written arguments. Infer its ordinary implicit parameters from
            // the occurrence below; strict implicits and `@h` stay explicit.
            heq = self.insert_implicits(heq, ImplicitInsertion::ApplicationEnd)?;
        }
        self.flush(false)?;
        let mut proof = self.instantiate(&heq.value)?;
        let orig_proof = proof.clone();
        let heq_type = self.instantiate(&heq.type_)?;
        let parts = match equality(&heq_type) {
            Some(parts) => parts,
            None => {
                let reduced = self.whnf(&heq_type)?;
                match equality(&reduced) {
                    Some(parts) => parts,
                    None if allow_postpone && expr_head_is_mvar(&reduced) => {
                        // `Lean/Elab/BuiltinNotation.lean:472`: postpone `h ▸ e`
                        // when `h`'s type is still a metavariable (e.g.
                        // `simpa using fun h' => h' ▸ h`).
                        let expected_type = match expected {
                            Some(expected) => expected,
                            None => {
                                let sort = self.type_expected()?;
                                self.hole(sort)?
                            }
                        };
                        let hole = self.hole(expected_type.clone())?;
                        self.postponed_substs.push(PostponedSubst {
                            kind: PostponedKind::Subst,
                            hole: hole.clone(),
                            expected: expected_type.clone(),
                            wait_heq_type: Some(reduced),
                            args: args.to_vec(),
                            lctx: self.txn.lctx.clone(),
                            options: self.txn.options.clone(),
                        });
                        return Ok(Typed {
                            value: hole,
                            type_: expected_type,
                        });
                    }
                    None => return Err(refuse(SubstError::NotEquality)),
                }
            }
        };
        let Equality {
            level,
            alpha,
            mut lhs,
            mut rhs,
        } = parts;
        let orig_lhs = lhs.clone();
        let orig_rhs = rhs.clone();
        match expected {
            Some(expected) => {
                let mut swapped = false;
                let mut abstracted = self.substitution_abstract(&expected, &rhs)?;
                if !abstracted.has_loose_bvars() {
                    abstracted = self.substitution_abstract(&expected, &lhs)?;
                    if !abstracted.has_loose_bvars() {
                        return Err(refuse(SubstError::ExpectedNotMentioned));
                    }
                    proof = self.symm(&level, &alpha, &lhs, &rhs, proof)?;
                    std::mem::swap(&mut lhs, &mut rhs);
                    swapped = true;
                }
                let operand_expected = self.substitute(&abstracted, &lhs)?;
                let oriented = Equality {
                    level: level.clone(),
                    alpha: alpha.clone(),
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                };
                // Elaborate the operand first (matching Lean's `elabSubst`),
                // keeping `self` clean until the direct `Eq.rec` succeeds so a
                // bad motive can still fall back to `by subst; exact`.
                // Commit by swapping the completed trial on the way out. Moving
                // a Context at each exit reserves a separate large temporary
                // per exit in debug builds, even while elaborating nested ▸.
                let mut op_trial = self.clone();
                let op_result =
                    op_trial.substitution_operand(operand, &operand_expected, &oriented, &proof);
                self.txn.budget.heartbeats_consumed = op_trial.txn.budget.heartbeats_consumed;
                let prefer_right = !swapped;
                match op_result {
                    Ok(op_term) => {
                        let direct = op_trial.substitution_transport(
                            &oriented,
                            abstracted,
                            op_term.clone(),
                            proof,
                            true,
                        );
                        self.txn.budget.heartbeats_consumed =
                            op_trial.txn.budget.heartbeats_consumed;
                        match direct {
                            Ok(result) => {
                                std::mem::swap(self, &mut op_trial);
                                Ok(result)
                            }
                            Err(NatDefinitionElabError::Inference(
                                SourceInferenceError::Subst(SubstError::BadMotive),
                            )) => {
                                // Elaborating `operand` against the ill-typed `operand_expected`
                                // may have deferred impossible equations into `op_trial.equations`
                                // when open universe metavariables kept `flush(false)` from
                                // rejecting them immediately. Only reuse `op_trial` if it left no
                                // new deferred equations; otherwise discard it and run `subst` on
                                // clean `self`.
                                let trial_clean = op_trial.equations.len() == self.equations.len();
                                if trial_clean
                                    && (op_trial.is_subst_candidate(&orig_lhs, &orig_rhs)?
                                        || op_trial.is_subst_candidate(&orig_rhs, &orig_lhs)?)
                                {
                                    let fallback = op_trial.substitution_via_subst(
                                        orig_proof,
                                        heq_type,
                                        &expected,
                                        Some(op_term),
                                        operand,
                                        prefer_right,
                                    );
                                    self.txn.budget.heartbeats_consumed =
                                        op_trial.txn.budget.heartbeats_consumed;
                                    let result = fallback?;
                                    std::mem::swap(self, &mut op_trial);
                                    return Ok(result);
                                }
                                if !trial_clean
                                    && (self.is_subst_candidate(&orig_lhs, &orig_rhs)?
                                        || self.is_subst_candidate(&orig_rhs, &orig_lhs)?)
                                {
                                    return self.substitution_via_subst(
                                        orig_proof,
                                        heq_type,
                                        &expected,
                                        None,
                                        operand,
                                        prefer_right,
                                    );
                                }
                                self.txn.budget.heartbeats_consumed =
                                    op_trial.txn.budget.heartbeats_consumed;
                                Err(refuse(SubstError::BadMotive))
                            }
                            Err(error) => Err(error),
                        }
                    }
                    Err(error)
                        if matches!(
                            error,
                            NatDefinitionElabError::Inference(
                                SourceInferenceError::ObservationComplete
                            )
                        ) =>
                    {
                        std::mem::swap(self, &mut op_trial);
                        Err(error)
                    }
                    Err(error) if is_subst_non_recoverable(&error) => Err(error),
                    Err(error) => {
                        let reverse_bad_motive = matches!(
                            error,
                            NatDefinitionElabError::Inference(SourceInferenceError::Subst(
                                SubstError::BadMotive
                            ))
                        );
                        let outer_bad_motive = if reverse_bad_motive {
                            true
                        } else {
                            !self.substitution_motive_valid(&oriented, &abstracted)?
                        };
                        if outer_bad_motive {
                            if self.is_subst_candidate(&orig_lhs, &orig_rhs)?
                                || self.is_subst_candidate(&orig_rhs, &orig_lhs)?
                            {
                                // Match Lean's `elabTerm` + `withLocalIdentFor` split:
                                // if the operand elaborates cleanly without the broken
                                // `operand_expected` (e.g. `use (h ▸ q)` referencing `h`),
                                // bind it before `subst` removes `h` from scope.
                                let mut infer_trial = self.clone();
                                let inferred = (|| {
                                    let term = infer_trial.term(operand, None)?;
                                    infer_trial.flush(false)?;
                                    let value = infer_trial.instantiate(&term.value)?;
                                    let type_ = infer_trial.instantiate(&term.type_)?;
                                    if !value.has_expr_mvar()
                                        && !value.has_level_mvar()
                                        && !type_.has_expr_mvar()
                                        && !type_.has_level_mvar()
                                    {
                                        Ok(Some(Typed { value, type_ }))
                                    } else {
                                        Ok(None)
                                    }
                                })();
                                self.txn.budget.heartbeats_consumed =
                                    infer_trial.txn.budget.heartbeats_consumed;
                                match inferred {
                                    Ok(Some(inferred_op)) => {
                                        let res = infer_trial.substitution_via_subst(
                                            orig_proof.clone(),
                                            heq_type.clone(),
                                            &expected,
                                            Some(inferred_op),
                                            operand,
                                            prefer_right,
                                        );
                                        self.txn.budget.heartbeats_consumed =
                                            infer_trial.txn.budget.heartbeats_consumed;
                                        match res {
                                            Ok(result) => {
                                                std::mem::swap(self, &mut infer_trial);
                                                return Ok(result);
                                            }
                                            Err(err) if is_subst_non_recoverable(&err) => {
                                                if matches!(
                                                    err,
                                                    NatDefinitionElabError::Inference(
                                                        SourceInferenceError::ObservationComplete
                                                    )
                                                ) {
                                                    std::mem::swap(self, &mut infer_trial);
                                                }
                                                return Err(err);
                                            }
                                            Err(_) => {}
                                        }
                                    }
                                    Ok(None) => {}
                                    Err(err) if is_subst_non_recoverable(&err) => {
                                        if matches!(
                                            err,
                                            NatDefinitionElabError::Inference(
                                                SourceInferenceError::ObservationComplete
                                            )
                                        ) {
                                            std::mem::swap(self, &mut infer_trial);
                                        }
                                        return Err(err);
                                    }
                                    Err(_) => {}
                                }
                                return self.substitution_via_subst(
                                    orig_proof,
                                    heq_type,
                                    &expected,
                                    None,
                                    operand,
                                    prefer_right,
                                );
                            }
                            return Err(refuse(SubstError::BadMotive));
                        }
                        Err(error)
                    }
                }
            }
            None => {
                let operand = self.term(operand, None)?;
                self.flush(false)?;
                let operand_type = self.instantiate(&operand.type_)?;
                let mut abstracted = self.substitution_abstract(&operand_type, &lhs)?;
                if !abstracted.has_loose_bvars() {
                    abstracted = self.substitution_abstract(&operand_type, &rhs)?;
                    if !abstracted.has_loose_bvars() {
                        return Err(refuse(SubstError::NotMentioned));
                    }
                    proof = self.symm(&level, &alpha, &lhs, &rhs, proof)?;
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                self.substitution_transport(
                    &Equality {
                        level,
                        alpha,
                        lhs,
                        rhs,
                    },
                    abstracted,
                    operand,
                    proof,
                    true,
                )
            }
        }
    }

    fn build_substitution_motive(
        &mut self,
        parts: &Equality,
        abstracted: &Expr,
    ) -> Result<(Equality, Expr, Expr, Expr, Level), NatDefinitionElabError> {
        let resolved = self.instantiate(&eq(
            &parts.level,
            &parts.alpha,
            parts.lhs.clone(),
            parts.rhs.clone(),
        ))?;
        let resolved = equality(&resolved).ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let abstracted = self.instantiate(abstracted)?;
        let result_type = self.substitute(&abstracted, &resolved.rhs)?;
        let sort = self
            .known_type(&result_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let motive_level = self.sort_level(&Typed {
            value: result_type.clone(),
            type_: sort,
        })?;
        let body = abstracted
            .lift_loose(0, 1)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let x = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
        let eq_lhs_x = eq(&resolved.level, &resolved.alpha, resolved.lhs.clone(), x);
        let motive = Expr::lam(
            Name::from_components(["x"]),
            resolved.alpha.clone(),
            Expr::lam(
                Name::from_components(["h"]),
                eq_lhs_x.clone(),
                body,
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let motive_type = Expr::forall_e(
            Name::from_components(["x"]),
            resolved.alpha.clone(),
            Expr::forall_e(
                Name::from_components(["h"]),
                eq_lhs_x,
                Expr::sort(motive_level.clone()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        Ok((resolved, result_type, motive, motive_type, motive_level))
    }

    fn substitution_motive_valid(
        &mut self,
        parts: &Equality,
        abstracted: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let (_, _, motive, motive_type, _) = self.build_substitution_motive(parts, abstracted)?;
        self.substitution_motive_is_type_correct(&motive, &motive_type)
    }

    /// Build only an ordinary equality recursor. Final declaration admission
    /// checks both this motive and the operand, including an inner retry cast.
    fn substitution_transport(
        &mut self,
        parts: &Equality,
        abstracted: Expr,
        operand: Typed,
        proof: Expr,
        check_motive: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Matching can specialize the equality after its components were
        // first read. Construct the motive and proof with those assignments,
        // including universe arguments, visible to type reconstruction.
        let (resolved, result_type, motive, motive_type, motive_level) =
            self.build_substitution_motive(parts, &abstracted)?;
        if check_motive && !self.substitution_motive_is_type_correct(&motive, &motive_type)? {
            return Err(refuse(SubstError::BadMotive));
        }
        let Equality {
            level,
            alpha,
            lhs,
            rhs,
        } = &resolved;
        let proof = self.instantiate(&proof)?;
        let rec = Expr::const_(
            Name::from_components(["Eq", "rec"]),
            vec![motive_level, level.clone()],
        );
        let value = [
            alpha.clone(),
            lhs.clone(),
            motive,
            operand.value,
            rhs.clone(),
            proof,
        ]
        .into_iter()
        .fold(rec, Expr::app);
        Ok(Typed {
            value,
            type_: result_type,
        })
    }

    /// Derive `b = a` from `h : a = b` using only admitted `Eq.rec` and
    /// `Eq.refl`. The minimal source seed deliberately does not declare an
    /// `Eq.symm` helper; neither forward retries nor reverse casts may invent it.
    fn symm(
        &mut self,
        level: &Level,
        alpha: &Expr,
        lhs: &Expr,
        rhs: &Expr,
        proof: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let equality = Equality {
            level: level.clone(),
            alpha: alpha.clone(),
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        };
        let x = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
        let abstracted = eq(level, alpha, x, lhs.clone());
        let reflexivity = [alpha.clone(), lhs.clone()].into_iter().fold(
            Expr::const_(Name::from_components(["Eq", "refl"]), vec![level.clone()]),
            Expr::app,
        );
        let operand = Typed {
            value: reflexivity,
            type_: eq(level, alpha, lhs.clone(), lhs.clone()),
        };
        self.substitution_transport(&equality, abstracted, operand, proof, false)
            .map(|term| term.value)
    }
}
