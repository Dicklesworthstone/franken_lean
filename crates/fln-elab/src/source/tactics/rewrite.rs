//! Goal rewriting by explicit equality proofs. The result is an Eq.rec term,
//! never an unchecked change of the goal's type or a new equality axiom.
mod locations;
pub(in crate::source) use locations::RewriteLocations;
mod matching;
mod offset;
mod simplify;
pub(crate) use simplify::CommonTables;
pub(in crate::source) use simplify::PreelaboratedSimpRule;
pub(in crate::source) use simplify::SimpKeyCache;
use simplify::SimpRule;
pub(super) use simplify::ac_expr_lt;

pub(in crate::source) struct RewriteMatch {
    rule: Typed,
    occurrence: Expr,
    premises: Vec<ProofGoal>,
    /// A simp rule whose sides are equal up to its pattern variables (`SimpTheorem.perm`).
    perm: bool,
    /// Simplification's post-order ordinal of the occurrence in the target (one-based).
    position: usize,
    /// Simplification's rule pattern before matching, its holes open.
    pattern: Option<Expr>,
    /// Pre-abstracted `(marker, template)` produced in one `kabstract`-order pass when
    /// `rw (occs := ...)` restricts which occurrences are rewritten.
    pre_abstracted: Option<(FVarId, Expr)>,
}

/// Equality context passed to [`Context::select_simp_template_with_cast`] so
/// dependent `Kind::Cast` proof arguments (such as `Option.get o h` or
/// `Array.getElem xs i h`) can be transported along `Eq.rec.{0, u}` when an
/// earlier argument is rewritten.
#[derive(Clone, Copy)]
pub(super) struct SimpCastContext<'a> {
    pub(in crate::source::tactics::rewrite) u: &'a Level,
    pub(in crate::source::tactics::rewrite) alpha: &'a Expr,
    pub(in crate::source::tactics::rewrite) start: &'a Expr,
    pub(in crate::source::tactics::rewrite) witness: &'a FVarId,
}

use super::*;
use fln_core::level::{LMVarId, Level, LevelView};
use fln_env::constants::ConstantInfo;
use std::collections::{HashMap, HashSet, VecDeque};

impl Context {
    pub(super) fn rewrite_rules<'a>(
        &mut self,
        args: &'a [Syntax],
        close: bool,
    ) -> Result<VecDeque<RewriteRule<'a>>, NatDefinitionElabError> {
        let [keyword, config, sequence, _location] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(
            keyword,
            if close { "rw" } else { "rewrite" },
            "rewrite keyword",
        )?;
        let occs = self.rewrite_config(config)?;
        self.rewrite_rule_sequence_with_occs(sequence, occs)
    }

    pub(super) fn rewrite_config(
        &mut self,
        config: &Syntax,
    ) -> Result<RewriteOccs, NatDefinitionElabError> {
        let items = match config {
            Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Tactic", "optConfig"]) => {
                let [items] = args.as_slice() else {
                    return Err(rewrite_config_unsupported());
                };
                expect_null_args(items, "default rewrite configuration")?
            }
            _ => {
                expect_empty_null(config, "default rewrite configuration")?;
                return Ok(RewriteOccs::All);
            }
        };
        let mut occs = RewriteOccs::All;
        for item in items {
            self.tick()?;
            let [item] = expect_node(
                item,
                &parser_kind(&["Tactic", "configItem"]),
                1,
                "default rewrite configuration",
            )?
            else {
                return Err(rewrite_config_unsupported());
            };
            let Syntax::Node { kind, args, .. } = item else {
                return Err(rewrite_config_unsupported());
            };
            if kind == &parser_kind(&["Tactic", "posConfigItem"])
                || kind == &parser_kind(&["Tactic", "negConfigItem"])
            {
                let [
                    Syntax::Atom { val: sign, .. },
                    Syntax::Ident { val: field, .. },
                ] = args.as_slice()
                else {
                    return Err(rewrite_config_unsupported());
                };
                if !(sign == "+" && field == &Name::from_components(["offsetCnstrs"])) {
                    return Err(rewrite_config_unsupported());
                }
            } else if kind == &parser_kind(&["Tactic", "valConfigItem"]) {
                let [
                    Syntax::Atom { val: open, .. },
                    Syntax::Ident { val: field, .. },
                    Syntax::Atom { val: assign, .. },
                    value,
                    Syntax::Atom { val: close, .. },
                ] = args.as_slice()
                else {
                    return Err(rewrite_config_unsupported());
                };
                if open != "(" || assign != ":=" || close != ")" {
                    return Err(rewrite_config_unsupported());
                }
                if field == &Name::from_components(["config"]) {
                    occs = RewriteOccs::All;
                    for (name, field_value) in rewrite_config_struct_fields(value)
                        .ok_or_else(rewrite_config_unsupported)?
                    {
                        self.tick()?;
                        apply_rewrite_config_field(&mut occs, name, field_value)?;
                    }
                } else {
                    apply_rewrite_config_field(&mut occs, field, value)?;
                }
            } else {
                return Err(rewrite_config_unsupported());
            }
        }
        Ok(occs)
    }

    fn rewrite_rule_sequence<'a>(
        &mut self,
        sequence: &'a Syntax,
    ) -> Result<VecDeque<RewriteRule<'a>>, NatDefinitionElabError> {
        self.rewrite_rule_sequence_with_occs(sequence, RewriteOccs::All)
    }

    pub(super) fn rewrite_rule_sequence_with_occs<'a>(
        &mut self,
        sequence: &'a Syntax,
        occs: RewriteOccs,
    ) -> Result<VecDeque<RewriteRule<'a>>, NatDefinitionElabError> {
        let parts = expect_node(
            sequence,
            &parser_kind(&["Tactic", "rwRuleSeq"]),
            3,
            "rewrite rule sequence",
        )?;
        expect_atom(&parts[0], "[", "rewrite rule opener")?;
        expect_atom(&parts[2], "]", "rewrite rule closer")?;
        let rows = expect_null_args(&parts[1], "rewrite rules")?;
        if rows.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        let mut rules = VecDeque::new();
        for (index, row) in rows.iter().enumerate() {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(row, ",", "rewrite rule separator")?;
                continue;
            }
            let parts = expect_node(row, &parser_kind(&["Tactic", "rwRule"]), 2, "rewrite rule")?;
            let direction = expect_null_args(&parts[0], "rewrite direction")?;
            let reverse = match direction {
                [] => false,
                [Syntax::Atom { val, .. }] if val == "←" || val == "<-" => true,
                _ => return Err(error(TacticError::MalformedScript)),
            };
            rules.push_back(RewriteRule {
                syntax: &parts[1],
                reverse,
                post: true,
                global: None,
                occs: occs.clone(),
                preelaborated: None,
            });
        }
        Ok(rules)
    }

    /// `rw`'s closing `try (with_reducible rfl)` (vendored Init/Tactics.lean:605-609) on the
    /// rewritten goal: `Eq.refl` and `HEq.refl` at reducible transparency, and `Iff.refl` for
    /// an `↔` goal where the environment declares it (`@[refl]` and `exact Iff.rfl`,
    /// Init/Core.lean:1035,1042; `Lean.MVarId.applyRfl`, Lean/Meta/Tactic/Rfl.lean:67).
    ///
    /// That `rfl` is the whole macro chain: `exact Iff.rfl` and `eq_refl` compare the sides
    /// under the elaborator's configuration, then `apply_rfl` under `approxDefEq`, with
    /// quasi-patterns (`Lean/Meta/Tactic/Rfl.lean:86`). Both comparisons here are transactional,
    /// so a goal holding a hole is retried with quasi-patterns when the first answer is no.
    pub(super) fn rewrite_reflexivity(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<bool, NatDefinitionElabError> {
        let target = self.instantiate(&goal.target)?;
        let mut value = if self.holds_synthetic_opaque([&target])? {
            self.assigning_synthetic_opaque(|trial| trial.rewrite_reflexivity_candidate(goal))?
        } else {
            None
        };
        if value.is_none() {
            value = self.rewrite_reflexivity_candidate(goal)?;
        }
        if value.is_none() && !self.txn.quasi_pattern_approx && target.has_expr_mvar() {
            self.txn.quasi_pattern_approx = true;
            let approximate = self.rewrite_reflexivity_candidate(goal);
            self.txn.quasi_pattern_approx = false;
            value = approximate?;
        }
        let Some(value) = value else {
            return Ok(false);
        };
        // Each rewrite created a separate child. Its parent's introduced-binder
        // closure remains below it on the work stack.
        self.txn
            .assign_mvar(
                goal.id.clone(),
                value,
                AssignmentJustification::Tactic {
                    tactic_name: Name::from_components(["rw", "rfl"]),
                },
            )
            .map_err(|e| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(e),
                )))
            })?;
        Ok(true)
    }

    fn rewrite_reflexivity_candidate(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        match self.rewrite_iff_reflexivity(goal)? {
            Some(value) => Ok(Some(value)),
            None => self.automatic_reflexivity_candidate(goal, true),
        }
    }

    /// `Iff.refl a` for a goal `a ↔ b` whose sides agree at reducible transparency, the
    /// goal head read by `whnfR`. `None` for any other goal, or where `Iff.refl` is not
    /// the pin's `(a : Prop) → a ↔ a`.
    fn rewrite_iff_reflexivity(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let target = self.whnf_with_transparency(
            &goal.target,
            UnificationTransparency::Abbreviations,
            true,
        )?;
        let iff = Name::from_components(["Iff"]);
        let ExprNode::App { f, a: right } = target.node() else {
            return Ok(None);
        };
        let ExprNode::App { f: head, a: left } = f.node() else {
            return Ok(None);
        };
        if !matches!(head.node(), ExprNode::Const { name, levels } if name == &iff && levels.is_empty())
        {
            return Ok(None);
        }
        let refl = Name::from_components(["Iff", "refl"]);
        let statement = app(
            Expr::const_(iff, Vec::new()),
            [
                Expr::bvar(0).expect("fixed binder"),
                Expr::bvar(0).expect("fixed binder"),
            ],
        );
        if !self.txn.env.find(&refl).is_some_and(|info| {
            info.constant_val().level_params.is_empty()
                && matches!(info.constant_val().type_.node(), ExprNode::ForallE {
                    binder_type, body, binder_info: BinderInfo::Default, ..
                } if binder_type == &Expr::sort(Level::zero()) && body == &statement)
        }) {
            return Ok(None);
        }
        let mut budget = UnificationBudget::new(self.kernel);
        budget.zeta_delta = true;
        if !self.proof_types_match_with_budget(left, right, budget)? {
            return Ok(None);
        }
        Ok(Some(Expr::app(
            Expr::const_(refl, Vec::new()),
            left.clone(),
        )))
    }

    /// Automatic tactic closure uses reducible transparency for both the goal
    /// head and its operands. Ordinary `rfl` retains its separate, wider policy.
    pub(super) fn automatic_reflexivity_candidate(
        &mut self,
        goal: &ProofGoal,
        zeta_delta: bool,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let transparency = UnificationTransparency::Abbreviations;
        let target = self.whnf_with_transparency(&goal.target, transparency, zeta_delta)?;
        if let Some((level, alpha, left, beta, right)) = equality::heterogeneous_target(&target) {
            let mut budget = UnificationBudget::new(self.kernel);
            budget.zeta_delta = zeta_delta;
            let alpha_nf = self.whnf_with_transparency(&alpha, transparency, zeta_delta)?;
            let beta_nf = self.whnf_with_transparency(&beta, transparency, zeta_delta)?;
            if !self.proof_types_match_with_budget(&alpha_nf, &beta_nf, budget)? {
                return Ok(None);
            }
            let left_nf = self.whnf_with_transparency(&left, transparency, zeta_delta)?;
            let right_nf = self.whnf_with_transparency(&right, transparency, zeta_delta)?;
            // The pin's `simp only` has no `heq_self`. Keep this comparison
            // separate from the arithmetic completion for ordinary equality.
            if !self.proof_types_match_with_budget(&left_nf, &right_nf, budget)? {
                return Ok(None);
            }
            return Ok(Some(app(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![level]),
                [alpha, left_nf],
            )));
        }
        let Some((level, alpha, left, right)) = equality_target(&target) else {
            return Ok(None);
        };
        if self.rewrite_same(&left, &right)? {
            return Ok(Some(app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                [alpha, left],
            )));
        }
        // Source WHNF can select a generated matcher after `rw [f.eq_unfold]`.
        // Keep the original terms as well. Normalization can hide the class
        // operations that the unifier's offset comparison reads by shape.
        let left_nf = self.whnf_with_transparency(&left, transparency, zeta_delta)?;
        let right_nf = self.whnf_with_transparency(&right, transparency, zeta_delta)?;
        if self.rewrite_same(&left_nf, &right_nf)? {
            return Ok(Some(app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                [alpha, left_nf],
            )));
        }
        if self.reducible_whnf_heads_irreconcilable(&alpha, &left_nf, &right_nf)? {
            return Ok(None);
        }
        let mut budget = UnificationBudget::new(self.kernel);
        budget.zeta_delta = zeta_delta;
        budget.offset_constraints = true;
        let head_is_matcher = |expr: &Expr| {
            let mut cur = expr;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = cur.node() {
                cur = f;
            }
            matches!(
                cur.node(),
                ExprNode::Const { name, .. }
                    if crate::source::matcher::journal::matcher_shaped(name)
            )
        };
        let retry_unreduced = {
            let mut alpha_head = &alpha;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = alpha_head.node()
            {
                alpha_head = f;
            }
            let head_is_matcher_or_nat_offset = |expr: &Expr, allow_nat_offset: bool| {
                let mut cur = expr;
                while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = cur.node() {
                    cur = f;
                }
                match cur.node() {
                    ExprNode::Lit {
                        literal: Literal::Nat(_),
                    } => allow_nat_offset,
                    ExprNode::Const { name, .. } => {
                        crate::source::matcher::journal::matcher_shaped(name)
                            || (allow_nat_offset
                                && (*name == Name::from_components(["HAdd", "hAdd"])
                                    || *name == Name::from_components(["Add", "add"])
                                    || *name == Name::from_components(["Nat", "add"])
                                    || *name == Name::from_components(["Nat", "succ"])
                                    || *name == Name::from_components(["Nat", "zero"])
                                    || *name == Name::from_components(["OfNat", "ofNat"])))
                    }
                    _ => false,
                }
            };
            match alpha_head.node() {
                ExprNode::Const { name, .. }
                    if matches!(self.txn.env.find(name), Some(ConstantInfo::Induct(_))) =>
                {
                    let is_nat = *name == Name::from_components(["Nat"]);
                    head_is_matcher_or_nat_offset(&left, is_nat)
                        || head_is_matcher_or_nat_offset(&right, is_nat)
                }
                _ => true,
            }
        };
        let has_matcher = head_is_matcher(&left) || head_is_matcher(&right);
        let mut equal = if retry_unreduced && !has_matcher {
            self.proof_types_match_with_budget(&left, &right, budget)?
        } else {
            let mut eq = self.proof_types_match_with_budget(&left_nf, &right_nf, budget)?;
            if !eq && retry_unreduced && (left_nf != left || right_nf != right) {
                eq = self.proof_types_match_with_budget(&left, &right, budget)?;
            }
            eq
        };
        // `whnf_with_transparency` only reduces top-level matchers/recursors; when a
        // matcher, recursor (`Nat.rec`/`Nat.casesOn`), or `let` sits inside a congruence
        // argument (e.g. `succ i (f.match_1 ...)` or `succ i (let _; Nat.rec ... (j + 1) ...)`
        // after `rw [f, dite_eq_right ...]`), Lean 4's `with_reducible rfl` reduces it via
        // `whnfCore` (`reduceMatcher?` + `reduceRec` + `cleanupNatOffsetMajor`). Mirror that
        // with reducible-only `dsimp`.
        if !equal
            && (self.expr_has_reducible_redex(&left_nf)?
                || self.expr_has_reducible_redex(&right_nf)?)
        {
            let left_d = self.dsimp_reduce_reducible(&left_nf, zeta_delta)?;
            let right_d = self.dsimp_reduce_reducible(&right_nf, zeta_delta)?;
            if left_d != left_nf || right_d != right_nf {
                equal = self.proof_types_match_with_budget(&left_d, &right_d, budget)?;
            }
        }
        if !equal
            && !self.automatic_nat_offset_reflexivity(&alpha, &left, &right, zeta_delta)?
            && !self.rewrite_arithmetic_reflexivity(goal, &left, &right, budget)?
        {
            return Ok(None);
        }
        Ok(Some(app(
            Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
            [alpha, left_nf],
        )))
    }

    /// True when two `Abbreviations`-WHNF expressions of non-Prop type `alpha`
    /// have distinct rigid heads that `dsimp_reduce_reducible` (beta/zeta/iota/proj
    /// and reducible unfolding) and `offset_constraints` cannot equate, as in
    /// `Poly.denote ...` vs `HAdd.hAdd Int ...` when checking `eq_self`.
    fn reducible_whnf_heads_irreconcilable(
        &mut self,
        alpha: &Expr,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut alpha_head = alpha;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = alpha_head.node() {
            alpha_head = f;
        }
        let non_prop_alpha = match alpha_head.node() {
            ExprNode::Sort { .. } => true,
            ExprNode::Const { name, .. } => {
                if let Some(ConstantInfo::Induct(ind)) = self.txn.env.find(name) {
                    // Single-constructor inductives (`Subtype`, `Prod`, `Fin`, `PUnit`,
                    // etc.) participate in `record_eta` / `unit_like_eta`, where a
                    // constructor head can be definitionally equal to a neutral head
                    // (or two neutrals in a unit-like record). Never short-circuit them.
                    if ind.ctors.len() == 1 {
                        false
                    } else {
                        let mut sort = &ind.base.type_;
                        loop {
                            match sort.node() {
                                ExprNode::ForallE { body, .. } => sort = body,
                                ExprNode::MData { expr, .. } => sort = expr,
                                ExprNode::Sort { level } => break level.is_never_zero(),
                                _ => break false,
                            }
                        }
                    }
                } else {
                    false
                }
            }
            _ => false,
        };
        if !non_prop_alpha {
            return Ok(false);
        }
        let alpha_may_be_nat = matches!(
            alpha_head.node(),
            ExprNode::Const { name, .. } if *name == Name::from_components(["Nat"])
        );
        let is_nat_arith_head = |name: &Name| {
            matches!(
                name,
                n if *n == Name::from_components(["Nat", "zero"])
                    || *n == Name::from_components(["Nat", "succ"])
                    || *n == Name::from_components(["Nat", "add"])
                    || *n == Name::from_components(["Nat", "sub"])
                    || *n == Name::from_components(["Nat", "mul"])
                    || *n == Name::from_components(["Nat", "div"])
                    || *n == Name::from_components(["Nat", "mod"])
                    || *n == Name::from_components(["Nat", "pow"])
                    || *n == Name::from_components(["Nat", "gcd"])
                    || *n == Name::from_components(["Nat", "shiftLeft"])
                    || *n == Name::from_components(["Nat", "shiftRight"])
                    || *n == Name::from_components(["Nat", "land"])
                    || *n == Name::from_components(["Nat", "lor"])
                    || *n == Name::from_components(["Nat", "xor"])
                    || *n == Name::from_components(["Add", "add"])
                    || *n == Name::from_components(["HAdd", "hAdd"])
                    || *n == Name::from_components(["Sub", "sub"])
                    || *n == Name::from_components(["HSub", "hSub"])
                    || *n == Name::from_components(["Mul", "mul"])
                    || *n == Name::from_components(["HMul", "hMul"])
                    || *n == Name::from_components(["Div", "div"])
                    || *n == Name::from_components(["HDiv", "hDiv"])
                    || *n == Name::from_components(["Mod", "mod"])
                    || *n == Name::from_components(["HMod", "hMod"])
                    || *n == Name::from_components(["Pow", "pow"])
                    || *n == Name::from_components(["HPow", "hPow"])
                    || *n == Name::from_components(["ShiftLeft", "shiftLeft"])
                    || *n == Name::from_components(["HShiftLeft", "hShiftLeft"])
                    || *n == Name::from_components(["ShiftRight", "shiftRight"])
                    || *n == Name::from_components(["HShiftRight", "hShiftRight"])
                    || *n == Name::from_components(["AndOp", "and"])
                    || *n == Name::from_components(["HAnd", "hAnd"])
                    || *n == Name::from_components(["OrOp", "or"])
                    || *n == Name::from_components(["HOr", "hOr"])
                    || *n == Name::from_components(["XorOp", "xor"])
                    || *n == Name::from_components(["HXor", "hXor"])
                    || *n == Name::from_components(["OfNat", "ofNat"])
            )
        };
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        #[derive(PartialEq, Eq)]
        enum RigidHead {
            Const(Name),
            FVar(FVarId),
            Sort,
            Lit,
        }
        let mut classify = |expr: &Expr| -> Result<Option<RigidHead>, NatDefinitionElabError> {
            let mut cursor = expr;
            let mut has_args = false;
            loop {
                match cursor.node() {
                    ExprNode::MData { expr: inner, .. } => cursor = inner,
                    ExprNode::App { f, .. } => {
                        has_args = true;
                        cursor = f;
                    }
                    _ => break,
                }
            }
            match cursor.node() {
                ExprNode::Sort { .. } if !has_args => Ok(Some(RigidHead::Sort)),
                ExprNode::Lit { .. } if !has_args => {
                    if alpha_may_be_nat {
                        Ok(None)
                    } else {
                        Ok(Some(RigidHead::Lit))
                    }
                }
                ExprNode::FVar { id } => {
                    if self
                        .txn
                        .lctx
                        .find(id)
                        .is_some_and(|local| local.value.is_none())
                    {
                        Ok(Some(RigidHead::FVar(id.clone())))
                    } else {
                        Ok(None)
                    }
                }
                ExprNode::Const { name, .. } => {
                    if alpha_may_be_nat && is_nat_arith_head(name) {
                        return Ok(None);
                    }
                    let is_rigid_non_defn = matches!(
                        self.txn.env.find(name),
                        Some(
                            ConstantInfo::Induct(_)
                                | ConstantInfo::Ctor(_)
                                | ConstantInfo::Axiom(_)
                                | ConstantInfo::Opaque(_)
                        )
                    );
                    if is_rigid_non_defn {
                        return Ok(Some(RigidHead::Const(name.clone())));
                    }
                    let is_rigid_defn_candidate = match self.txn.env.find(name) {
                        Some(ConstantInfo::Defn(def)) if def.safety == DefinitionSafety::Safe => {
                            table.status(name) != crate::reducibility::Reducibility::Reducible
                                && !crate::source::matcher::journal::matcher_shaped(name)
                                && crate::records::projection::generated_projection(
                                    &self.txn.env,
                                    def,
                                    || Ok::<(), NatDefinitionElabError>(()),
                                )
                                .ok()
                                .flatten()
                                .is_none()
                        }
                        _ => false,
                    };
                    if is_rigid_defn_candidate && !self.is_auxiliary_recursor(name)? {
                        Ok(Some(RigidHead::Const(name.clone())))
                    } else {
                        Ok(None)
                    }
                }
                _ => Ok(None),
            }
        };
        let left_head = classify(left)?;
        let right_head = classify(right)?;
        Ok(match (left_head, right_head) {
            (Some(l), Some(r)) => l != r,
            _ => false,
        })
    }

    fn expr_has_reducible_redex(&mut self, expr: &Expr) -> Result<bool, NatDefinitionElabError> {
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut seen = HashSet::new();
        let mut stack = vec![expr];
        while let Some(node) = stack.pop() {
            if !seen.insert(node.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match node.node() {
                ExprNode::LetE { .. } => return Ok(true),
                ExprNode::App { f, a } => {
                    if matches!(f.node(), ExprNode::Lam { .. }) {
                        return Ok(true);
                    }
                    let mut head = f;
                    let mut args = vec![a];
                    while let ExprNode::App { f: inner, a: arg } = head.node() {
                        args.push(arg);
                        head = inner;
                    }
                    if let ExprNode::Const { name, .. } = head.node() {
                        if let Some(ConstantInfo::Rec(rec)) = self.txn.env.find(name) {
                            let major_pos = (rec.num_params as usize)
                                + (rec.num_motives as usize)
                                + (rec.num_minors as usize)
                                + (rec.num_indices as usize);
                            if args.len() > major_pos {
                                let major = args[args.len() - 1 - major_pos];
                                let mut major_head = major;
                                while let ExprNode::App { f: mf, .. }
                                | ExprNode::MData { expr: mf, .. } = major_head.node()
                                {
                                    major_head = mf;
                                }
                                let stuck_major = match major_head.node() {
                                    ExprNode::BVar { .. } => true,
                                    ExprNode::FVar { id } => self
                                        .txn
                                        .lctx
                                        .find(id)
                                        .is_some_and(|local| local.value.is_none()),
                                    ExprNode::Const { name: mname, .. } => {
                                        let is_rigid_non_defn = matches!(
                                            self.txn.env.find(mname),
                                            Some(ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_))
                                        );
                                        if is_rigid_non_defn {
                                            true
                                        } else {
                                            let is_rigid_defn_candidate = match self
                                                .txn
                                                .env
                                                .find(mname)
                                            {
                                                Some(ConstantInfo::Defn(def))
                                                    if def.safety == DefinitionSafety::Safe =>
                                                {
                                                    (major.has_fvar() || major.has_loose_bvars())
                                                        && table.status(mname)
                                                            != crate::reducibility::Reducibility::Reducible
                                                        && !crate::source::matcher::journal::matcher_shaped(mname)
                                                        && crate::records::projection::generated_projection(
                                                            &self.txn.env,
                                                            def,
                                                            || Ok::<(), NatDefinitionElabError>(()),
                                                        )
                                                        .ok()
                                                        .flatten()
                                                        .is_none()
                                                        && *mname
                                                            != Name::from_components(["OfNat", "ofNat"])
                                                        && *mname
                                                            != Name::from_components(["HAdd", "hAdd"])
                                                        && *mname
                                                            != Name::from_components(["Add", "add"])
                                                        && *mname
                                                            != Name::from_components(["Nat", "add"])
                                                }
                                                _ => false,
                                            };
                                            is_rigid_defn_candidate
                                                && !self.is_auxiliary_recursor(mname)?
                                        }
                                    }
                                    _ => false,
                                };
                                if !stuck_major {
                                    return Ok(true);
                                }
                            }
                        } else if crate::source::matcher::journal::matcher_shaped(name)
                            || self.is_auxiliary_recursor(name)?
                        {
                            return Ok(true);
                        }
                    }
                    stack.push(head);
                    stack.extend(args);
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push(binder_type);
                    stack.push(body);
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    stack.push(expr);
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// K1 also checks closed operations outside the offset evaluator, including
    /// resource-limited shifts. Expose a reducible head only at an endpoint.
    /// Inside the operation, read operands by shape, preserving the distinction
    /// between `double 3` and `two * 3` even when both evaluate to six.
    fn rewrite_arithmetic_reflexivity(
        &mut self,
        goal: &ProofGoal,
        left: &Expr,
        right: &Expr,
        budget: UnificationBudget,
    ) -> Result<bool, NatDefinitionElabError> {
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        // K1 runs in an empty local context: only closed terms qualify, even when
        // a reduction below would have discarded the open part.
        if [&left, &right].iter().any(|term| {
            term.has_fvar()
                || term.has_expr_mvar()
                || term.has_level_mvar()
                || term.has_loose_bvars()
        }) {
            return Ok(false);
        }
        let mut exposed = [left.clone(), right.clone()];
        let mut work = vec![(left.clone(), Some(0)), (right.clone(), Some(1))];
        // Every visited term stays alive, so an allocation identity is never reused.
        let mut visited = Vec::new();
        let mut seen = HashSet::new();
        while let Some((term, endpoint)) = work.pop() {
            if !seen.insert((term.allocation_identity(), endpoint)) {
                continue;
            }
            self.tick()?;
            let mut head = &term;
            let mut arguments = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                arguments.push(a.clone());
                head = f;
            }
            match head.node() {
                ExprNode::Lit {
                    literal: Literal::Nat(_),
                } if arguments.is_empty() => {}
                ExprNode::MData { expr, .. } if arguments.is_empty() => {
                    work.push((expr.clone(), endpoint));
                }
                // A source ascription `(10 : Nat)` is the numeral itself at the pin; this
                // elaborator keeps it as `let _ : T := e; _`, which zeta-free WHNF leaves.
                ExprNode::LetE { value, .. }
                    if arguments.is_empty() && matching::is_ascription(&term) =>
                {
                    work.push((value.clone(), endpoint));
                }
                ExprNode::Const { name, levels }
                    if levels.is_empty() && self.exact_nat_intrinsic(name) =>
                {
                    work.extend(arguments.into_iter().map(|argument| (argument, None)));
                }
                ExprNode::Const { name, .. }
                    if nat_arithmetic_operands(name, &arguments).is_some() =>
                {
                    let operands = nat_arithmetic_operands(name, &arguments).unwrap_or_default();
                    for &index in operands {
                        work.push((arguments[index].clone(), None));
                    }
                }
                _ => {
                    let Some(index) = endpoint else {
                        return Ok(false);
                    };
                    let reduced = self.automatic_arithmetic_head(&term, false)?;
                    if reduced == term {
                        return Ok(false);
                    }
                    exposed[index] = reduced.clone();
                    work.push((reduced, None));
                }
            }
            visited.push(term);
        }
        match fln_kernel::check_def_eq(&self.txn.env, &[], &left, &right, self.kernel) {
            Outcome::Complete(Verdict::Accepted { .. }) => {
                // Conversion is necessary but can also compute shifts and
                // nonstandard dictionaries. The source offset rules still
                // have to justify closure on the exposed endpoints. The
                // original pair was already tried before this fallback.
                if exposed[0] == left && exposed[1] == right {
                    return Ok(false);
                }
                self.proof_types_match_with_budget(&exposed[0], &exposed[1], budget)
            }
            Outcome::Complete(Verdict::Rejected { .. }) => Ok(false),
            outcome => Err(failure(SourceInferenceError::Unification(Box::new(
                UnificationError::AssignmentCheck {
                    id: goal.id.clone(),
                    outcome: Box::new(outcome),
                },
            )))),
        }
    }

    /// `name` is one of the seed's Nat intrinsics returning `Nat`, and the
    /// environment holds exactly the seed's checked declaration under that name.
    fn exact_nat_intrinsic(&self, name: &Name) -> bool {
        let Some(expected) = crate::seed::source_intrinsic_seed_declaration(name) else {
            return false;
        };
        let expected = match expected {
            Declaration::Axiom(value) => ConstantInfo::Axiom(value),
            Declaration::Defn(value) => ConstantInfo::Defn(value),
            _ => return false,
        };
        let mut result = &expected.constant_val().type_;
        while let ExprNode::ForallE { body, .. } = result.node() {
            result = body;
        }
        matches!(result.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["Nat"]) && levels.is_empty())
            && self.txn.env.find(name) == Some(&expected)
            && (name != &Name::from_components(["Nat", "add"])
                || crate::seed::has_nat_add_seed_dependencies(&self.txn.env))
    }

    pub(super) fn settle_rewrite_postponed_tactics(
        &mut self,
        premises: &mut Vec<ProofGoal>,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.postponed_tactics.is_empty() || !self.postponed_substs.is_empty() {
            self.resolve_instances(false)?;
            self.flush(false)?;
            if !self.postponed_tactics.is_empty() {
                self.resume_postponed_tactics_from(0, false)?;
                self.resolve_instances(false)?;
                self.flush(false)?;
            }
            premises.retain(|premise| !self.txn.mvars.is_assigned(&premise.id));
        }
        Ok(())
    }

    pub(super) fn collect_rewrite_refinement_holes(
        &mut self,
        parent: &ProofGoal,
        frame: refine::RefinementFrame,
        premises: &mut Vec<ProofGoal>,
    ) -> Result<(), NatDefinitionElabError> {
        self.tag_refinement_goals(parent, &frame, "rw");
        // Mirror `Lean/Elab/Tactic/Rewrite.lean:27,36` (`mvarCounterSaved`):
        // metavariables created before this rewrite rule started (such as a
        // named synthetic hole `?msb` reused across rules in `rw [r1 ?msb, r2 ?msb]`)
        // already belong to an earlier goal and must not become duplicate goals here.
        let source = Name::from_components(["_fln_source"]);
        premises.retain(|premise| {
            !(premise.id.0.parent() == source
                && matches!(premise.id.0.leaf_view(), LeafView::Num(index) if index < frame.first_name))
        });
        for (hole_name, mut hole) in frame.holes {
            self.tick()?;
            // `matching.rs` collects `implicit_holes` from `rule.value` using raw
            // `declaration.lctx`, which for a telescoped synthetic hole is empty.
            // Replace any raw entry with the scoped `ProofGoal` recorded in `frame`.
            premises.retain(|premise| premise.id != hole.id);
            if self.txn.mvars.is_assigned(&hole.id) {
                continue;
            }
            hole.target = self.instantiate(&hole.target)?;
            if let Some(name) = hole_name
                && self
                    .named_refinement_holes
                    .get(&name)
                    .is_some_and(|existing| existing.id == hole.id)
            {
                self.named_refinement_holes.insert(name, hole.clone());
            }
            premises.push(hole);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::source) fn rewrite_proof_term<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        rule: Typed,
        reverse: bool,
        occs: &RewriteOccs,
        remaining: VecDeque<RewriteRule<'a>>,
        close: bool,
        refinement_depth: Option<usize>,
    ) -> Result<(), NatDefinitionElabError> {
        let frame = refinement_depth
            .map(|depth| self.pop_refinement_frame(depth))
            .transpose()?;
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let original_target = self.instantiate(&goal.target)?;
        let hb0 = self.txn.budget.heartbeats_consumed;
        let RewriteMatch {
            rule,
            occurrence,
            mut premises,
            pre_abstracted,
            ..
        } = self
            .instantiate_rewrite_rule_occs(rule, &original_target, reverse, false, &[], occs)?
            .ok_or_else(|| error(TacticError::RewriteNoMatch))?;
        let hb1 = self.txn.budget.heartbeats_consumed;
        self.settle_rewrite_postponed_tactics(&mut premises)?;
        let hb2 = self.txn.budget.heartbeats_consumed;
        if let Some(frame) = frame {
            self.collect_rewrite_refinement_holes(&goal, frame, &mut premises)?;
        }
        let (next_goal, value) = self.rewrite_transport_with_template(
            &goal,
            rule,
            &occurrence,
            reverse,
            true,
            pre_abstracted,
        )?;
        let hb3 = self.txn.budget.heartbeats_consumed;
        if hb3.saturating_sub(hb0) >= 2000 && std::env::var_os("FLN_TRACE_HB").is_some() {
            eprintln!(
                "[FLN_TRACE_HB] rw_term match={} settle={} transport={} total={}",
                hb1 - hb0,
                hb2 - hb1,
                hb3 - hb2,
                hb3
            );
        }
        proof.work.push(Work::Close(goal, value));
        // LIFO: the rewritten goal comes first, then this rule's premises in
        // telescope order. A later rule's premises precede earlier ones.
        proof
            .work
            .extend(premises.into_iter().rev().map(Work::Goal));
        proof.work.push(Work::Rewrite(next_goal, remaining, close));
        Ok(())
    }

    /// Conversion mode's rewrite of an expression by one rule (`MVarId.rewrite`, vendored
    /// src/Lean/Meta/Tactic/Rewrite.lean, as `Conv.evalRewrite` calls it on `lhs`): `lhs` with
    /// selected occurrences of the rule's instantiated side replaced, the equation
    /// `congrArg (fun _a => …) h` between them, and the rule's hypotheses left as goals.
    pub(in crate::source) fn conv_rewrite_expression(
        &mut self,
        lhs: &Expr,
        rule: Typed,
        reverse: bool,
        occs: &RewriteOccs,
    ) -> Result<(Expr, Expr, Vec<ProofGoal>), NatDefinitionElabError> {
        self.flush(false)?;
        let target = self.instantiate(lhs)?;
        let RewriteMatch {
            rule,
            occurrence,
            mut premises,
            pre_abstracted,
            ..
        } = self
            .instantiate_rewrite_rule_occs(rule, &target, reverse, false, &[], occs)?
            .ok_or_else(|| error(TacticError::RewriteNoMatch))?;
        self.settle_rewrite_postponed_tactics(&mut premises)?;
        let (next, proof) = self.conv_congr_arg_step_with_template(
            &target,
            rule,
            &occurrence,
            reverse,
            true,
            pre_abstracted,
        )?;
        Ok((next, proof, premises))
    }

    /// `target` with `occurrence` (an instance of the side `evidence` rewrites, its right side
    /// when `reverse`) replaced by the other side, and `congrArg (fun _a => …) h : target =
    /// target'`, `h` the evidence reversed by equality induction when `reverse`.
    /// The congruence is built through the shared Eq.rec proof constructor, so
    /// the native source seed needs no separately named Prelude helper.
    /// With `kabstract`, every
    /// instance of `occurrence` is abstracted as `rw` abstracts it
    /// ([`Self::rewrite_kabstract`]; the pin's conv `rewrite` is the same `MVarId.rewrite`,
    /// Lean/Meta/Tactic/Rewrite.lean:47); otherwise only its exact copies, as simp's step.
    pub(in crate::source) fn conv_congr_arg_step(
        &mut self,
        target: &Expr,
        evidence: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
    ) -> Result<(Expr, Expr), NatDefinitionElabError> {
        self.conv_congr_arg_step_with_template(
            target, evidence, occurrence, reverse, kabstract, None,
        )
    }

    fn conv_congr_arg_step_with_template(
        &mut self,
        target: &Expr,
        evidence: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
        pre_abstracted: Option<(FVarId, Expr)>,
    ) -> Result<(Expr, Expr), NatDefinitionElabError> {
        let evidence_type = self.whnf(&evidence.type_)?;
        let (u, alpha, from, to) =
            equality_target(&evidence_type).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let from = self.instantiate(&from)?;
        let to = self.instantiate(&to)?;
        let alpha = self.instantiate(&alpha)?;
        let value = self.instantiate(&evidence.value)?;
        let pattern = self.instantiate(occurrence)?;
        if pattern.has_expr_mvar()
            || pattern.has_loose_bvars()
            || !self.rewrite_levels_known(&pattern, target)?
        {
            return Err(error(TacticError::ExpectedEquality));
        }
        let (replacement, equation) = if reverse {
            (
                from.clone(),
                self.symmetric_equality(&u, &alpha, &from, &to, value)?,
            )
        } else {
            (to, value)
        };
        let target_type = self
            .known_type(target)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let target_type = self.instantiate(&target_type)?;
        let (marker, template, matched) = match pre_abstracted {
            Some((marker, template)) => (marker, template, true),
            None => {
                let marker = FVarId(self.fresh_name()?);
                if kabstract {
                    let (template, matched) =
                        self.rewrite_motive(target, &pattern, &marker, &alpha)?;
                    (marker, template, matched)
                } else {
                    let (template, matched) =
                        self.select_simp_template(target, &pattern, &marker, &alpha, &target_type)?;
                    (marker, template, matched)
                }
            }
        };
        if !matched {
            return Err(error(TacticError::RewriteNoMatch));
        }
        let abstracted = template
            .abstract_fvar(&marker, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let next = self.substitute(&abstracted, &replacement)?;
        let next = self.instantiate(&next)?;
        let sort = self
            .known_type(&target_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let v = self.sort_level(&Typed {
            value: target_type.clone(),
            type_: sort,
        })?;
        let motive = Expr::lam(
            Name::from_components(["_a"]),
            alpha.clone(),
            abstracted,
            BinderInfo::Default,
        );
        let proof = self.selector_congruence(
            &Typed {
                value: equation,
                type_: equality::equation(u, alpha, pattern, replacement.clone()),
            },
            &target_type,
            &v,
            &motive,
        )?;
        if !kabstract && self.simp_single_pass {
            self.simp_single_pass_frozen.push(replacement);
        }
        Ok((next, proof.value))
    }

    /// `rw [f]` for a definition `f`: its equation theorems in order, the first that
    /// rewrites the goal (`withRWRulesSeq`, vendored Lean/Elab/Tactic/Rewrite.lean:84-100).
    /// Each is tried from the same state, which a failed attempt leaves untouched.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::source) fn rewrite_with_equations<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        declaration: &Name,
        equations: &[Name],
        reverse: bool,
        occs: &RewriteOccs,
        remaining: VecDeque<RewriteRule<'a>>,
        close: bool,
    ) -> Result<(), NatDefinitionElabError> {
        for equation in equations {
            self.tick()?;
            let mut trial = self.rewrite_trial();
            let mut trial_proof = proof.clone();
            let attempt = trial.constant(equation).and_then(|rule| {
                trial.rewrite_proof_term(
                    &mut trial_proof,
                    goal.clone(),
                    rule,
                    reverse,
                    occs,
                    remaining.clone(),
                    close,
                    None,
                )
            });
            match attempt {
                Ok(()) => {
                    *self = trial;
                    *proof = trial_proof;
                    return Ok(());
                }
                Err(problem)
                    if backtrack::recoverable(&problem) || Self::rewrite_nonmatch(&problem) =>
                {
                    self.charge_rewrite_trial(&trial);
                }
                Err(problem) => return Err(problem),
            }
        }
        Err(error(TacticError::RewriteEquations {
            declaration: declaration.clone(),
            hint: equations.len() != 1,
        }))
    }

    /// Build one ordinary conversion/equality transport. The caller owns the
    /// continuation and must close introduced binders only after its child.
    /// `kabstract` abstracts every instance of the occurrence as `rw` does
    /// ([`Self::rewrite_kabstract`]); otherwise only its exact copies.
    pub(in crate::source::tactics) fn rewrite_transport(
        &mut self,
        goal: &ProofGoal,
        rule: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
    ) -> Result<(ProofGoal, Expr), NatDefinitionElabError> {
        self.rewrite_transport_with_template(goal, rule, occurrence, reverse, kabstract, None)
    }

    fn rewrite_transport_with_template(
        &mut self,
        goal: &ProofGoal,
        rule: Typed,
        occurrence: &Expr,
        reverse: bool,
        kabstract: bool,
        pre_abstracted: Option<(FVarId, Expr)>,
    ) -> Result<(ProofGoal, Expr), NatDefinitionElabError> {
        let rule_type = self.whnf(&rule.type_)?;
        let (u, alpha, from, to) =
            equality_target(&rule_type).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let target = self.instantiate(&goal.target)?;
        let from = self.instantiate(&from)?;
        let to = self.instantiate(&to)?;
        let alpha = self.instantiate(&alpha)?;
        let rule_value = self.instantiate(&rule.value)?;
        let pattern = occurrence;
        let replacement = if reverse { &from } else { &to };
        if !self.rewrite_mvars_known(pattern, &target)?
            || pattern.has_loose_bvars()
            || !self.rewrite_levels_known(pattern, &target)?
        {
            return Err(error(TacticError::ExpectedEquality));
        }
        let (marker, witness, template, matched, used_witness) = match pre_abstracted {
            Some((marker, template)) => (marker, None, template, true, false),
            None => {
                let marker = FVarId(self.fresh_name()?);
                if kabstract {
                    let (template, matched) =
                        self.rewrite_motive(&target, pattern, &marker, &alpha)?;
                    (marker, None, template, matched, false)
                } else {
                    let target_sort = self
                        .known_type(&target)?
                        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                    let witness = Some(FVarId(self.fresh_name()?));
                    let cast_start = if reverse { &to } else { &from };
                    let cast_ctx = witness.as_ref().map(|witness| SimpCastContext {
                        u: &u,
                        alpha: &alpha,
                        start: cast_start,
                        witness,
                    });
                    let (template, matched, used_witness) = self.select_simp_template_with_cast(
                        &target,
                        pattern,
                        &marker,
                        &alpha,
                        &target_sort,
                        cast_ctx,
                    )?;
                    (marker, witness, template, matched, used_witness)
                }
            }
        };
        if !matched {
            if !kabstract && self.proof_types_match_default(pattern, replacement)? {
                let (next_target, replaced) =
                    self.rewrite_template(&target, pattern, replacement)?;
                if replaced
                    && !self.rewrite_same(&target, &next_target)?
                    && !has_stale_decidable_instance_rewrite(&target, &next_target)
                    && self.known_type(&next_target)?.is_some()
                    && self.proof_types_match_default(&next_target, &target)?
                {
                    let (child, mut next_goal) = self.proof_goal(next_target)?;
                    if !self.rewrite_same(&target, pattern)? {
                        next_goal.no_implicit_lambda = goal.no_implicit_lambda;
                    }
                    if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
                        self.goal_tags.insert(next_goal.id.clone(), tag);
                    }
                    return Ok((next_goal, child));
                }
            }
            return Err(error(TacticError::RewriteNoMatch));
        }
        // When a reverse rewrite (`← h : b = a`) cast a dependent proof field
        // along `witness : b = marker`, invert `rule_value : a = b` to
        // `symm_value : b = a` and emit the forward `Eq.rec` transport so
        // `template[b, Eq.refl b]` reduces definitionally to `target`.
        let eq_symm_name = Name::from_components(["Eq", "symm"]);
        let (eq_start, eq_end, eq_proof, use_forward) = if used_witness && reverse {
            let symm_value = if self.txn.env.contains(&eq_symm_name) {
                app(
                    Expr::const_(eq_symm_name, vec![u.clone()]),
                    [alpha.clone(), from.clone(), to.clone(), rule_value],
                )
            } else {
                let eq_refl = app(
                    Expr::const_(Name::from_components(["Eq", "refl"]), vec![u.clone()]),
                    [alpha.clone(), from.clone()],
                );
                let symm_motive = Expr::lam(
                    Name::from_components(["_x"]),
                    alpha.clone(),
                    Expr::lam(
                        Name::from_components(["_h"]),
                        equality::equation(
                            u.clone(),
                            alpha.clone(),
                            from.clone(),
                            Expr::bvar(0).expect("zero bvar"),
                        ),
                        equality::equation(
                            u.clone(),
                            alpha.clone(),
                            Expr::bvar(1).expect("one bvar"),
                            from.clone(),
                        ),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                );
                app(
                    Expr::const_(
                        Name::from_components(["Eq", "rec"]),
                        vec![Level::zero(), u.clone()],
                    ),
                    [
                        alpha.clone(),
                        from.clone(),
                        symm_motive,
                        eq_refl,
                        to.clone(),
                        rule_value,
                    ],
                )
            };
            (to, from, symm_value, true)
        } else if !reverse && !used_witness && self.txn.env.contains(&eq_symm_name) {
            // `T a` from `T b` along `h : a = b` is the backward transport along `h.symm`. Its
            // motive holds the goal once, and it needs no identity function.
            let symm_value = app(
                Expr::const_(eq_symm_name, vec![u.clone()]),
                [alpha.clone(), from.clone(), to.clone(), rule_value],
            );
            (to, from, symm_value, false)
        } else {
            (from, to, rule_value, !reverse)
        };
        let replacement = if !use_forward { &eq_start } else { &eq_end };
        let next_target = if used_witness {
            let witness_id = witness
                .as_ref()
                .expect("used_witness requires a fresh witness fvar");
            let with_witness = template
                .abstract_fvar(witness_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let with_witness = self.substitute(&with_witness, &eq_proof)?;
            let abstracted = with_witness
                .abstract_fvar(&marker, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            self.substitute(&abstracted, replacement)?
        } else {
            let abstracted = template
                .abstract_fvar(&marker, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            self.substitute(&abstracted, replacement)?
        };
        let universe = self
            .known_type(&target)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.whnf(&universe)?;
        let ExprNode::Sort { level: v } = universe.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let (child, mut next_goal) = self.proof_goal(next_target)?;
        if !self.rewrite_same(&target, pattern)? {
            next_goal.no_implicit_lambda = goal.no_implicit_lambda;
        }
        // Retain the original rule even for definitionally equal endpoints.
        // Its arguments must reach final admission before beta/zeta reduction
        // can erase them, including answers to otherwise unused side goals.
        let eq_domain = app(
            Expr::const_(Name::from_components(["Eq"]), vec![u.clone()]),
            [alpha.clone(), eq_start.clone(), Expr::fvar(marker.clone())],
        );
        // Forward: Eq.rec (fun z _ => T z -> T a) id h : T b -> T a.
        // Backward: Eq.rec (fun z _ => T z) child h : T b.
        // Both directions retain the actual equality proof.
        let (motive_body, minor) = if !use_forward {
            (template, child.clone())
        } else {
            (
                Expr::forall_e(
                    Name::anonymous(),
                    template,
                    target.clone(),
                    BinderInfo::Default,
                ),
                Expr::lam(
                    Name::anonymous(),
                    target,
                    Expr::bvar(0).expect("fixed identity binder"),
                    BinderInfo::Default,
                ),
            )
        };
        let motive_body = if used_witness {
            let witness_id = witness
                .as_ref()
                .expect("used_witness requires a fresh witness fvar");
            motive_body
                .abstract_fvar(witness_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?
        } else {
            motive_body
        };
        let motive_body = Expr::lam(
            Name::from_components(["t"]),
            eq_domain,
            motive_body,
            BinderInfo::Default,
        )
        .abstract_fvar(&marker, 0)
        .map_err(|_| failure(SourceInferenceError::Scope))?;
        let motive = Expr::lam(marker.0, alpha.clone(), motive_body, BinderInfo::Default);
        if !kabstract && self.simp_single_pass {
            self.simp_single_pass_frozen.push(replacement.clone());
        }
        let transport = app(
            Expr::const_(Name::from_components(["Eq", "rec"]), vec![v.clone(), u]),
            [alpha, eq_start, motive, minor, eq_end, eq_proof],
        );
        let value = if !use_forward {
            transport
        } else {
            Expr::app(transport, child)
        };
        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
            self.goal_tags.insert(next_goal.id.clone(), tag);
        }
        Ok((next_goal, value))
    }

    /// `rw`'s abstraction of `occurrence` in `target`, as the pin's `kabstract` (vendored
    /// Lean/Meta/KAbstract.lean:30-60) abstracts its instantiated pattern: a local only
    /// where it occurs; otherwise, outside-in, every subterm without loose bound variables
    /// that has the occurrence's head symbol and argument count and is its exact copy or
    /// agrees with it at reducible transparency with offset constraints (`Rewrite.Config`).
    /// An abstracted subterm's own subterms are not visited.
    fn rewrite_kabstract(
        &mut self,
        target: &Expr,
        occurrence: &Expr,
        replacement: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        if let ExprNode::FVar { id } = occurrence.node() {
            if self.has_matrix_aliases() {
                let target_id = self.resolve_matrix_alias_fvar(id);
                return self.transform_subterms(target, |context, term| {
                    let hit = matches!(
                        term.node(),
                        ExprNode::FVar { id: local }
                            if local == id || context.resolve_matrix_alias_fvar(local) == target_id
                    );
                    Ok(hit.then(|| replacement.clone()))
                });
            }
            return self.rewrite_template(target, occurrence, replacement);
        }
        let key = self.rewrite_head_key(occurrence)?;
        let mut done = HashMap::<usize, (Expr, bool)>::new();
        let mut work = vec![(target, false)];
        while let Some((term, exit)) = work.pop() {
            let identity = term.allocation_identity();
            if done.contains_key(&identity) {
                continue;
            }
            self.tick()?;
            if !exit {
                if !term.has_loose_bvars()
                    && self.rewrite_head_key(term)? == key
                    && self.rewrite_instance(term, occurrence)?
                {
                    done.insert(identity, (replacement.clone(), true));
                    continue;
                }
                work.push((term, true));
                work.extend(
                    children(term)
                        .into_iter()
                        .flatten()
                        .map(|child| (child, false)),
                );
                continue;
            }
            let changed = children(term)
                .into_iter()
                .flatten()
                .any(|e| done[&e.allocation_identity()].1);
            let value = if changed {
                rebuild(term, |e: &Expr| {
                    done.get(&e.allocation_identity())
                        .expect("postorder child")
                        .0
                        .clone()
                })
            } else {
                term.clone()
            };
            done.insert(identity, (value, changed));
        }
        Ok(done
            .remove(&target.allocation_identity())
            .expect("finished rewrite root"))
    }

    /// [`Self::rewrite_kabstract`] over the local `marker` of type `alpha`, with the pin's
    /// `check motive` (vendored Lean/Meta/Tactic/Rewrite.lean:57-73): where another type depends
    /// on the occurrence, the abstracted term may have none.
    fn rewrite_motive(
        &mut self,
        target: &Expr,
        occurrence: &Expr,
        marker: &FVarId,
        alpha: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let (template, matched) =
            self.rewrite_kabstract(target, occurrence, &Expr::fvar(marker.clone()))?;
        if matched
            && self.a_type_depends_on(&template, marker)?
            && let Some(sort) = self.known_type(target)?
        {
            let body = template
                .abstract_fvar(marker, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let name = Name::from_components(["_a"]);
            let motive = Expr::lam(name.clone(), alpha.clone(), body, BinderInfo::Default);
            let expected = Expr::forall_e(name, alpha.clone(), sort, BinderInfo::Default);
            let mut trial = self.rewrite_trial();
            let hole = trial.hole(expected)?;
            let checked = trial
                .txn
                .unify(&hole, &motive, UnificationBudget::new(trial.kernel));
            self.charge_rewrite_trial(&trial);
            // Only a verdict counts. What a hole or a budget left undecided goes on to admission.
            if let Err(UnificationError::AssignmentCheck { outcome, .. }) = checked
                && matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. }))
            {
                return Err(error(TacticError::RewriteMotive));
            }
        }
        Ok((template, matched))
    }

    /// Whether some type in `term` may depend on the local `marker`: it occurs in an argument that
    /// a later argument's type or the result's mentions, in the type of a bound variable the body
    /// uses, or in a `let` or a projection. Elsewhere any other term of its type fits as well.
    fn a_type_depends_on(
        &mut self,
        term: &Expr,
        marker: &FVarId,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut marked = HashMap::<usize, bool>::new();
        let mut work = vec![(term, false)];
        while let Some((term, exit)) = work.pop() {
            let identity = term.allocation_identity();
            if marked.contains_key(&identity) {
                continue;
            }
            self.tick()?;
            if !term.has_fvar() || matches!(term.node(), ExprNode::FVar { .. }) {
                let found = matches!(term.node(), ExprNode::FVar { id } if id == marker);
                marked.insert(identity, found);
                continue;
            }
            if !exit {
                work.push((term, true));
                work.extend(children(term).into_iter().flatten().map(|e| (e, false)));
                continue;
            }
            let found = |e: &Expr| marked[&e.allocation_identity()];
            let below = children(term).into_iter().flatten().any(found);
            let depends = below
                && match term.node() {
                    ExprNode::App { f, a } => found(a) && self.argument_is_depended_on(f),
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => found(binder_type) && body.has_loose_bvar(0),
                    ExprNode::LetE { type_, value, .. } => found(type_) || found(value),
                    ExprNode::Proj { .. } => true,
                    _ => false,
                };
            if depends {
                return Ok(true);
            }
            marked.insert(identity, below);
        }
        Ok(false)
    }

    /// Whether the type of `function`, applied to one more argument, mentions that argument; also
    /// where its declared type does not say.
    fn argument_is_depended_on(&self, function: &Expr) -> bool {
        let (mut head, mut earlier) = (function, 0);
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
            earlier += 1;
        }
        let declared = match head.node() {
            ExprNode::Const { name, .. } => self
                .txn
                .env
                .find(name)
                .map(|info| &info.constant_val().type_),
            ExprNode::FVar { id } => self.txn.lctx.find(id).map(|local| &local.type_),
            _ => None,
        };
        let mut type_ = declared;
        for _ in 0..earlier {
            type_ = match type_.map(Expr::node) {
                Some(ExprNode::ForallE { body, .. }) => Some(body),
                _ => None,
            };
        }
        match type_.map(Expr::node) {
            Some(ExprNode::ForallE { body, .. }) => body.has_loose_bvar(0),
            _ => true,
        }
    }

    /// Whether `term` is an instance of the ground `occurrence` for `rw`: an exact copy,
    /// or, both free of holes, equal at reducible transparency with the pin's offset
    /// constraints, assigning nothing.
    fn rewrite_instance(
        &mut self,
        term: &Expr,
        occurrence: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.rewrite_same(term, occurrence)? {
            return Ok(true);
        }
        if [term, occurrence]
            .iter()
            .any(|e| e.has_expr_mvar() || e.has_level_mvar())
        {
            return Ok(false);
        }
        let mut budget = UnificationBudget::new(self.kernel);
        budget.offset_constraints = true;
        budget.max_assignments = 0;
        self.proof_types_match_with_budget(term, occurrence, budget)
    }

    /// Whether every expression metavariable of `expr` is one `target` already has.
    /// Mirrors [`Self::rewrite_levels_known`]: a rewrite rule may not leave fresh
    /// unresolved holes of its own, but may preserve outer holes already in `target`
    /// (such as `{_ : Decidable p}` in `get_dite (p := p) ... (by simpa using h)`).
    pub(super) fn rewrite_mvars_known(
        &mut self,
        expr: &Expr,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if !expr.has_expr_mvar() {
            return Ok(true);
        }
        let target = self.instantiate(target)?;
        let known = self.txn.mvars.collect_mvars(&target);
        Ok(self.txn.mvars.collect_mvars(expr).is_subset(&known))
    }

    /// Whether every universe metavariable of `pattern` is one `target` already has. A
    /// declaration whose universe is still being inferred (an auto-bound `A` of `Type _`)
    /// elaborates its tactic blocks over its own universe metavariables, as the pin's does, and
    /// generalizes them when it is finished; a rewrite may carry those. A metavariable a rule
    /// introduced and the match left open is a universe nothing determined.
    pub(super) fn rewrite_levels_known(
        &mut self,
        pattern: &Expr,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if !pattern.has_level_mvar() {
            return Ok(true);
        }
        let target = self.instantiate(target)?;
        Ok(level_mvars(pattern).is_subset(&level_mvars(&target)))
    }

    /// Allocation-memoized replacement of exact elaborated occurrences. The
    /// rule has no loose bvars, so no binder-dependent lift of it is required.
    pub(super) fn is_simp_single_pass_frozen(
        &mut self,
        term: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let frozen = self.simp_single_pass_frozen.clone();
        for entry in &frozen {
            if self.rewrite_same(term, entry)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(in crate::source) fn motive_well_typed(
        &mut self,
        motive: &Expr,
        expected_type: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut trial = self.rewrite_trial();
        let hole = trial.hole(expected_type.clone())?;
        let result = trial
            .txn
            .unify(&hole, motive, UnificationBudget::new(trial.kernel));
        self.charge_rewrite_trial(&trial);
        Ok(result.is_ok())
    }

    pub(super) fn select_simp_template(
        &mut self,
        target: &Expr,
        pattern: &Expr,
        marker: &FVarId,
        alpha: &Expr,
        result_type: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let (template, matched, _) =
            self.select_simp_template_with_cast(target, pattern, marker, alpha, result_type, None)?;
        Ok((template, matched))
    }

    pub(in crate::source::tactics::rewrite) fn select_simp_template_with_cast(
        &mut self,
        target: &Expr,
        pattern: &Expr,
        marker: &FVarId,
        alpha: &Expr,
        result_type: &Expr,
        cast_ctx: Option<SimpCastContext<'_>>,
    ) -> Result<(Expr, bool, bool), NatDefinitionElabError> {
        let replacement = Expr::fvar(marker.clone());
        let (
            template,
            matched,
            skipped_non_visitable,
            skipped_frozen,
            needs_motive_check,
            used_witness,
        ) = self.rewrite_simp_template(target, pattern, marker, &replacement, cast_ctx)?;
        let plain_motive_ok =
            |this: &mut Self, candidate: &Expr| -> Result<bool, NatDefinitionElabError> {
                let abstracted = candidate
                    .abstract_fvar(marker, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                let motive = Expr::lam(
                    Name::from_components(["_a"]),
                    alpha.clone(),
                    abstracted,
                    BinderInfo::Default,
                );
                let expected_motive = Expr::forall_e(
                    Name::anonymous(),
                    alpha.clone(),
                    result_type.clone(),
                    BinderInfo::Default,
                );
                this.motive_well_typed(&motive, &expected_motive)
            };
        if matched && (skipped_non_visitable || needs_motive_check || used_witness) {
            let well_typed = if used_witness {
                let cast = cast_ctx.expect("used_witness requires cast_ctx");
                let eq_domain = equality::equation(
                    cast.u.clone(),
                    alpha.clone(),
                    cast.start.clone(),
                    Expr::fvar(marker.clone()),
                );
                let body_abs = template
                    .abstract_fvar(cast.witness, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                let inner = Expr::lam(
                    Name::from_components(["_h"]),
                    eq_domain.clone(),
                    body_abs,
                    BinderInfo::Default,
                )
                .abstract_fvar(marker, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
                let motive = Expr::lam(
                    Name::from_components(["_a"]),
                    alpha.clone(),
                    inner,
                    BinderInfo::Default,
                );
                let eq_domain_abs = eq_domain
                    .abstract_fvar(marker, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                let expected_motive = Expr::forall_e(
                    Name::from_components(["_a"]),
                    alpha.clone(),
                    Expr::forall_e(
                        Name::from_components(["_h"]),
                        eq_domain_abs,
                        result_type.clone(),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                );
                self.motive_well_typed(&motive, &expected_motive)?
            } else {
                plain_motive_ok(self, &template)?
            };
            if well_typed {
                return Ok((template, true, used_witness));
            }
            if skipped_frozen {
                // Never unfreeze a `simp +singlePass` subtree via fallback.
                return Ok((target.clone(), false, false));
            }
            let (fallback, fallback_matched) =
                self.rewrite_template(target, pattern, &replacement)?;
            if fallback_matched && plain_motive_ok(self, &fallback)? {
                Ok((fallback, true, false))
            } else {
                Ok((target.clone(), false, false))
            }
        } else if matched {
            Ok((template, true, false))
        } else if skipped_frozen {
            Ok((target.clone(), false, false))
        } else {
            let (fallback, fallback_matched) =
                self.rewrite_template(target, pattern, &replacement)?;
            if fallback_matched && plain_motive_ok(self, &fallback)? {
                Ok((fallback, true, false))
            } else {
                Ok((target.clone(), false, false))
            }
        }
    }

    /// Replace matching subterms ONLY inside `simp`-visitable congruence positions
    /// (skipping `Fixed`/`Cast`/`SubsingletonInst` application arguments, lambda
    /// binder domains, dependent `ForallE` domains, `LetE` type annotations, and
    /// `simp +singlePass` frozen subtrees). When an earlier visited argument
    /// changes and a later `Kind::Cast` proof argument depends on it (such as
    /// `Option.get o h` or `Array.getElem xs i h`), casts the proof argument
    /// along `Eq.rec` when `cast_ctx` is provided. Returns
    /// `(rebuilt, matched, skipped_non_visitable, skipped_frozen, needs_motive_check, used_witness)`
    /// so callers K1-validate dependent motives without ever unfreezing a
    /// `simp +singlePass` subtree or emitting an ill-typed motive to the kernel.
    #[allow(clippy::type_complexity)]
    pub(super) fn rewrite_simp_template(
        &mut self,
        target: &Expr,
        pattern: &Expr,
        marker: &FVarId,
        replacement: &Expr,
        cast_ctx: Option<SimpCastContext<'_>>,
    ) -> Result<(Expr, bool, bool, bool, bool, bool), NatDefinitionElabError> {
        fn contains_pattern(
            ctx: &mut Context,
            root: &Expr,
            pattern: &Expr,
        ) -> Result<bool, NatDefinitionElabError> {
            let mut seen = HashSet::new();
            let mut stack = vec![root];
            while let Some(node) = stack.pop() {
                if !seen.insert(node.allocation_identity()) {
                    continue;
                }
                ctx.tick()?;
                if ctx.rewrite_same(node, pattern)? {
                    return Ok(true);
                }
                for child in children(node).into_iter().flatten() {
                    stack.push(child);
                }
            }
            Ok(false)
        }

        enum Step<'e> {
            Enter(&'e Expr),
            ExitApp {
                term: &'e Expr,
                head: &'e Expr,
                args: Vec<&'e Expr>,
                visit: Vec<bool>,
            },
            ExitOther(&'e Expr),
            ExitLet {
                term: &'e Expr,
                keep_value: bool,
            },
        }

        let mut done: HashMap<usize, (Expr, bool)> = HashMap::new();
        let mut skipped_match = false;
        let mut skipped_frozen = false;
        let mut needs_motive_check = false;
        let mut used_witness = false;
        let mut work = vec![Step::Enter(target)];
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(term) => {
                    let key = term.allocation_identity();
                    if done.contains_key(&key) {
                        continue;
                    }
                    self.tick()?;
                    if self.simp_single_pass && self.is_simp_single_pass_frozen(term)? {
                        if !skipped_frozen && contains_pattern(self, term, pattern)? {
                            skipped_frozen = true;
                        }
                        done.insert(key, (term.clone(), false));
                        continue;
                    }
                    if !term.has_loose_bvars() && self.rewrite_same(term, pattern)? {
                        done.insert(key, (replacement.clone(), true));
                        continue;
                    }
                    match term.node() {
                        ExprNode::App { .. } => {
                            let mut head = term;
                            let mut args = Vec::new();
                            while let ExprNode::App { f, a } = head.node() {
                                args.push(a);
                                head = f;
                            }
                            args.reverse();
                            let visit = self
                                .simp_application_argument_kinds(head, &args)
                                .unwrap_or_else(|| vec![true; args.len()]);
                            let proof_args = self.simp_application_proof_args(head, args.len());
                            let mut enter_nodes = vec![head];
                            for (arg_idx, (arg, &vis)) in args.iter().zip(&visit).enumerate() {
                                if vis {
                                    enter_nodes.push(arg);
                                } else if !skipped_match
                                    && !proof_args.as_ref().is_some_and(|p| p[arg_idx])
                                    && contains_pattern(self, arg, pattern)?
                                {
                                    skipped_match = true;
                                }
                            }
                            work.push(Step::ExitApp {
                                term,
                                head,
                                args,
                                visit,
                            });
                            for node in enter_nodes.into_iter().rev() {
                                work.push(Step::Enter(node));
                            }
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        } => {
                            if !skipped_match && contains_pattern(self, binder_type, pattern)? {
                                skipped_match = true;
                            }
                            work.push(Step::ExitOther(term));
                            work.push(Step::Enter(body));
                        }
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            let dep = body.has_loose_bvar(0);
                            if dep
                                && !skipped_match
                                && contains_pattern(self, binder_type, pattern)?
                            {
                                skipped_match = true;
                            }
                            work.push(Step::ExitOther(term));
                            work.push(Step::Enter(body));
                            if !dep {
                                work.push(Step::Enter(binder_type));
                            }
                        }
                        ExprNode::LetE {
                            type_,
                            value,
                            body,
                            non_dep,
                            ..
                        } => {
                            if !skipped_match && contains_pattern(self, type_, pattern)? {
                                skipped_match = true;
                            }
                            let keep_value = *non_dep
                                && !type_.has_loose_bvars()
                                && self.simp_known_proposition(type_)?;
                            work.push(Step::ExitLet { term, keep_value });
                            work.push(Step::Enter(body));
                            if !keep_value {
                                work.push(Step::Enter(value));
                            }
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            work.push(Step::ExitOther(term));
                            work.push(Step::Enter(expr));
                        }
                        _ => {
                            done.insert(key, (term.clone(), false));
                        }
                    }
                }
                Step::ExitApp {
                    term,
                    head,
                    args,
                    visit,
                } => {
                    let key = term.allocation_identity();
                    let (new_head, head_changed) = done[&head.allocation_identity()].clone();
                    let mut arg_changed: Vec<bool> = args
                        .iter()
                        .zip(&visit)
                        .map(|(arg, &vis)| vis && done[&arg.allocation_identity()].1)
                        .collect();
                    let any_arg_changed = arg_changed.iter().any(|&c| c);
                    if !head_changed && !any_arg_changed {
                        done.insert(key, (term.clone(), false));
                    } else {
                        if head_changed && visit.iter().any(|&vis| !vis) {
                            needs_motive_check = true;
                        }
                        let first_changed = arg_changed.iter().position(|&c| c);
                        let has_later_non_visitable = first_changed
                            .is_some_and(|first| visit.iter().skip(first + 1).any(|&vis| !vis));
                        let details = if has_later_non_visitable && !head_changed {
                            self.simp_application_argument_details(head, &args)?
                        } else {
                            None
                        };
                        let eq_rec_name = Name::from_components(["Eq", "rec"]);
                        let has_eq_rec = cast_ctx.is_some() && self.txn.env.contains(&eq_rec_name);
                        let mut new_args: Vec<Expr> = Vec::with_capacity(args.len());
                        for (j, (arg, &vis)) in args.iter().zip(&visit).enumerate() {
                            let next_arg = if vis {
                                done[&arg.allocation_identity()].0.clone()
                            } else if let Some(ref info) = details
                                && j < info.kinds.len()
                                && info.deps[j].iter().any(|&i| arg_changed[i])
                            {
                                needs_motive_check = true;
                                if info.kinds[j] == simplify::SimpArgKind::Cast
                                    && has_eq_rec
                                    && let Some(cast) = cast_ctx
                                    && !cast.alpha.has_loose_bvars()
                                    && !cast.start.has_loose_bvars()
                                    && let Ok(expected_prop) =
                                        info.binder_types[j].subst_loose(0, &new_args)
                                    && let Ok(lifted) = expected_prop.lift_loose(0, 2)
                                    && let Ok(body) = lifted
                                        .abstract_fvar(cast.witness, 0)
                                        .and_then(|expr| expr.abstract_fvar(marker, 1))
                                {
                                    let eq_domain_bvar = equality::equation(
                                        cast.u.clone(),
                                        cast.alpha.clone(),
                                        cast.start.clone(),
                                        Expr::bvar(0).expect("zero bvar"),
                                    );
                                    let cast_motive = Expr::lam(
                                        Name::from_components(["_x"]),
                                        cast.alpha.clone(),
                                        Expr::lam(
                                            Name::from_components(["_h"]),
                                            eq_domain_bvar,
                                            body,
                                            BinderInfo::Default,
                                        ),
                                        BinderInfo::Default,
                                    );
                                    used_witness = true;
                                    arg_changed[j] = true;
                                    app(
                                        Expr::const_(
                                            eq_rec_name.clone(),
                                            vec![Level::zero(), cast.u.clone()],
                                        ),
                                        [
                                            cast.alpha.clone(),
                                            cast.start.clone(),
                                            cast_motive,
                                            (*arg).clone(),
                                            Expr::fvar(marker.clone()),
                                            Expr::fvar(cast.witness.clone()),
                                        ],
                                    )
                                } else {
                                    (*arg).clone()
                                }
                            } else {
                                (*arg).clone()
                            };
                            new_args.push(next_arg);
                        }
                        let mut acc = new_head;
                        for next_arg in new_args {
                            acc = Expr::app(acc, next_arg);
                        }
                        done.insert(key, (acc, true));
                    }
                }
                Step::ExitLet { term, keep_value } => {
                    let key = term.allocation_identity();
                    let ExprNode::LetE {
                        decl_name,
                        type_,
                        value,
                        body,
                        non_dep,
                    } = term.node()
                    else {
                        unreachable!("ExitLet only wraps LetE");
                    };
                    let (new_val, val_changed) = if keep_value {
                        (value.clone(), false)
                    } else {
                        done[&value.allocation_identity()].clone()
                    };
                    let (new_body, body_changed) = done[&body.allocation_identity()].clone();
                    let result = if val_changed || body_changed {
                        (
                            Expr::let_e(
                                decl_name.clone(),
                                type_.clone(),
                                new_val,
                                new_body,
                                *non_dep,
                            ),
                            true,
                        )
                    } else {
                        (term.clone(), false)
                    };
                    done.insert(key, result);
                }
                Step::ExitOther(term) => {
                    let key = term.allocation_identity();
                    let result = match term.node() {
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let (new_body, changed) = done[&body.allocation_identity()].clone();
                            if changed {
                                (
                                    Expr::lam(
                                        binder_name.clone(),
                                        binder_type.clone(),
                                        new_body,
                                        *binder_info,
                                    ),
                                    true,
                                )
                            } else {
                                (term.clone(), false)
                            }
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let dep = body.has_loose_bvar(0);
                            let (new_dom, dom_changed) = if dep {
                                (binder_type.clone(), false)
                            } else {
                                done[&binder_type.allocation_identity()].clone()
                            };
                            let (new_body, body_changed) =
                                done[&body.allocation_identity()].clone();
                            if dom_changed || body_changed {
                                (
                                    Expr::forall_e(
                                        binder_name.clone(),
                                        new_dom,
                                        new_body,
                                        *binder_info,
                                    ),
                                    true,
                                )
                            } else {
                                (term.clone(), false)
                            }
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            let (new_val, val_changed) = done[&value.allocation_identity()].clone();
                            let (new_body, body_changed) =
                                done[&body.allocation_identity()].clone();
                            if val_changed || body_changed {
                                (
                                    Expr::let_e(
                                        decl_name.clone(),
                                        type_.clone(),
                                        new_val,
                                        new_body,
                                        *non_dep,
                                    ),
                                    true,
                                )
                            } else {
                                (term.clone(), false)
                            }
                        }
                        ExprNode::MData { data, expr } => {
                            let (new_expr, changed) = done[&expr.allocation_identity()].clone();
                            if changed {
                                (Expr::mdata(data.clone(), new_expr), true)
                            } else {
                                (term.clone(), false)
                            }
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            let (new_expr, changed) = done[&expr.allocation_identity()].clone();
                            if changed {
                                (Expr::proj(struct_name.clone(), *idx, new_expr), true)
                            } else {
                                (term.clone(), false)
                            }
                        }
                        _ => (term.clone(), false),
                    };
                    done.insert(key, result);
                }
            }
        }
        let (rebuilt, matched) = done
            .remove(&target.allocation_identity())
            .expect("rewrite_simp_template finishes root");
        Ok((
            rebuilt,
            matched,
            skipped_match,
            skipped_frozen,
            needs_motive_check,
            used_witness,
        ))
    }

    pub(super) fn rewrite_template(
        &mut self,
        target: &Expr,
        pattern: &Expr,
        replacement: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        self.transform_subterms(target, |context, term| {
            Ok(context
                .rewrite_same(term, pattern)?
                .then(|| replacement.clone()))
        })
    }

    /// Key-matched definitional abstraction (`Lean.Meta.kabstract`, vendored
    /// `Lean/Meta/KAbstract.lean`): match closed subterms sharing `pattern`'s
    /// head index and argument count up to `isDefEq` (ignoring `MData` wrappers
    /// such as `@&` `borrowed` parameter annotations). Fast syntactic equality
    /// runs first, and outer metavariables are never mutated.
    pub(super) fn kabstract_template(
        &mut self,
        target: &Expr,
        pattern: &Expr,
        replacement: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        if pattern.has_loose_bvars() {
            return self.rewrite_template(target, pattern, replacement);
        }
        let pattern_key = kabstract_head_key(pattern);
        let pattern_closed = !pattern.has_expr_mvar() && !pattern.has_level_mvar();
        self.transform_subterms(target, |context, term| {
            if term.has_loose_bvars() {
                return Ok(None);
            }
            if context.rewrite_same(term, pattern)? {
                return Ok(Some(replacement.clone()));
            }
            if kabstract_head_key(term) != pattern_key {
                return Ok(None);
            }
            if context.rewrite_same_ignoring_mdata(term, pattern)? {
                return Ok(Some(replacement.clone()));
            }
            if !pattern_closed || term.has_expr_mvar() || term.has_level_mvar() {
                return Ok(None);
            }
            let mut trial = context.rewrite_trial();
            let mut budget = UnificationBudget::new(trial.kernel);
            budget.transparency = UnificationTransparency::Default;
            let matched = trial.proof_types_match_with_budget(term, pattern, budget);
            context.charge_rewrite_trial(&trial);
            match matched {
                Ok(true) => Ok(Some(replacement.clone())),
                Ok(false) => Ok(None),
                Err(problem) if super::super::instances::nonmatch(&problem) => Ok(None),
                Err(problem) => Err(problem),
            }
        })
    }

    /// Like [`Self::rewrite_same`], but strips `MData` wrappers on either side
    /// so `@&` (`borrowed`) and other metadata annotations do not split matches.
    fn rewrite_same_ignoring_mdata(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        fn strip(mut e: &Expr) -> &Expr {
            while let ExprNode::MData { expr, .. } = e.node() {
                e = expr;
            }
            e
        }
        let mut work = vec![(strip(left), strip(right))];
        let mut seen = HashSet::new();
        while let Some((a, b)) = work.pop() {
            let a = strip(a);
            let b = strip(b);
            if !seen.insert((a.allocation_identity(), b.allocation_identity())) {
                continue;
            }
            self.tick()?;
            if a.allocation_identity() == b.allocation_identity() {
                continue;
            }
            match (a.node(), b.node()) {
                (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) if a == b => {}
                (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
                (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) if a == b => {}
                (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
                (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                    if !self.rewrite_levels_same(a, b)? {
                        return Ok(false);
                    }
                }
                (
                    ExprNode::Const { name: a, levels: x },
                    ExprNode::Const { name: b, levels: y },
                ) if a == b && x.len() == y.len() => {
                    for (a, b) in x.iter().zip(y) {
                        if !self.rewrite_levels_same(a, b)? {
                            return Ok(false);
                        }
                    }
                }
                (ExprNode::App { f: a, a: b }, ExprNode::App { f: c, a: d }) => {
                    work.push((a, c));
                    work.push((b, d));
                }
                (
                    ExprNode::Lam {
                        binder_type: a,
                        body: b,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: c,
                        body: d,
                        ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        binder_type: a,
                        body: b,
                        ..
                    },
                    ExprNode::ForallE {
                        binder_type: c,
                        body: d,
                        ..
                    },
                ) => {
                    work.push((a, c));
                    work.push((b, d));
                }
                (
                    ExprNode::LetE {
                        type_: a,
                        value: b,
                        body: c,
                        ..
                    },
                    ExprNode::LetE {
                        type_: d,
                        value: e,
                        body: f,
                        ..
                    },
                ) => {
                    work.push((a, d));
                    work.push((b, e));
                    work.push((c, f));
                }
                (
                    ExprNode::Proj {
                        struct_name: a,
                        idx: i,
                        expr: x,
                    },
                    ExprNode::Proj {
                        struct_name: b,
                        idx: j,
                        expr: y,
                    },
                ) if a == b && i == j => work.push((x, y)),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Replace matching subterms outside-in, without revisiting a replacement.
    /// The rule must be independent of binder depth. Unchanged subgraphs are shared.
    pub(in crate::source) fn transform_subterms(
        &mut self,
        target: &Expr,
        mut replace: impl FnMut(&mut Self, &Expr) -> Result<Option<Expr>, NatDefinitionElabError>,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let mut done = HashMap::<usize, (Expr, bool)>::new();
        let mut work = vec![(target, false)];
        while let Some((term, exit)) = work.pop() {
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            self.tick()?;
            if !exit {
                if let Some(value) = replace(self, term)? {
                    done.insert(key, (value, true));
                    continue;
                }
                work.push((term, true));
                work.extend(
                    children(term)
                        .into_iter()
                        .flatten()
                        .map(|child| (child, false)),
                );
                continue;
            }
            let child = |e: &Expr| {
                done.get(&e.allocation_identity())
                    .expect("postorder child")
                    .0
                    .clone()
            };
            let changed = children(term)
                .into_iter()
                .flatten()
                .any(|e| done[&e.allocation_identity()].1);
            let value = if !changed {
                term.clone()
            } else {
                rebuild(term, child)
            };
            done.insert(key, (value, changed));
        }
        Ok(done
            .remove(&target.allocation_identity())
            .expect("finished rewrite root"))
    }

    /// A sufficient syntactic match, with pair memoization and metered visits;
    /// no recursive Expr equality over an exponentially shared input graph.
    pub(super) fn rewrite_same(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.rewrite_same_core(left, right, false)
    }

    pub(super) fn rewrite_same_up_to_ascriptions(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.rewrite_same_core(left, right, true)
    }

    fn rewrite_same_core(
        &mut self,
        left: &Expr,
        right: &Expr,
        strip_ascriptions: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        fn peel(mut expr: &Expr, strip: bool) -> &Expr {
            if strip {
                while let ExprNode::LetE {
                    decl_name,
                    value,
                    body,
                    non_dep: false,
                    ..
                } = expr.node()
                    && decl_name.is_anonymous()
                    && matches!(body.node(), ExprNode::BVar { idx: 0 })
                {
                    expr = value;
                }
            }
            expr
        }
        self.tick()?;
        let left = peel(left, strip_ascriptions);
        let right = peel(right, strip_ascriptions);
        if left.allocation_identity() == right.allocation_identity() {
            return Ok(true);
        }
        if !strip_ascriptions && left.hash() != right.hash() {
            return Ok(false);
        }
        let mut work = vec![(left, right)];
        let mut seen = HashSet::new();
        while let Some((a, b)) = work.pop() {
            let a = peel(a, strip_ascriptions);
            let b = peel(b, strip_ascriptions);
            if a.allocation_identity() == b.allocation_identity() {
                continue;
            }
            if !seen.insert((a.allocation_identity(), b.allocation_identity())) {
                continue;
            }
            self.tick()?;
            if !strip_ascriptions && a.hash() != b.hash() {
                return Ok(false);
            }
            match (a.node(), b.node()) {
                (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) if a == b => {}
                (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
                (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) if a == b => {}
                (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
                (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                    if !self.rewrite_levels_same(a, b)? {
                        return Ok(false);
                    }
                }
                (
                    ExprNode::Const { name: a, levels: x },
                    ExprNode::Const { name: b, levels: y },
                ) if a == b && x.len() == y.len() => {
                    for (a, b) in x.iter().zip(y) {
                        if !self.rewrite_levels_same(a, b)? {
                            return Ok(false);
                        }
                    }
                }
                (ExprNode::App { f: a, a: b }, ExprNode::App { f: c, a: d }) => {
                    work.push((a, c));
                    work.push((b, d));
                }
                (
                    ExprNode::Lam {
                        binder_type: a,
                        body: b,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: c,
                        body: d,
                        ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        binder_type: a,
                        body: b,
                        ..
                    },
                    ExprNode::ForallE {
                        binder_type: c,
                        body: d,
                        ..
                    },
                ) => {
                    work.push((a, c));
                    work.push((b, d));
                }
                (
                    ExprNode::LetE {
                        type_: a,
                        value: b,
                        body: c,
                        ..
                    },
                    ExprNode::LetE {
                        type_: d,
                        value: e,
                        body: f,
                        ..
                    },
                ) => {
                    work.push((a, d));
                    work.push((b, e));
                    work.push((c, f));
                }
                (ExprNode::MData { data: a, expr: x }, ExprNode::MData { data: b, expr: y })
                    if a == b =>
                {
                    work.push((x, y))
                }
                (
                    ExprNode::Proj {
                        struct_name: a,
                        idx: i,
                        expr: x,
                    },
                    ExprNode::Proj {
                        struct_name: b,
                        idx: j,
                        expr: y,
                    },
                ) if a == b && i == j => work.push((x, y)),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
    fn rewrite_levels_same(
        &mut self,
        left: &Level,
        right: &Level,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut work = vec![(left, right)];
        let mut seen = HashSet::new();
        while let Some((a, b)) = work.pop() {
            if !seen.insert((std::ptr::from_ref(a), std::ptr::from_ref(b))) {
                continue;
            }
            self.tick()?;
            match (a.view(), b.view()) {
                (LevelView::Zero, LevelView::Zero) => {}
                (LevelView::Param(a), LevelView::Param(b)) if a == b => {}
                (LevelView::MVar(a), LevelView::MVar(b)) if a == b => {}
                (LevelView::Succ(a), LevelView::Succ(b)) => work.push((a, b)),
                (LevelView::Max(a, b), LevelView::Max(c, d))
                | (LevelView::IMax(a, b), LevelView::IMax(c, d)) => {
                    work.push((a, c));
                    work.push((b, d));
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}
fn app<const N: usize>(head: Expr, args: [Expr; N]) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn rewrite_config_unsupported() -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax {
        expected: "default rewrite configuration",
    }
}

fn unwrap_config_parens(mut syntax: &Syntax) -> &Syntax {
    for _ in 0..32 {
        let Syntax::Node { kind, args, .. } = syntax else {
            break;
        };
        if kind != &parser_kind(&["Term", "paren"]) {
            break;
        }
        let [
            Syntax::Atom { val: open, .. },
            Syntax::Node {
                kind: inner_kind,
                args: inner,
                ..
            },
            Syntax::Atom { val: close, .. },
        ] = args.as_slice()
        else {
            break;
        };
        if open != "(" || close != ")" || inner_kind != &Name::str(Name::anonymous(), "null") {
            break;
        }
        let [only] = inner.as_slice() else {
            break;
        };
        syntax = only;
    }
    syntax
}

fn dot_or_qualified_ident(syntax: &Syntax, short: &str, qualified: &[&[&str]]) -> bool {
    match unwrap_config_parens(syntax) {
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "dotIdent"]) => {
            matches!(
                args.as_slice(),
                [Syntax::Atom { val: dot, .. }, Syntax::Ident { val, .. }]
                    if dot == "." && val == &Name::from_components([short])
            )
        }
        Syntax::Ident { val, .. } => qualified
            .iter()
            .any(|path| val == &Name::from_components(path.iter().copied())),
        _ => false,
    }
}

fn parse_nat_atom(syntax: &Syntax) -> Option<usize> {
    let Syntax::Node { kind, args, .. } = unwrap_config_parens(syntax) else {
        return None;
    };
    if kind != &Name::from_components(["num"]) {
        return None;
    }
    let [Syntax::Atom { val, .. }] = args.as_slice() else {
        return None;
    };
    if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    val.parse::<usize>().ok()
}

fn is_list_nil_syntax(syntax: &Syntax) -> bool {
    let syntax = unwrap_config_parens(syntax);
    if dot_or_qualified_ident(
        syntax,
        "nil",
        &[&["List", "nil"], &["_root_", "List", "nil"]],
    ) {
        return true;
    }
    // `collections.rs` expands `[]` into `@_root_.List.nil _`.
    let Syntax::Node { kind, args, .. } = syntax else {
        return false;
    };
    if kind != &parser_kind(&["Term", "app"]) {
        return false;
    }
    let [
        Syntax::Node {
            kind: explicit_kind,
            args: explicit_args,
            ..
        },
        Syntax::Node {
            kind: args_kind,
            args: app_args,
            ..
        },
    ] = args.as_slice()
    else {
        return false;
    };
    if explicit_kind != &parser_kind(&["Term", "explicit"])
        || args_kind != &Name::str(Name::anonymous(), "null")
        || app_args.len() != 1
    {
        return false;
    }
    matches!(
        explicit_args.as_slice(),
        [Syntax::Atom { val: at, .. }, head]
            if at == "@"
                && dot_or_qualified_ident(
                    head,
                    "nil",
                    &[&["List", "nil"], &["_root_", "List", "nil"]],
                )
    )
}

fn parse_nat_list_literal(syntax: &Syntax) -> Option<Vec<usize>> {
    let mut indices = Vec::new();
    let mut current = syntax;
    for _ in 0..4096 {
        let node = unwrap_config_parens(current);
        if is_list_nil_syntax(node) {
            return Some(indices);
        }
        let Syntax::Node { kind, args, .. } = node else {
            return None;
        };
        if kind == &Name::from_components(["term[_]"]) {
            let [
                Syntax::Atom { val: open, .. },
                Syntax::Node {
                    kind: seq_kind,
                    args: elements,
                    ..
                },
                Syntax::Atom { val: close, .. },
            ] = args.as_slice()
            else {
                return None;
            };
            if open != "[" || close != "]" || seq_kind != &Name::str(Name::anonymous(), "null") {
                return None;
            }
            for (index, element) in elements.iter().enumerate() {
                if index % 2 == 1 {
                    if !matches!(element, Syntax::Atom { val, .. } if val == ",") {
                        return None;
                    }
                    continue;
                }
                indices.push(parse_nat_atom(element)?);
            }
            return Some(indices);
        }
        // `collections.rs` expands `[a, b]` and `a :: b` into `_root_.List.cons a b`.
        if kind == &parser_kind(&["Term", "app"]) {
            let [
                head,
                Syntax::Node {
                    kind: args_kind,
                    args: app_args,
                    ..
                },
            ] = args.as_slice()
            else {
                return None;
            };
            if args_kind != &Name::str(Name::anonymous(), "null") {
                return None;
            }
            let [elem, tail] = app_args.as_slice() else {
                return None;
            };
            if !dot_or_qualified_ident(
                head,
                "cons",
                &[&["List", "cons"], &["_root_", "List", "cons"]],
            ) {
                return None;
            }
            indices.push(parse_nat_atom(elem)?);
            current = tail;
            continue;
        }
        return None;
    }
    None
}

fn parse_rewrite_occurrences(syntax: &Syntax) -> Option<RewriteOccs> {
    let syntax = unwrap_config_parens(syntax);
    if dot_or_qualified_ident(
        syntax,
        "all",
        &[
            &["Occurrences", "all"],
            &["Lean", "Meta", "Occurrences", "all"],
        ],
    ) {
        return Some(RewriteOccs::All);
    }
    if let Some(indices) = parse_nat_list_literal(syntax) {
        return Some(RewriteOccs::Pos(indices));
    }
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if kind != &parser_kind(&["Term", "app"]) {
        return None;
    }
    let [
        head,
        Syntax::Node {
            kind: args_kind,
            args: app_args,
            ..
        },
    ] = args.as_slice()
    else {
        return None;
    };
    if args_kind != &Name::str(Name::anonymous(), "null") {
        return None;
    }
    let [list_arg] = app_args.as_slice() else {
        return None;
    };
    if dot_or_qualified_ident(
        head,
        "pos",
        &[
            &["Occurrences", "pos"],
            &["Lean", "Meta", "Occurrences", "pos"],
        ],
    ) {
        return parse_nat_list_literal(list_arg).map(RewriteOccs::Pos);
    }
    if dot_or_qualified_ident(
        head,
        "neg",
        &[
            &["Occurrences", "neg"],
            &["Lean", "Meta", "Occurrences", "neg"],
        ],
    ) {
        return parse_nat_list_literal(list_arg).map(RewriteOccs::Neg);
    }
    None
}

fn rewrite_config_struct_fields(value: &Syntax) -> Option<Vec<(&Name, &Syntax)>> {
    fn null(syntax: &Syntax) -> Option<&[Syntax]> {
        match syntax {
            Syntax::Node { kind, args, .. } if kind == &Name::str(Name::anonymous(), "null") => {
                Some(args.as_slice())
            }
            _ => None,
        }
    }
    fn node<'a>(syntax: &'a Syntax, path: &[&str], arity: usize) -> Option<&'a [Syntax]> {
        match syntax {
            Syntax::Node { kind, args, .. }
                if kind == &parser_kind(path) && args.len() == arity =>
            {
                Some(args.as_slice())
            }
            _ => None,
        }
    }
    let atom =
        |syntax: &Syntax, text: &str| matches!(syntax, Syntax::Atom { val, .. } if val == text);
    let parts = node(unwrap_config_parens(value), &["Term", "structInst"], 6)?;
    if !atom(&parts[0], "{")
        || !null(&parts[1])?.is_empty()
        || !null(&parts[4])?.is_empty()
        || !atom(&parts[5], "}")
    {
        return None;
    }
    let ellipsis = node(&parts[3], &["Term", "optEllipsis"], 1)?;
    if !null(&ellipsis[0])?.is_empty() {
        return None;
    }
    let fields = node(&parts[2], &["Term", "structInstFields"], 1)?;
    let mut result = Vec::new();
    for field in null(&fields[0])? {
        if atom(field, ",") || null(field).is_some_and(|args| args.is_empty()) {
            continue;
        }
        let field = node(field, &["Term", "structInstField"], 2)?;
        let lval = node(&field[0], &["Term", "structInstLVal"], 2)?;
        let Syntax::Ident { val: name, .. } = &lval[0] else {
            return None;
        };
        if !null(&lval[1])?.is_empty() {
            return None;
        }
        let [binders, ascription, definition] = null(&field[1])? else {
            return None;
        };
        if !null(binders)?.is_empty() || !null(ascription)?.is_empty() {
            return None;
        }
        let definition = node(definition, &["Term", "structInstFieldDef"], 3)?;
        if !atom(&definition[0], ":=") || !null(&definition[1])?.is_empty() {
            return None;
        }
        result.push((name, &definition[2]));
    }
    Some(result)
}

fn apply_rewrite_config_field(
    occs: &mut RewriteOccs,
    field: &Name,
    value: &Syntax,
) -> Result<(), NatDefinitionElabError> {
    if field == &Name::from_components(["occs"]) {
        *occs = parse_rewrite_occurrences(value).ok_or_else(rewrite_config_unsupported)?;
        return Ok(());
    }
    if field == &Name::from_components(["offsetCnstrs"]) {
        return match unwrap_config_parens(value) {
            Syntax::Ident { val, .. }
                if val == &Name::from_components(["true"])
                    || val == &Name::from_components(["Bool", "true"]) =>
            {
                Ok(())
            }
            _ => Err(rewrite_config_unsupported()),
        };
    }
    if field == &Name::from_components(["transparency"]) {
        return if dot_or_qualified_ident(
            value,
            "reducible",
            &[
                &["TransparencyMode", "reducible"],
                &["Lean", "Meta", "TransparencyMode", "reducible"],
            ],
        ) {
            Ok(())
        } else {
            Err(rewrite_config_unsupported())
        };
    }
    if field == &Name::from_components(["newGoals"]) {
        return if dot_or_qualified_ident(
            value,
            "nonDependentFirst",
            &[
                &["NewGoals", "nonDependentFirst"],
                &["ApplyNewGoals", "nonDependentFirst"],
                &["Rewrite", "NewGoals", "nonDependentFirst"],
                &["Lean", "Meta", "ApplyNewGoals", "nonDependentFirst"],
                &["Lean", "Meta", "Rewrite", "NewGoals", "nonDependentFirst"],
            ],
        ) {
            Ok(())
        } else {
            Err(rewrite_config_unsupported())
        };
    }
    Err(rewrite_config_unsupported())
}

/// Rebuild `term` from its direct children yielded in left-to-right `children(term)` order.
pub(super) fn rebuild_from_children(term: &Expr, kids: &mut impl Iterator<Item = Expr>) -> Expr {
    match term.node() {
        ExprNode::App { .. } => {
            let f = kids.next().expect("app function");
            let a = kids.next().expect("app argument");
            Expr::app(f, a)
        }
        ExprNode::Lam {
            binder_name,
            binder_info,
            ..
        } => {
            let binder_type = kids.next().expect("lambda domain");
            let body = kids.next().expect("lambda body");
            Expr::lam(binder_name.clone(), binder_type, body, *binder_info)
        }
        ExprNode::ForallE {
            binder_name,
            binder_info,
            ..
        } => {
            let binder_type = kids.next().expect("forall domain");
            let body = kids.next().expect("forall body");
            Expr::forall_e(binder_name.clone(), binder_type, body, *binder_info)
        }
        ExprNode::LetE {
            decl_name, non_dep, ..
        } => {
            let type_ = kids.next().expect("let type");
            let value = kids.next().expect("let value");
            let body = kids.next().expect("let body");
            Expr::let_e(decl_name.clone(), type_, value, body, *non_dep)
        }
        ExprNode::MData { data, .. } => {
            let expr = kids.next().expect("mdata expr");
            Expr::mdata(data.clone(), expr)
        }
        ExprNode::Proj {
            struct_name, idx, ..
        } => {
            let expr = kids.next().expect("proj expr");
            Expr::proj(struct_name.clone(), *idx, expr)
        }
        _ => term.clone(),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum KAbstractHead {
    Const(Name),
    FVar(FVarId),
    MVar(MVarId),
    Lit(Literal),
    Sort,
    Lam,
    ForallE,
    Proj(Name, u64),
    Let,
    BVar(u32),
}

/// Key-match signature `(e.toHeadIndex, e.headNumArgs)` (`Lean/Meta/KAbstract.lean`),
/// stripping `MData` wrappers along the application spine.
fn kabstract_head_key(mut expr: &Expr) -> (KAbstractHead, usize) {
    let mut args = 0usize;
    loop {
        match expr.node() {
            ExprNode::MData { expr: inner, .. } => expr = inner,
            ExprNode::App { f, .. } => {
                args += 1;
                expr = f;
            }
            _ => break,
        }
    }
    let head = match expr.node() {
        ExprNode::Const { name, .. } => KAbstractHead::Const(name.clone()),
        ExprNode::FVar { id } => KAbstractHead::FVar(id.clone()),
        ExprNode::MVar { id } => KAbstractHead::MVar(id.clone()),
        ExprNode::Lit { literal } => KAbstractHead::Lit(literal.clone()),
        ExprNode::Sort { .. } => KAbstractHead::Sort,
        ExprNode::Lam { .. } => KAbstractHead::Lam,
        ExprNode::ForallE { .. } => KAbstractHead::ForallE,
        ExprNode::Proj {
            struct_name, idx, ..
        } => KAbstractHead::Proj(struct_name.clone(), *idx),
        ExprNode::LetE { .. } => KAbstractHead::Let,
        ExprNode::BVar { idx } => KAbstractHead::BVar(*idx),
        ExprNode::MData { .. } | ExprNode::App { .. } => {
            unreachable!("MData and App peeled in loop above")
        }
    };
    (head, args)
}

/// `term` with each child replaced by `child(it)`.
fn rebuild(term: &Expr, child: impl Fn(&Expr) -> Expr) -> Expr {
    match term.node() {
        ExprNode::App { f, a } => Expr::app(child(f), child(a)),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            child(binder_type),
            child(body),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            child(binder_type),
            child(body),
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
            child(type_),
            child(value),
            child(body),
            *non_dep,
        ),
        ExprNode::MData { data, expr } => Expr::mdata(data.clone(), child(expr)),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => Expr::proj(struct_name.clone(), *idx, child(expr)),
        _ => term.clone(),
    }
}

/// The operand positions of a Nat arithmetic class term, read by shape as the
/// pin's `evalNat` and Nat simprocs read it. `arguments` is innermost-first, as
/// the walk collects it:
/// - `OfNat.ofNat Nat n _` gives `n`;
/// - a heterogeneous operator at `Nat Nat Nat` gives both operands;
/// - `Nat.succ n` gives `n`.
///
/// The instance is not inspected. K1 decides the equation through whichever
/// instance the term carries, so a nonstandard one makes the check fail.
fn nat_arithmetic_operands(name: &Name, arguments: &[Expr]) -> Option<&'static [usize]> {
    let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
    const OPERATORS: [[&str; 2]; 11] = [
        ["HAdd", "hAdd"],
        ["HSub", "hSub"],
        ["HMul", "hMul"],
        ["HDiv", "hDiv"],
        ["HMod", "hMod"],
        ["HPow", "hPow"],
        ["HAnd", "hAnd"],
        ["HOr", "hOr"],
        ["HXor", "hXor"],
        ["HShiftLeft", "hShiftLeft"],
        ["HShiftRight", "hShiftRight"],
    ];
    if name == &Name::from_components(["OfNat", "ofNat"])
        && arguments.len() == 3
        && arguments[2] == nat
    {
        Some(&[1])
    } else if OPERATORS
        .iter()
        .any(|operator| name == &Name::from_components(*operator))
        && arguments.len() == 6
        && arguments[3..].iter().all(|type_| type_ == &nat)
    {
        Some(&[0, 1])
    } else if name == &Name::from_components(["Nat", "succ"]) && arguments.len() == 1 {
        Some(&[0])
    } else {
        None
    }
}
fn children(expr: &Expr) -> [Option<&Expr>; 3] {
    match expr.node() {
        ExprNode::App { f, a } => [Some(f), Some(a), None],
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => [Some(binder_type), Some(body), None],
        ExprNode::LetE {
            type_, value, body, ..
        } => [Some(type_), Some(value), Some(body)],
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => [Some(expr), None, None],
        _ => [None, None, None],
    }
}

/// The universe metavariables `expr` mentions, assigned or not.
pub(super) fn level_mvars(expr: &Expr) -> HashSet<LMVarId> {
    let mut found = HashSet::new();
    let mut seen = HashSet::new();
    let mut exprs = vec![expr];
    while let Some(expr) = exprs.pop() {
        if !expr.has_level_mvar() || !seen.insert(expr.allocation_identity()) {
            continue;
        }
        let mut levels: Vec<&Level> = Vec::new();
        match expr.node() {
            ExprNode::Sort { level } => levels.push(level),
            ExprNode::Const { levels: args, .. } => levels.extend(args.iter()),
            ExprNode::App { f, a } => exprs.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => exprs.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => exprs.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => exprs.push(expr),
            _ => {}
        }
        while let Some(level) = levels.pop() {
            match level.view() {
                LevelView::MVar(id) => {
                    found.insert(id.clone());
                }
                LevelView::Succ(inner) => levels.push(inner),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => levels.extend([a, b]),
                _ => {}
            }
        }
    }
    found
}

/// Returns `true` when `rewrite_template` mutated the proposition argument of a
/// `@Decidable.decide p inst` / `@decide p inst` / `@ite α p inst t e` /
/// `@dite α p inst t e` application without mutating its dependent `Decidable p`
/// instance `inst`. Allowing the definitional fallback in `rewrite_transport`
/// would bypass `try_decide_congr_at_node` / `ite_congr` / `dite_congr` and
/// leave a mismatched `inst : Decidable old_p` that only typechecks at default
/// transparency (breaking reducible-transparency `simp`/`rw` rules such as
/// `decide_eq_false_iff_not`).
fn has_stale_decidable_instance_rewrite(old: &Expr, new: &Expr) -> bool {
    let decide_name = Name::from_components(["Decidable", "decide"]);
    let plain_decide = Name::from_components(["decide"]);
    let ite_name = Name::from_components(["ite"]);
    let dite_name = Name::from_components(["dite"]);
    let mut stack = vec![(old, new)];
    let mut visited = HashSet::new();
    while let Some((a, b)) = stack.pop() {
        if a.allocation_identity() == b.allocation_identity()
            || !visited.insert((a.allocation_identity(), b.allocation_identity()))
        {
            continue;
        }
        let a = strip_mdata_expr(a);
        let b = strip_mdata_expr(b);
        if a == b {
            continue;
        }
        let (a_head, a_args) = collect_app_spine(a);
        let (b_head, b_args) = collect_app_spine(b);
        if let (ExprNode::Const { name: a_name, .. }, ExprNode::Const { name: b_name, .. }) = (
            strip_mdata_expr(a_head).node(),
            strip_mdata_expr(b_head).node(),
        ) && a_name == b_name
            && a_args.len() == b_args.len()
        {
            let pair = if (*a_name == decide_name || *a_name == plain_decide) && a_args.len() == 2 {
                Some((0usize, 1usize))
            } else if (*a_name == ite_name || *a_name == dite_name) && a_args.len() == 5 {
                Some((1usize, 2usize))
            } else {
                None
            };
            if let Some((prop_i, inst_i)) = pair
                && a_args[prop_i] != b_args[prop_i]
                && a_args[inst_i] == b_args[inst_i]
            {
                return true;
            }
        }
        match (a.node(), b.node()) {
            (ExprNode::App { f: af, a: aa }, ExprNode::App { f: bf, a: ba }) => {
                stack.push((af, bf));
                stack.push((aa, ba));
            }
            (
                ExprNode::Lam {
                    binder_type: at,
                    body: ab,
                    ..
                },
                ExprNode::Lam {
                    binder_type: bt,
                    body: bb,
                    ..
                },
            )
            | (
                ExprNode::ForallE {
                    binder_type: at,
                    body: ab,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: bt,
                    body: bb,
                    ..
                },
            ) => {
                stack.push((at, bt));
                stack.push((ab, bb));
            }
            (
                ExprNode::LetE {
                    type_: at,
                    value: av,
                    body: ab,
                    ..
                },
                ExprNode::LetE {
                    type_: bt,
                    value: bv,
                    body: bb,
                    ..
                },
            ) => {
                stack.push((at, bt));
                stack.push((av, bv));
                stack.push((ab, bb));
            }
            (ExprNode::Proj { expr: ae, .. }, ExprNode::Proj { expr: be, .. }) => {
                stack.push((ae, be));
            }
            _ => {}
        }
    }
    false
}

fn strip_mdata_expr(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn collect_app_spine(mut expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    loop {
        match expr.node() {
            ExprNode::App { f, a } => {
                args.push(a);
                expr = f;
            }
            ExprNode::MData { expr: inner, .. } => expr = inner,
            _ => break,
        }
    }
    args.reverse();
    (expr, args)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_rewrite_templates_remain_shared_and_fit_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut ctx = Context::new(&Environment::new(), Budget::for_stack_bytes(64 * 1024));
                let x = Expr::fvar(FVarId(Name::from_components(["x"])));
                let y = Expr::fvar(FVarId(Name::from_components(["y"])));
                let mut target = x.clone();
                for _ in 0..60 {
                    target = Expr::app(target.clone(), target);
                }
                let (mut output, changed) = ctx.rewrite_template(&target, &x, &y).unwrap();
                assert!(changed);
                for _ in 0..60 {
                    let ExprNode::App { f, a } = output.node() else {
                        panic!("shared application");
                    };
                    assert_eq!(f.allocation_identity(), a.allocation_identity());
                    output = f.clone();
                }
                assert_eq!(output, y);
            })
            .unwrap()
            .join()
            .unwrap();
    }
    #[test]
    fn rewrite_matching_respects_work_limits() {
        let mut ctx = Context::new(&Environment::new(), Budget::for_stack_bytes(1024 * 1024));
        ctx.txn.budget.max_heartbeats = 1;
        let x = Expr::fvar(FVarId(Name::from_components(["x"])));
        let y = Expr::fvar(FVarId(Name::from_components(["y"])));
        assert!(
            ctx.rewrite_template(&Expr::app(x.clone(), x.clone()), &x, &y)
                .is_err()
        );
        assert!(ctx.txn.mvars.is_empty());
    }

    #[test]
    fn a_motive_is_checked_only_where_a_type_may_depend_on_the_occurrence() {
        let id = |name| FVarId(Name::from_components([name]));
        let bvar = |index| Expr::bvar(index).unwrap();
        let pi = |domain: &Expr, body| {
            Expr::forall_e(Name::anonymous(), domain.clone(), body, BinderInfo::Default)
        };
        let lam =
            |domain: Expr, body| Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
        let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
        let mut ctx = Context::new(&Environment::new(), Budget::DEFAULT);
        let mut local = |name, type_: &Expr| {
            ctx.txn.lctx.add_param(
                id(name),
                Name::from_components([name]),
                type_.clone(),
                BinderInfo::Default,
            );
            Expr::fvar(id(name))
        };
        let marker = local("marker", &nat);
        let plain = local("plain", &pi(&nat, pi(&nat, nat.clone())));
        let family = local(
            "family",
            &pi(&nat, Expr::sort(fln_core::level::Level::one())),
        );
        // `(i : Nat) → family i → Nat`
        let dependent = local(
            "dependent",
            &pi(&nat, pi(&Expr::app(family.clone(), bvar(0)), nat.clone())),
        );
        let app = |f: &Expr, a: &Expr| Expr::app(f.clone(), a.clone());
        let marker_id = id("marker");
        let mut depends = |term: Expr| ctx.a_type_depends_on(&term, &marker_id).unwrap();

        assert!(!depends(app(&app(&plain, &marker), &marker)));
        assert!(!depends(app(&family, &marker)));
        assert!(depends(app(&dependent, &marker)));
        // Below another argument, and in the type of a variable that the body does or does not use.
        assert!(depends(app(&plain, &app(&dependent, &marker))));
        assert!(depends(lam(app(&family, &marker), bvar(0))));
        assert!(!depends(lam(app(&family, &marker), nat.clone())));
        // Nothing of the occurrence, and a head whose type nobody knows.
        assert!(!depends(app(&dependent, &nat)));
        assert!(depends(app(&Expr::fvar(id("unknown")), &marker)));
    }
}
