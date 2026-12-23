//! Compact literal decisions within the ordered constructor-pattern matrix.
//!
//! A Boolean comparison never produces an equality witness. Original subject
//! types remain unchanged; dependent refinements still need the checked index
//! equation backend. Where a constructor split or structural root needs Nat's
//! fields, expose only one constructor layer and keep the predecessor compact.
use super::*;
use crate::tactic_macros::TacticMacroError;
use fln_bignum::nat::BigNat;
use fln_core::expr::{Literal, NatLit};

/// A Char pattern retains its domain even though Char.ofNat carries a Nat payload.
#[derive(Clone)]
enum Value {
    Nat(NatLit),
    String(String),
    Char(char),
}

pub(super) enum LiteralColumnType {
    Fin(Expr),
    Int(Expr),
}

enum IntPatternValue {
    OfNat(NatLit),
    NegSucc(NatLit),
}

fn is_neg_int_literal_pattern(mut syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    while let Some(inner) = parenthesized_inner(syntax)? {
        syntax = inner;
    }
    if syntax.kind() == Some(&Name::from_components(["term-_"]))
        && let Syntax::Node { args, .. } = syntax
        && let [Syntax::Atom { val, .. }, inner] = args.as_slice()
        && val == "-"
    {
        let mut operand = inner;
        while let Some(unwrapped) = parenthesized_inner(operand)? {
            operand = unwrapped;
        }
        return Ok(operand.kind() == Some(&Name::from_components(["num"])));
    }
    Ok(false)
}

pub(super) fn is_int_literal_pattern(mut syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    while let Some(inner) = parenthesized_inner(syntax)? {
        syntax = inner;
    }
    if syntax.kind() == Some(&Name::from_components(["num"])) {
        return Ok(true);
    }
    is_neg_int_literal_pattern(syntax)
}

/// The test of a numeral pattern: its two candidate comparisons.
fn numeral_test_kind() -> Name {
    parser_kind(&["Term", "flnNumeralPatternTest"])
}

pub(in crate::source) fn is_numeral_pattern_test(syntax: &Syntax) -> bool {
    syntax.kind() == Some(&numeral_test_kind())
}

fn literal_kind(kind: &Name) -> bool {
    ["num", "str", "char"]
        .iter()
        .any(|literal| *kind == Name::from_components([*literal]))
}

fn pattern_macro_depth(depth: usize) -> Result<usize, NatDefinitionElabError> {
    depth.checked_add(1).ok_or_else(|| {
        tactics::imported_macros::macro_error(TacticMacroError::Inconclusive(Box::new(
            fln_core::outcome::Inconclusive::dependency_unavailable(
                "pattern macro recursion depth overflow",
            ),
        )))
    })
}

pub(super) struct LiteralPattern<'a> {
    value: Value,
    syntax: Cow<'a, Syntax>,
}

impl Context {
    /// Literal canonicalization needs the metered arithmetic rung of Meta.whnf,
    /// not only the source head reducer's beta/delta/iota steps. This read-only
    /// query leaves metavariable assignments unchanged and honors transparency.
    fn finite_pattern_whnf(&mut self, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let budget = self.ambient_budget(UnificationTransparency::Default);
        let locals = self.txn.lctx.clone();
        self.txn
            .whnf_with(value, &locals, budget)
            .map_err(|error| failure(SourceInferenceError::Unification(Box::new(error))))
    }

    /// The name Fin alone does not authorize erasing a constructor field. Check
    /// the admitted constructor's complete type and its relation's Prop result
    /// before treating that field as the canonical numeric bound proof.
    fn check_finite_pattern_constructor(&mut self) -> Result<(), NatDefinitionElabError> {
        let unsupported = || {
            failure(SourceInferenceError::UnsupportedFinLiteralPattern(
                "the Fin constructor does not have the canonical bound proof",
            ))
        };
        let fin = Name::from_components(["Fin"]);
        let constructor = Name::from_components(["Fin", "mk"]);
        if !matches!(self.txn.env.find(&constructor), Some(ConstantInfo::Ctor(info))
            if info.induct == fin && info.num_params == 1 && info.num_fields == 2
                && info.base.level_params.is_empty())
        {
            return Err(unsupported());
        }
        let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
        let relation = Expr::const_(Name::from_components(["Nat", "lt"]), Vec::new());
        let relation_type = Expr::forall_e(
            Name::anonymous(),
            nat.clone(),
            Expr::forall_e(
                Name::anonymous(),
                nat.clone(),
                Expr::sort(Level::zero()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let value = Expr::bvar(0).expect("fixed constructor binder");
        let bound = Expr::bvar(1).expect("fixed constructor binder");
        let proof = Expr::app(Expr::app(relation.clone(), value), bound);
        let result = Expr::app(
            Expr::const_(fin, Vec::new()),
            Expr::bvar(2).expect("fixed constructor binder"),
        );
        let constructor_type = Expr::forall_e(
            Name::anonymous(),
            nat.clone(),
            Expr::forall_e(
                Name::anonymous(),
                nat,
                Expr::forall_e(Name::anonymous(), proof, result, BinderInfo::Default),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        for (value, expected) in [
            (relation, relation_type),
            (Expr::const_(constructor, Vec::new()), constructor_type),
        ] {
            match self.check_finite_pattern_term(value, expected) {
                Err(NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(
                    outcome,
                ))) if matches!(
                    outcome.as_ref(),
                    Outcome::Complete(Verdict::Rejected { .. })
                ) =>
                {
                    return Err(unsupported());
                }
                outcome => outcome?,
            }
        }
        Ok(())
    }

    /// Verify that `Int`, `Int.ofNat`, and `Int.negSucc` are the canonical
    /// admitted constructors (`Nat → Int`) before expanding integer literal
    /// patterns (`Match.expandIntValuePattern`).
    pub(super) fn check_int_pattern_constructors(&mut self) -> Result<(), NatDefinitionElabError> {
        let int_name = Name::from_components(["Int"]);
        let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
        let int = Expr::const_(int_name.clone(), Vec::new());
        let ctor_type = Expr::forall_e(Name::anonymous(), nat, int, BinderInfo::Default);
        for leaf in ["ofNat", "negSucc"] {
            let ctor = Name::from_components(["Int", leaf]);
            if !matches!(self.txn.env.find(&ctor), Some(ConstantInfo::Ctor(info))
                if info.induct == int_name
                    && info.num_params == 0
                    && info.num_fields == 1
                    && info.base.level_params.is_empty())
            {
                return Err(invalid());
            }
            self.check_finite_pattern_term(Expr::const_(ctor, Vec::new()), ctor_type.clone())?;
        }
        Ok(())
    }

    /// Check a pattern term before literal canonicalization erases its
    /// dictionary. This query closes exactly its transitive local dependencies;
    /// it publishes no declaration and adds no executable term to the matcher.
    pub(in crate::source) fn check_finite_pattern_term(
        &mut self,
        value: Expr,
        expected: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.check_erased_pattern_term(value, expected, DefinitionSafety::Unsafe)
    }

    pub(in crate::source) fn check_definition_pattern_term(
        &mut self,
        value: Expr,
        expected: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.check_erased_pattern_term(value, expected, DefinitionSafety::Safe)
    }

    fn check_erased_pattern_term(
        &mut self,
        mut value: Expr,
        mut expected: Expr,
        safety: DefinitionSafety,
    ) -> Result<(), NatDefinitionElabError> {
        self.require_resolved_terms(&[value.clone(), expected.clone()])?;
        let mut needed = self.elimination_reads(&value)?;
        needed.extend(self.elimination_reads(&expected)?);
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            if !needed.remove(&local.id) {
                continue;
            }
            let domain = self.instantiate(&local.type_)?;
            let definition = local
                .value
                .as_ref()
                .map(|v| self.instantiate(v))
                .transpose()?;
            self.require_resolved_terms(std::slice::from_ref(&domain))?;
            needed.extend(self.elimination_reads(&domain)?);
            if let Some(definition) = &definition {
                self.require_resolved_terms(std::slice::from_ref(definition))?;
                needed.extend(self.elimination_reads(definition)?);
            }
            let close = |term: &Expr| {
                term.abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))
            };
            let value_body = close(&value)?;
            let type_body = close(&expected)?;
            match definition {
                Some(definition) => {
                    value = Expr::let_e(
                        local.user_name.clone(),
                        domain.clone(),
                        definition.clone(),
                        value_body,
                        false,
                    );
                    expected = Expr::let_e(local.user_name, domain, definition, type_body, false);
                }
                None => {
                    value = Expr::lam(
                        local.user_name.clone(),
                        domain.clone(),
                        value_body,
                        local.binder_info,
                    );
                    expected =
                        Expr::forall_e(local.user_name, domain, type_body, local.binder_info);
                }
            }
        }
        if !needed.is_empty() || value.has_fvar() || expected.has_fvar() {
            return Err(invalid());
        }
        // Non-Prop declarations defer header level generalization until after body
        // elaboration (`levelMVarToParamHeaders`). Quantify any still-open level
        // metavariables universally in a throwaway probe before kernel-checking this
        // erased pattern witness; unresolved expression holes were already rejected.
        let level_params = if value.has_level_mvar() || expected.has_level_mvar() {
            let mut probe = self.clone();
            let result = (|| {
                probe.generalize_declaration_universes(&[value.clone(), expected.clone()])?;
                let v = probe.instantiate(&value)?;
                let t = probe.instantiate(&expected)?;
                probe.require_resolved(&[v.clone(), t.clone()])?;
                let params = probe.declaration_levels(&[v.clone(), t.clone()])?;
                Ok((v, t, params))
            })();
            self.txn.budget.heartbeats_consumed = probe.txn.budget.heartbeats_consumed;
            let (v, t, params) = result?;
            value = v;
            expected = t;
            params
        } else {
            self.level_params.clone()
        };
        let name = loop {
            let name = self.fresh_name()?;
            if !self.txn.env.contains(&name) {
                break name;
            }
        };
        // Literal canonicalization selects the pin's unsafe Meta.check mode
        // for erased dictionaries. Definition-pattern witnesses use safe mode
        // so their erased head/arguments cannot bypass ordinary body checking.
        let declaration = Declaration::Defn(fln_env::constants::DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params,
                type_: expected,
            },
            value,
            hints: fln_env::constants::ReducibilityHints::Opaque,
            safety,
            all: vec![name],
        });
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let outcome = fln_kernel::check(
            &self.txn.env,
            &declaration,
            self.kernel
                .narrowed(self.kernel.steps.min(remaining), self.kernel.depth),
        );
        let consumed = match &outcome {
            Outcome::Complete(Verdict::Accepted { consumption })
            | Outcome::Complete(Verdict::Rejected { consumption, .. }) => consumption.steps_used,
            Outcome::Inconclusive(problem) => match &problem.cause {
                fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                    if matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps) =>
                {
                    usage.observed
                }
                _ => 0,
            },
            _ => 0,
        };
        self.txn.budget.heartbeats_consumed =
            self.txn.budget.heartbeats_consumed.saturating_add(consumed);
        match outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => self.tick(),
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    fn closed_nat_pattern_value(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<NatLit>, NatDefinitionElabError> {
        let mut current = self.finite_pattern_whnf(expr)?;
        let mut succs: u64 = 0;
        loop {
            match current.node() {
                ExprNode::Lit {
                    literal: Literal::Nat(n),
                } => {
                    if succs == 0 {
                        return Ok(Some(n.clone()));
                    }
                    let Some(base) = n.to_u64().and_then(|v| v.checked_add(succs)) else {
                        return Ok(None);
                    };
                    return Ok(Some(NatLit::from_u64(base)));
                }
                ExprNode::Const { name, levels }
                    if *name == Name::from_components(["Nat", "zero"]) && levels.is_empty() =>
                {
                    return Ok(Some(NatLit::from_u64(succs)));
                }
                ExprNode::App { f, a }
                    if succs < 256
                        && matches!(
                            f.node(),
                            ExprNode::Const { name, levels }
                                if *name == Name::from_components(["Nat", "succ"])
                                    && levels.is_empty()
                        ) =>
                {
                    self.tick()?;
                    succs += 1;
                    current = self.finite_pattern_whnf(a)?;
                }
                _ => return Ok(None),
            }
        }
    }

    /// Match.getFinValue? canonicalizes a typed numeral modulo its closed
    /// bound, and symbolic bounds (such as `0 : Fin (n + 1)`) also reduce
    /// directly to `Fin.mk <closed nat> _` when the elaborated `OfNat` term
    /// normalizes. Require the original dictionary's actual value to agree as
    /// well: the pin retains that original value in a dependent RHS's expected
    /// type.
    fn finite_literal_value(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<NatLit, NatDefinitionElabError> {
        let unsupported =
            |reason| failure(SourceInferenceError::UnsupportedFinLiteralPattern(reason));
        let expected = self.instantiate(expected)?;
        if expected.has_expr_mvar() || expected.has_level_mvar() {
            return Err(unsupported("the discriminant type is not resolved"));
        }
        let reduced = self.whnf(&expected)?;
        let (head, arguments) = operators::spine(&reduced);
        let [bound] = arguments.as_slice() else {
            return Err(invalid());
        };
        if !matches!(head.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["Fin"]) && levels.is_empty())
        {
            return Err(invalid());
        }
        let bound = self.finite_pattern_whnf(bound)?;
        let closed_bound = self.closed_nat_pattern_value(&bound)?;
        let empty_bound = closed_bound
            .as_ref()
            .is_some_and(|bound_value| bound_value.limbs_le().is_empty());
        // Establish the bound in the original context. A trial cannot choose
        // it by assignments that would disappear when that trial is discarded.
        let mut trial = self.clone();
        trial.equations.clear();
        trial.stalled_flush = None;
        trial.instance_goals.clear();
        trial.bound_metavars.clear();
        trial.postponed_coercions.clear();
        trial.postponed_fields.clear();
        trial.postponed_substs.clear();
        let result = (|| {
            // expandMacrosInPatterns has already visited this primitive leaf.
            let term = trial.atom(syntax, Some(&expected))?;
            trial.resolve_instances(true)?;
            trial.flush(true)?;
            let value = trial.instantiate(&term.value)?;
            trial.check_finite_pattern_term(value.clone(), expected)?;
            if empty_bound {
                return Err(unsupported("a literal at Fin 0"));
            }
            let (head, arguments) = operators::spine(&value);
            let [_, number, _] = arguments.as_slice() else {
                return Err(invalid());
            };
            if !matches!(head.node(), ExprNode::Const { name, .. }
                if name == &Name::from_components(["OfNat", "ofNat"]))
                || !matches!(
                    number.node(),
                    ExprNode::Lit {
                        literal: Literal::Nat(_)
                    }
                )
            {
                return Err(invalid());
            }
            let canonical_closed = if closed_bound.is_some() {
                let remainder = trial.finite_pattern_whnf(&Expr::app(
                    Expr::app(
                        Expr::const_(Name::from_components(["Nat", "mod"]), Vec::new()),
                        number.clone(),
                    ),
                    bound,
                ))?;
                let ExprNode::Lit {
                    literal: Literal::Nat(number),
                } = remainder.node()
                else {
                    return Err(unsupported("the canonical numeral does not reduce"));
                };
                Some(number.clone())
            } else {
                None
            };
            // A changed dictionary needs a separate original RHS typing
            // witness. Never silently type its RHS against a different value.
            let actual = trial.finite_pattern_whnf(&value)?;
            let (head, arguments) = operators::spine(&actual);
            let [_, natural, _] = arguments.as_slice() else {
                return Err(unsupported(if canonical_closed.is_none() {
                    "the bound is not a closed natural number"
                } else {
                    "the OfNat dictionary does not expose a Fin constructor"
                }));
            };
            if !matches!(head.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Fin", "mk"]) && levels.is_empty())
            {
                return Err(unsupported(if canonical_closed.is_none() {
                    "the bound is not a closed natural number"
                } else {
                    "the OfNat dictionary does not expose a Fin constructor"
                }));
            }
            let Some(natural) = trial.closed_nat_pattern_value(natural)? else {
                return Err(unsupported(if canonical_closed.is_none() {
                    "the bound is not a closed natural number"
                } else {
                    "the OfNat dictionary's value is not a closed natural number"
                }));
            };
            if let Some(number) = canonical_closed {
                if !trial.same_pattern_literal(&Value::Nat(number.clone()), &Value::Nat(natural))? {
                    return Err(unsupported(
                        "the OfNat dictionary changes the canonical numeral",
                    ));
                }
                Ok(number)
            } else {
                Ok(natural)
            }
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        result
    }

    /// Mirror `Match.getIntValue?` + `expandIntValuePattern` (`Lean/Meta/Match/Match.lean:756`):
    /// elaborate an integer literal pattern (`k` or `-k`) in a read-only trial,
    /// kernel-check the elaborated term, and reduce it to `Int.ofNat n` or
    /// `Int.negSucc n` so custom `OfNat`/`Neg` dictionaries are never silently bypassed.
    fn int_literal_value(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<IntPatternValue, NatDefinitionElabError> {
        let expected = self.instantiate(expected)?;
        if expected.has_expr_mvar() || expected.has_level_mvar() {
            return Err(invalid());
        }
        let reduced = self.whnf(&expected)?;
        if !matches!(reduced.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["Int"]) && levels.is_empty())
        {
            return Err(invalid());
        }
        let mut trial = self.clone();
        trial.equations.clear();
        trial.stalled_flush = None;
        trial.instance_goals.clear();
        trial.bound_metavars.clear();
        trial.postponed_coercions.clear();
        trial.postponed_fields.clear();
        trial.postponed_substs.clear();
        let result = (|| {
            let term = trial.term(syntax, Some(expected.clone()))?;
            trial.resolve_instances(true)?;
            trial.flush(true)?;
            let value = trial.instantiate(&term.value)?;
            trial.check_finite_pattern_term(value.clone(), expected)?;
            let actual = trial.finite_pattern_whnf(&value)?;
            let (head, arguments) = operators::spine(&actual);
            let [natural] = arguments.as_slice() else {
                return Err(invalid());
            };
            let ExprNode::Const { name, levels } = head.node() else {
                return Err(invalid());
            };
            if !levels.is_empty() {
                return Err(invalid());
            }
            let is_of_nat = name == &Name::from_components(["Int", "ofNat"]);
            let is_neg_succ = name == &Name::from_components(["Int", "negSucc"]);
            if !is_of_nat && !is_neg_succ {
                return Err(invalid());
            }
            let natural = trial.finite_pattern_whnf(natural)?;
            let nat_lit = match natural.node() {
                ExprNode::Lit {
                    literal: Literal::Nat(n),
                } => n.clone(),
                ExprNode::Const { name, levels }
                    if name == &Name::from_components(["Nat", "zero"]) && levels.is_empty() =>
                {
                    NatLit::from_u64(0)
                }
                _ => return Err(invalid()),
            };
            Ok(if is_of_nat {
                IntPatternValue::OfNat(nat_lit)
            } else {
                IntPatternValue::NegSucc(nat_lit)
            })
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        result
    }

    /// Expose small constructors, and render larger numeric patterns with
    /// metered work per limb rather than allocating an unbounded unary tree.
    pub(super) fn finite_literal_syntax(
        &mut self,
        natural: &NatLit,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if let Some(value) = natural.to_u64().filter(|value| *value <= 256) {
            let mut pattern = identifier(Name::from_components(["_root_", "Nat", "zero"]));
            for _ in 0..value {
                self.tick()?;
                pattern = Syntax::node(
                    parser_kind(&["Term", "app"]),
                    vec![
                        identifier(Name::from_components(["_root_", "Nat", "succ"])),
                        null(vec![pattern]),
                    ],
                );
            }
            return Ok(pattern);
        }
        let mut spelling = String::from("0x");
        for (position, limb) in natural.limbs_le().iter().rev().enumerate() {
            self.tick()?;
            use std::fmt::Write;
            if position == 0 {
                write!(&mut spelling, "{limb:x}").expect("String write");
            } else {
                write!(&mut spelling, "{limb:016x}").expect("String write");
            }
        }
        Ok(Syntax::node(
            Name::from_components(["num"]),
            vec![atom(&spelling)],
        ))
    }

    /// Read only the types of discriminants that already have local bindings.
    /// In particular, equation declarations open their complete telescope before
    /// preparing the matrix. Do not elaborate an arbitrary discriminant here:
    /// its macro effects and its runtime value still belong to the ordinary
    /// checked input binding, which is evaluated once.
    pub(super) fn finite_pattern_columns(
        &mut self,
        discriminants: &[&Syntax],
        patterns: &[Cow<'_, Syntax>],
        allow_speculative: bool,
    ) -> Result<Vec<Option<LiteralColumnType>>, NatDefinitionElabError> {
        // Most matrices contain no numeral columns. In particular, do not
        // normalize their local types or trigger unrelated source constraints.
        let mut has_num = vec![false; discriminants.len()];
        let mut has_int_lit = vec![false; discriminants.len()];
        for row in patterns {
            let [group] = expect_null_args(row, "one pattern row")? else {
                return Err(invalid());
            };
            let columns = sequence(group)?;
            if columns.len() != has_num.len() {
                return Err(invalid());
            }
            for ((column, num_flag), int_flag) in
                columns.into_iter().zip(&mut has_num).zip(&mut has_int_lit)
            {
                self.tick()?;
                *num_flag |= column.kind() == Some(&Name::from_components(["num"]));
                *int_flag |= is_int_literal_pattern(column)?;
            }
        }
        let mut columns = Vec::with_capacity(discriminants.len());
        let mut any_fin = false;
        let mut any_int = false;
        for ((discriminant, num_flag), int_flag) in
            discriminants.iter().zip(has_num).zip(has_int_lit)
        {
            self.tick()?;
            if !num_flag && !int_flag {
                columns.push(None);
                continue;
            }
            let parts = expect_node(
                discriminant,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "discriminant",
            )?;
            let mut syntax = &parts[1];
            while let Some(inner) = parenthesized_inner(syntax)? {
                syntax = inner;
            }
            let type_ = if let Syntax::Ident {
                val, preresolved, ..
            } = syntax
                && preresolved.is_empty()
            {
                self.txn
                    .lctx
                    .find_by_user_name(val)
                    .map(|local| local.type_.clone())
            } else if allow_speculative {
                self.pattern_column_trial(|trial| {
                    let typed = trial.term(&parts[1], None)?;
                    trial.resolve_instances(false)?;
                    trial.flush(false)?;
                    trial.instantiate(&typed.type_)
                })?
            } else {
                None
            };
            let Some(type_) = type_ else {
                columns.push(None);
                continue;
            };
            let reduced = self.whnf(&type_)?;
            let finite = num_flag
                && matches!(reduced.node(), ExprNode::App { f, .. }
                    if matches!(f.node(), ExprNode::Const { name, levels }
                        if name == &Name::from_components(["Fin"]) && levels.is_empty()));
            let integer = int_flag
                && matches!(reduced.node(), ExprNode::Const { name, levels }
                    if name == &Name::from_components(["Int"]) && levels.is_empty());
            // Instance synthesis must see the original expected type. A
            // semireducible alias must not become transparent to class search.
            if finite {
                any_fin = true;
                columns.push(Some(LiteralColumnType::Fin(type_)));
            } else if integer {
                any_int = true;
                columns.push(Some(LiteralColumnType::Int(type_)));
            } else {
                columns.push(None);
            }
        }
        if any_fin {
            self.check_finite_pattern_constructor()?;
        }
        if any_int {
            self.check_int_pattern_constructors()?;
        }
        Ok(columns)
    }

    /// Returns `true` when `syntax` is a `Term.match` with a numeric literal
    /// (`num` or `-num`) pattern in a column whose discriminant is not a plain
    /// identifier already bound in `self.txn.lctx`, while `Int` or `Fin` exists
    /// in the environment so literal canonicalization depends on inferring the
    /// discriminant's type once enclosing binders are in scope.
    pub(in crate::source) fn has_unresolved_literal_pattern(
        &mut self,
        syntax: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        if syntax.kind() != Some(&parser_kind(&["Term", "match"])) {
            return Ok(false);
        }
        if !self.txn.env.contains(&Name::from_components(["Int"]))
            && !self.txn.env.contains(&Name::from_components(["Fin"]))
        {
            return Ok(false);
        }
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "literal pattern match",
        )?;
        let discriminants = sequence(&parts[3])?;
        // Track per-column discriminant status:
        // - `Some(true)`: compound non-ident expression (needs speculative typing for any numeric literal)
        // - `Some(false)`: plain ident not yet in `lctx` (only needs deferral for negative `-num` literals,
        //   preserving eager matrix compilation of `Nat` matches like `| 0 => ... | n + 1 => ...`)
        // - `None`: plain ident already in `lctx` (resolved directly by `finite_pattern_columns`)
        let mut unresolved = Vec::with_capacity(discriminants.len());
        let mut any_unresolved = false;
        for discriminant in discriminants {
            self.tick()?;
            let dparts = expect_node(
                discriminant,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "discriminant",
            )?;
            let mut inner = &dparts[1];
            while let Some(unwrapped) = parenthesized_inner(inner)? {
                inner = unwrapped;
            }
            let status = match inner {
                Syntax::Ident {
                    val, preresolved, ..
                } if preresolved.is_empty() => {
                    if self.txn.lctx.find_by_user_name(val).is_some() {
                        None
                    } else {
                        Some(false)
                    }
                }
                _ => Some(true),
            };
            any_unresolved |= status.is_some();
            unresolved.push(status);
        }
        if !any_unresolved {
            return Ok(false);
        }
        let alts = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "literal pattern alternatives",
        )?;
        let alts = expect_null_args(&alts[0], "literal pattern alternatives")?;
        for alt in alts {
            self.tick()?;
            let alt = expect_node(alt, &parser_kind(&["Term", "matchAlt"]), 4, "alternative")?;
            let [row] = expect_null_args(&alt[1], "pattern row")? else {
                continue;
            };
            let columns = sequence(row)?;
            for (col_idx, pattern) in columns.iter().enumerate() {
                self.tick()?;
                match unresolved.get(col_idx).copied().flatten() {
                    Some(true) if is_int_literal_pattern(pattern)? => return Ok(true),
                    Some(false) if is_neg_int_literal_pattern(pattern)? => return Ok(true),
                    Some(_) if self.has_nested_non_nat_int_literal_candidate(pattern)? => {
                        return Ok(true);
                    }
                    _ => {}
                }
            }
        }
        Ok(false)
    }

    pub(super) fn expand_int_literal_pattern(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let value = self.int_literal_value(syntax, expected)?;
        let int_zero = matches!(&value, IntPatternValue::OfNat(n) if n.limbs_le().is_empty());
        let (ctor, nat) = match value {
            IntPatternValue::OfNat(n) => (["_root_", "Int", "ofNat"], n),
            IntPatternValue::NegSucc(n) => (["_root_", "Int", "negSucc"], n),
        };
        let nat_syntax = if int_zero {
            Syntax::node(parser_kind(&["Term", "flnIntLitZero"]), Vec::new())
        } else {
            self.finite_literal_syntax(&nat)?
        };
        Ok(Syntax::node(
            parser_kind(&["Term", "app"]),
            vec![
                identifier(Name::from_components(ctor)),
                null(vec![nat_syntax]),
            ],
        ))
    }

    fn has_nested_non_nat_int_literal_candidate(
        &mut self,
        pattern: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        if !self.txn.env.contains(&Name::from_components(["Int"])) {
            return Ok(false);
        }
        let mut pending = vec![(pattern, false)];
        while let Some((node, inside_ctor)) = pending.pop() {
            self.tick()?;
            if inside_ctor && is_int_literal_pattern(node)? {
                return Ok(true);
            }
            if let Syntax::Node { kind, args, .. } = node {
                if kind == &parser_kind(&["Term", "app"])
                    && let [head, rest] = args.as_slice()
                    && let Ok(items) = expect_null_args(rest, "args")
                {
                    let is_nat_ctor = matches!(
                        head,
                        Syntax::Ident { val, .. }
                            if *val == Name::from_components(["Nat", "succ"])
                                || *val == Name::from_components(["_root_", "Nat", "succ"])
                                || *val == Name::from_components(["Int", "ofNat"])
                                || *val == Name::from_components(["_root_", "Int", "ofNat"])
                                || *val == Name::from_components(["Int", "negSucc"])
                                || *val == Name::from_components(["_root_", "Int", "negSucc"])
                    );
                    if !is_nat_ctor {
                        for item in items {
                            pending.push((item, true));
                        }
                    }
                } else {
                    for (i, arg) in args.iter().enumerate() {
                        if definitions::child_is_pattern(kind, i) {
                            pending.push((arg, inside_ctor));
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// Expand nested `Int` literal patterns inside constructor fields (e.g.
    /// `| .num 0 => true` where `Poly.num (k : Int) : Poly`) before matcher and
    /// equation-theorem pattern capture so `Poly.isUnsatDiseq` exposes
    /// `.num (Int.ofNat flnIntLitZero)` just like top-level `Int` literal columns.
    pub(super) fn expand_nested_int_literal_row(
        &mut self,
        row: &Syntax,
        column_families: &[Option<Name>],
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        let int_name = Name::from_components(["Int"]);
        if column_families.is_empty() || !self.txn.env.contains(&int_name) {
            return Ok(None);
        }
        if !self.has_nested_non_nat_int_literal_candidate(row)? {
            return Ok(None);
        }
        enum Task {
            Visit(Syntax, bool, Option<Name>, Option<Expr>),
            Build(SourceInfo, Name, usize),
        }
        let mut copied = self.copy_pattern_syntax(row)?;
        let mut pending = Vec::new();
        let Some((outer_info, outer_args)) = (match &mut copied {
            Syntax::Node { info, kind, args }
                if *kind == Name::from_components(["null"])
                    && args.len() == 1
                    && matches!(
                        args.first(),
                        Some(Syntax::Node { kind, .. })
                            if *kind == Name::from_components(["null"])
                    ) =>
            {
                Some((*info, args))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        let outer_kind = Name::from_components(["null"]);
        let mut inner = outer_args.pop().expect("len 1");
        if let Syntax::Node {
            info: inner_info,
            kind: inner_kind,
            args: inner_args,
        } = &mut inner
        {
            pending.push(Task::Build(outer_info, outer_kind, 0));
            pending.push(Task::Build(*inner_info, inner_kind.clone(), 0));
            let mut col_idx = 0usize;
            let mut children = Vec::with_capacity(inner_args.len());
            for arg in std::mem::take(inner_args) {
                if matches!(&arg, Syntax::Atom { val, .. } if val == ",") {
                    children.push(Task::Visit(arg, false, None, None));
                } else {
                    let fam = column_families.get(col_idx).and_then(Clone::clone);
                    col_idx += 1;
                    children.push(Task::Visit(arg, true, fam, None));
                }
            }
            pending.extend(children.into_iter().rev());
        } else {
            return Ok(None);
        }
        let mut values = Vec::new();
        let mut changed = false;
        let mut checked_ctors = false;
        let int_nat_cast_kind = parser_kind(&["Term", "flnIntNatCast"]);
        let int_neg_nat_cast_kind = parser_kind(&["Term", "flnIntNegNatCast"]);
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Visit(syntax, false, _, _) => values.push(syntax),
                Task::Visit(mut syntax, true, family, expected_ty) => {
                    if family.as_ref() == Some(&int_name) && is_int_literal_pattern(&syntax)? {
                        if !checked_ctors {
                            self.check_int_pattern_constructors()?;
                            checked_ctors = true;
                        }
                        let ty = expected_ty
                            .unwrap_or_else(|| Expr::const_(int_name.clone(), Vec::new()));
                        let expanded = self.expand_int_literal_pattern(&syntax, &ty)?;
                        changed = true;
                        values.push(expanded);
                        continue;
                    }
                    let (head, arguments, explicit) = definitions::application_parts(&syntax)?;
                    let child_specs = if !arguments.is_empty()
                        && !explicit
                        && !arguments
                            .iter()
                            .any(|arg| arg.kind() == Some(&parser_kind(&["Term", "namedArgument"])))
                    {
                        self.pattern_ctor_field_specs(head, family.as_ref())?
                    } else {
                        Vec::new()
                    };
                    if let Syntax::Node { info, kind, args } = &mut syntax {
                        let (info, kind, args) = (*info, kind.clone(), std::mem::take(args));
                        if kind == parser_kind(&["Term", "app"])
                            && args.len() == 2
                            && !child_specs.is_empty()
                            && let [head_node, args_node] = args.as_slice()
                            && let Syntax::Node {
                                info: ainfo,
                                kind: akind,
                                args: aargs,
                            } = args_node
                            && akind == &Name::from_components(["null"])
                        {
                            let head_owned = head_node.clone();
                            let ainfo = *ainfo;
                            let akind = akind.clone();
                            let aargs = aargs.clone();
                            pending.push(Task::Build(info, kind, values.len()));
                            pending.push(Task::Build(ainfo, akind, values.len() + 1));
                            let mut arg_tasks = Vec::with_capacity(aargs.len());
                            for (i, arg) in aargs.into_iter().enumerate() {
                                let (fam, ty) = child_specs.get(i).cloned().unwrap_or((None, None));
                                arg_tasks.push(Task::Visit(arg, true, fam, ty));
                            }
                            pending.extend(arg_tasks.into_iter().rev());
                            pending.push(Task::Visit(head_owned, false, None, None));
                            continue;
                        }
                        let propagate = kind == parser_kind(&["Term", "paren"])
                            || kind == parser_kind(&["Term", "typeAscription"])
                            || kind == parser_kind(&["Term", "namedPattern"]);
                        pending.push(Task::Build(info, kind.clone(), values.len()));
                        pending.extend(args.into_iter().enumerate().rev().map(|(i, arg)| {
                            let visit = definitions::child_is_pattern(&kind, i);
                            let (fam, ty) = if visit
                                && (kind == int_nat_cast_kind || kind == int_neg_nat_cast_kind)
                            {
                                (Some(Name::from_components(["Nat"])), None)
                            } else if visit && propagate {
                                (family.clone(), expected_ty.clone())
                            } else {
                                (None, None)
                            };
                            Task::Visit(arg, visit, fam, ty)
                        }));
                    } else {
                        values.push(syntax);
                    }
                }
                Task::Build(info, kind, start) => {
                    let args = values.split_off(start);
                    values.push(Syntax::Node { info, kind, args });
                }
            }
        }
        let value = values.pop().ok_or_else(invalid)?;
        Ok(changed.then_some(value))
    }

    /// The pin's `expandFinValuePattern` expands the canonical value returned
    /// by `getFinValue?`: `3 : Fin 3` therefore selects zero. Source instance
    /// typing is checked independently before this normalization erases it.
    /// The proof field is retained as a matrix column; it is the evidence that
    /// can make an otherwise missing Nat constructor genuinely unreachable.
    /// Likewise `expandIntValuePattern` expands integer literal patterns (`k`
    /// and `-k`) into `Int.ofNat` / `Int.negSucc` applied to a compact Nat
    /// literal without enabling Fin-specific bound-unreachable fallbacks.
    pub(super) fn expand_finite_pattern_row(
        &mut self,
        row: &Syntax,
        types: &[Option<LiteralColumnType>],
    ) -> Result<(Option<Syntax>, bool), NatDefinitionElabError> {
        if types.iter().all(Option::is_none) {
            return Ok((None, false));
        }
        let [group] = expect_null_args(row, "one pattern row")? else {
            return Err(invalid());
        };
        let columns = sequence(group)?;
        if columns.len() != types.len() {
            return Err(invalid());
        }
        let mut changed = false;
        let mut expanded_fin = false;
        let mut expanded = Vec::new();
        for (index, (syntax, column_type)) in columns.into_iter().zip(types).enumerate() {
            if index != 0 {
                expanded.push(atom(","));
            }
            match column_type {
                Some(LiteralColumnType::Fin(type_))
                    if syntax.kind() == Some(&Name::from_components(["num"])) =>
                {
                    let natural = self.finite_literal_value(syntax, type_)?;
                    // A complete literal-only column has at most 256 rows. Expose its
                    // small values as constructors so the existing dependent matcher
                    // specializes the retained bound proof. Large sparse values keep
                    // the compact literal decision path; never allocate a unary tree
                    // proportional to an arbitrary-precision numeral.
                    let natural = self.finite_literal_syntax(&natural)?;
                    expanded.push(Syntax::node(
                        parser_kind(&["Term", "app"]),
                        vec![
                            identifier(Name::from_components(["_root_", "Fin", "mk"])),
                            null(vec![natural, wildcard()]),
                        ],
                    ));
                    changed = true;
                    expanded_fin = true;
                }
                Some(LiteralColumnType::Int(type_)) if is_int_literal_pattern(syntax)? => {
                    expanded.push(self.expand_int_literal_pattern(syntax, type_)?);
                    changed = true;
                }
                _ => {
                    expanded.push(self.copy_pattern_syntax(syntax)?);
                }
            }
        }
        Ok((changed.then(|| null(vec![null(expanded)])), expanded_fin))
    }

    /// Expand deferred literals before classifying any pattern in the row.
    /// `Term.expandMacrosInPatterns` uses `Lean.expandMacros`: macro results
    /// may be arbitrary pattern syntax, nodes expand before their children,
    /// and identifier leaves (including pattern binders) are never dispatched.
    /// Original compound nodes already passed through the source expansion
    /// pass; only generated compound nodes need that work again.
    pub(super) fn expand_pattern_macros<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Cow<'a, Syntax>, NatDefinitionElabError> {
        let Some(provider) = self.source_scope.tactic_macros.clone() else {
            return Ok(Cow::Borrowed(syntax));
        };
        enum Task {
            Visit(Syntax, usize, bool),
            Finish(Syntax, usize),
        }
        let mut pending = vec![Task::Visit(
            self.copy_pattern_syntax(syntax)?,
            self.tactic_macro_depth,
            false,
        )];
        let mut built = Vec::new();
        let tactic = parser_kind(&["Term", "byTactic"]);
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Finish(mut node, start) => {
                    let Syntax::Node { args, .. } = &mut node else {
                        unreachable!("only pattern nodes have finish tasks");
                    };
                    *args = built.split_off(start);
                    built.push(node);
                }
                Task::Visit(mut node, depth, generated) => {
                    let Some(kind) = node.kind() else {
                        built.push(node);
                        continue;
                    };
                    if *kind == tactic {
                        built.push(node);
                        continue;
                    }
                    if (generated || self.tactic_macro_terms > 0 || literal_kind(kind))
                        && let Some(expanded) = provider
                            .0
                            .expand_term(&node, depth, &self.txn.env, &self.source_scope)
                            .map_err(|error| match error {
                                TacticMacroError::Diagnostic {
                                    declaration,
                                    message,
                                } => failure(SourceInferenceError::PatternMacroDiagnostic {
                                    declaration,
                                    message,
                                }),
                                error => tactics::imported_macros::macro_error(error),
                            })?
                    {
                        pending.push(Task::Visit(expanded, pattern_macro_depth(depth)?, true));
                        continue;
                    }
                    // A quotation may introduce native list/tuple notation
                    // after the ordinary source lowering pass has visited it.
                    // Reuse that lowering; it only constructs source syntax.
                    if generated && collections::is_notation(&node) {
                        pending.push(Task::Visit(
                            self.expand_collection_node(node, true)?,
                            pattern_macro_depth(depth)?,
                            true,
                        ));
                        continue;
                    }
                    let Syntax::Node { args, .. } = &mut node else {
                        built.push(node);
                        continue;
                    };
                    let children = std::mem::take(args);
                    let child_depth = if generated {
                        pattern_macro_depth(depth)?
                    } else {
                        depth
                    };
                    pending.push(Task::Finish(node, built.len()));
                    pending.extend(
                        children
                            .into_iter()
                            .rev()
                            .map(|child| Task::Visit(child, child_depth, generated)),
                    );
                }
            }
        }
        Ok(Cow::Owned(built.pop().ok_or_else(invalid)?))
    }

    pub(super) fn decode_pattern_literal<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Option<LiteralPattern<'a>>, NatDefinitionElabError> {
        let Syntax::Node { kind, args, .. } = syntax else {
            return Ok(None);
        };
        let natural = kind == &Name::from_components(["num"]);
        let string = kind == &Name::from_components(["str"]);
        let character = kind == &Name::from_components(["char"]);
        if !natural && !string && !character {
            return Ok(None);
        }
        let [Syntax::Atom { val, .. }] = args.as_slice() else {
            return Err(invalid());
        };
        // Charge input size before decoding, including raw spelling and escapes.
        for _ in val.as_bytes() {
            self.tick()?;
        }
        let value = if natural {
            let Literal::Nat(number) = decode_natural(val)? else {
                return Err(invalid());
            };
            Value::Nat(number)
        } else if string {
            let Literal::Str(text) = decode_string(val)? else {
                return Err(invalid());
            };
            Value::String(text)
        } else {
            Value::Char(super::super::character::decode_character(val)?)
        };
        Ok(Some(LiteralPattern {
            value,
            syntax: Cow::Borrowed(syntax),
        }))
    }

    fn same_pattern_literal(
        &mut self,
        a: &Value,
        b: &Value,
    ) -> Result<bool, NatDefinitionElabError> {
        match (a, b) {
            (Value::Nat(a), Value::Nat(b)) => {
                if a.limbs_le().len() != b.limbs_le().len() {
                    return Ok(false);
                }
                for (a, b) in a.limbs_le().iter().zip(b.limbs_le()) {
                    self.tick()?;
                    if a != b {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Value::String(a), Value::String(b)) => {
                if a.len() != b.len() {
                    return Ok(false);
                }
                for (a, b) in a.bytes().zip(b.bytes()) {
                    self.tick()?;
                    if a != b {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Value::Char(a), Value::Char(b)) => {
                self.tick()?;
                Ok(a == b)
            }
            _ => Err(invalid()),
        }
    }

    fn compact_predecessor(
        &mut self,
        value: &NatLit,
    ) -> Result<LiteralPattern<'static>, NatDefinitionElabError> {
        for _ in value.limbs_le() {
            self.tick()?;
        }
        let value = BigNat::from_limbs_le(value.limbs_le().to_vec()).sub(&BigNat::from_u64(1));
        let mut spelling = String::from("0x");
        if value.limbs_le().is_empty() {
            spelling.push('0');
        }
        for (position, limb) in value.limbs_le().iter().rev().enumerate() {
            self.tick()?;
            use std::fmt::Write;
            if position == 0 {
                write!(&mut spelling, "{limb:x}").expect("String write");
            } else {
                write!(&mut spelling, "{limb:016x}").expect("String write");
            }
        }
        Ok(LiteralPattern {
            value: Value::Nat(NatLit::from_limbs_le(value.limbs_le().to_vec())),
            syntax: Cow::Owned(Syntax::node(
                Name::from_components(["num"]),
                vec![atom(&spelling)],
            )),
        })
    }

    /// The comparison of a numeral pattern's test node for its subject's type:
    /// `Nat.beq` for a natural number, a decided equation for the other types
    /// whose numerals are match values at the pin (`isMatchValue`,
    /// `Lean/Meta/Match/Value.lean`).
    pub(in crate::source) fn numeral_pattern_test<'s>(
        &mut self,
        syntax: &'s Syntax,
    ) -> Result<Option<&'s Syntax>, NatDefinitionElabError> {
        if !is_numeral_pattern_test(syntax) {
            return Ok(None);
        }
        let [natural, decided] = expect_node(syntax, &numeral_test_kind(), 2, "numeral test")?
        else {
            return Err(invalid());
        };
        let parts = expect_node(natural, &parser_kind(&["Term", "app"]), 2, "numeral test")?;
        let [Syntax::Ident { val: subject, .. }, _] =
            expect_null_args(&parts[1], "numeral test operands")?
        else {
            return Err(invalid());
        };
        let Some(type_) = self
            .txn
            .lctx
            .find_by_user_name(subject)
            .map(|local| local.type_.clone())
        else {
            return Ok(Some(natural));
        };
        let type_ = self.whnf(&type_)?;
        let mut head = &type_;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        let valued = matches!(head.node(), ExprNode::Const { name, .. }
        if [
            "Int", "Fin", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "Float", "Float32",
        ]
        .iter()
        .any(|valued| *name == Name::from_components([*valued])));
        Ok(Some(if valued { decided } else { natural }))
    }

    /// Either prepare one constructor layer in place, or return a typed Boolean
    /// decision's ordered hit/miss matrices. No branch is selected by evaluating
    /// a user discriminant during elaboration.
    #[allow(clippy::type_complexity)]
    pub(super) fn literal_matrix_split<'a>(
        &mut self,
        matrix: &mut Matrix<'a>,
        subject: &Name,
        arena: &mut Vec<Pattern<'a>>,
    ) -> Result<Option<(Syntax, Matrix<'a>, Matrix<'a>)>, NatDefinitionElabError> {
        let mut selected = None;
        let mut constructors = matrix.recursive_root;
        let mut has_bind = false;
        let mut all_small_nat = true;
        for row in &matrix.rows {
            self.tick()?;
            match &arena[row.patterns[0]] {
                Pattern::Literal(literal) => {
                    selected.get_or_insert(row.patterns[0]);
                    if !matches!(
                        &literal.value,
                        Value::Nat(n) if n.limbs_le().is_empty()
                            || (n.limbs_le().len() == 1 && n.limbs_le()[0] <= 16)
                    ) {
                        all_small_nat = false;
                    }
                }
                Pattern::Constructor(_) => {
                    constructors = true;
                    all_small_nat = false;
                }
                Pattern::Bind(_) => {
                    has_bind = true;
                    all_small_nat = false;
                }
                Pattern::Named { .. } | Pattern::Typed { .. } => return Err(invalid()),
            }
        }
        let Some(selected) = selected else {
            return Ok(None);
        };
        // A column containing only small `Nat` literals with no fallback (e.g. `0` in
        // `eq_zero_of_add_eq_zero`, or `0` and `1` in `mod_two_eq_zero_or_one`)
        // must split `Nat` as constructors so the omitted `Nat.succ` branch exposes
        // its constructor refinement (`n + succ m = 0`, `succ (succ k) < 2`) to
        // impossible-branch discharge, matching Lean 4's `Match.lean` `toCtorIfLit`.
        if !has_bind && all_small_nat {
            constructors = true;
        }
        let Pattern::Literal(literal) = &arena[selected] else {
            unreachable!()
        };
        let value = literal.value.clone();
        let syntax = self.copy_pattern_syntax(&literal.syntax)?;
        // A mixed-typed literal column must not become a silently dead branch.
        for row in &matrix.rows {
            self.tick()?;
            if let Pattern::Literal(other) = &arena[row.patterns[0]]
                && std::mem::discriminant(&value) != std::mem::discriminant(&other.value)
            {
                return Err(invalid());
            }
        }
        if constructors {
            if !matches!(value, Value::Nat(_)) {
                return Err(invalid());
            }
            let has_offset_succ = matrix.rows.iter().any(|row| {
                matches!(
                    &arena[row.patterns[0]],
                    Pattern::Constructor(ctor)
                        if ctor.form == PatternForm::NatOffset
                            && ctor.head.name == Name::from_components(["Nat", "succ"])
                )
            });
            let mut expanded = HashMap::new();
            for row in &mut matrix.rows {
                self.tick()?;
                let pattern = row.patterns[0];
                if let Some(index) = expanded.get(&pattern) {
                    row.patterns[0] = *index;
                    continue;
                }
                let Pattern::Literal(LiteralPattern {
                    value: Value::Nat(number),
                    ..
                }) = &arena[pattern]
                else {
                    continue;
                };
                let zero = number.limbs_le().is_empty();
                let fields = if zero {
                    Vec::new()
                } else {
                    let predecessor = self.compact_predecessor(number)?;
                    let index = arena.len();
                    arena.push(Pattern::Literal(predecessor));
                    vec![index]
                };
                let name = Name::from_components(["Nat", if zero { "zero" } else { "succ" }]);
                let index = arena.len();
                arena.push(Pattern::Constructor(Constructor {
                    head: Head {
                        relative: false,
                        name: name.clone(),
                    },
                    syntax: Cow::Owned(identifier(name)),
                    labels: vec![None; fields.len()],
                    fields,
                    ellipsis: false,
                    record: false,
                    form: if zero || has_offset_succ {
                        PatternForm::NatOffset
                    } else {
                        PatternForm::Plain
                    },
                }));
                expanded.insert(pattern, index);
                row.patterns[0] = index;
            }
            return Ok(None);
        }
        let mut hit = Vec::new();
        let mut miss = Vec::new();
        for row in &matrix.rows {
            self.tick()?;
            let mut accepted = row.clone();
            match &arena[accepted.patterns.remove(0)] {
                Pattern::Literal(other) => {
                    if self.same_pattern_literal(&value, &other.value)? {
                        accepted.matched.push(subject.clone());
                        hit.push(accepted);
                    } else {
                        miss.push(row.clone());
                    }
                }
                Pattern::Bind(name) => {
                    if let Some(name) = name {
                        accepted.bindings.push((name.clone(), subject.clone()));
                    }
                    hit.push(accepted);
                    miss.push(row.clone());
                }
                Pattern::Constructor(_) | Pattern::Named { .. } | Pattern::Typed { .. } => {
                    return Err(invalid());
                }
            }
        }
        // Nat and String are infinite domains. Keep an empty miss matrix as
        // an explicit missing-case obligation, not a chosen result. Only the
        // typed outer constructor match can establish that its entire fallback
        // is unreachable (relative constructor names have no family here).
        // A reachable miss still refuses even for a closed discriminant.
        let application = |function, arguments| {
            Syntax::node(
                parser_kind(&["Term", "app"]),
                vec![function, null(arguments)],
            )
        };
        // This operand is already decoded, including compact predecessors
        // created while splitting Nat constructors. It is compiler input now,
        // not a new source literal eligible for another macro expansion.
        let syntax = Syntax::node(
            parser_kind(&["Term", "flnPreparedPatternLiteral"]),
            vec![syntax],
        );
        let operands = vec![identifier(subject.clone()), syntax];
        // CaseValues.caseValue at the pin uses decidable propositional
        // equality. BEq need not agree with equality, and the synthetic
        // seed's String.decEq has only an opaque Bool-valued signature.
        // Neither justifies value-pattern semantics. Ordinary elaboration
        // must synthesize Decidable (Eq x value) in the admitted environment;
        // no instance or kernel rule is installed here. The globals cannot
        // be captured by local or namespace binders.
        let global = |leaf| identifier(Name::from_components(["_root_", leaf]));
        let decided = application(
            identifier(Name::from_components(["_root_", "Decidable", "decide"])),
            vec![application(global("Eq"), operands.clone())],
        );
        let test = if matches!(value, Value::Nat(_)) {
            // A numeral's type is the subject's, which is known only when the
            // match is elaborated: `numeral_pattern_test` chooses there.
            let natural = application(identifier(Name::from_components(["Nat", "beq"])), operands);
            Syntax::node(numeral_test_kind(), vec![natural, decided])
        } else {
            decided
        };
        let mut miss_subjects = vec![subject.clone()];
        miss_subjects.extend(matrix.subjects.iter().cloned());
        Ok(Some((
            test,
            Matrix {
                recursive_root: false,
                subjects: matrix.subjects.clone(),
                rows: hit,
            },
            Matrix {
                recursive_root: false,
                subjects: miss_subjects,
                rows: miss,
            },
        )))
    }
}
