//! Native omega frontend. Logical cases and arithmetic normalization construct
//! ordinary proof terms; only the enclosing declaration admission checks them.
mod normalize;
mod replay;

use super::*;
use crate::arithmetic::{OmegaLimits, OmegaResource};
use fln_bignum::int::BigInt;
use fln_env::constants::ConstantInfo;
pub(super) use normalize::{Binary, custom_operation, small_arithmetic, small_numeral};
use replay::{apply, constant, integer, resource};
use std::collections::{HashSet, VecDeque};

#[derive(Clone, Copy)]
pub(super) enum Relation {
    Le,
    Lt,
    Eq,
    Ne,
}
#[derive(Clone)]
pub(super) struct Comparison {
    pub(super) relation: Relation,
    natural: bool,
    pub(super) left: Expr,
    pub(super) right: Expr,
}
#[derive(Clone)]
struct Facts {
    pending: VecDeque<(Expr, Expr)>,
    disjunctions: VecDeque<(Expr, Expr, Expr)>,
    processed: HashSet<Expr>,
    subtractions: HashSet<Expr>,
    /// `Fin.val n i` atoms whose bound `i < n` is already a fact.
    fins: HashSet<Expr>,
    /// `min`/`max`/`ite` atoms over `Nat`/`Int` whose branch dichotomy is already queued.
    conditionals: HashSet<Expr>,
    /// `Int.natAbs a` atoms whose bounds and dichotomy are already queued.
    nat_abs: HashSet<Expr>,
    /// `Int.toNat a` atoms whose `max a 0` equality is already queued.
    to_nats: HashSet<Expr>,
    linear: Vec<(Expr, Expr)>,
    checked_linear_len: usize,
}
impl Facts {
    fn new(pending: VecDeque<(Expr, Expr)>) -> Self {
        Self {
            pending,
            disjunctions: VecDeque::new(),
            processed: HashSet::new(),
            subtractions: HashSet::new(),
            fins: HashSet::new(),
            conditionals: HashSet::new(),
            nat_abs: HashSet::new(),
            to_nats: HashSet::new(),
            linear: Vec::new(),
            checked_linear_len: 0,
        }
    }
    fn push(&mut self, proposition: Expr, evidence: Expr) -> Result<(), NatDefinitionElabError> {
        let size = self.pending.len().saturating_add(self.processed.len());
        if size >= OmegaLimits::default().max_rows {
            return Err(resource(
                OmegaResource::Rows,
                OmegaLimits::default().max_rows,
                size + 1,
            ));
        }
        self.pending
            .try_reserve(1)
            .map_err(|_| resource(OmegaResource::Allocation, 0, 1))?;
        self.pending.push_back((proposition, evidence));
        Ok(())
    }
}
fn is_constant(expr: &Expr, name: &str) -> bool {
    matches!(strip_mdata(expr).node(), ExprNode::Const { name: found, .. }
        if found == &Name::from_components(name.split('.')))
}
fn application(expr: &Expr) -> Option<(Name, Vec<Expr>)> {
    let mut head = expr;
    let mut arguments = Vec::new();
    loop {
        match head.node() {
            ExprNode::App { f, a } => {
                if arguments.len() >= 8 {
                    return None;
                }
                arguments.push(a.clone());
                head = f;
            }
            ExprNode::MData { expr, .. } => head = expr,
            ExprNode::Const { name, .. } => {
                arguments.reverse();
                return Some((name.clone(), arguments));
            }
            _ => return None,
        }
    }
}
fn unary(expr: &Expr, name: &str) -> Option<Expr> {
    let (head, arguments) = application(expr)?;
    (head == Name::from_components(name.split('.')) && arguments.len() == 1)
        .then(|| arguments[0].clone())
}
fn binary(expr: &Expr, name: &str) -> Option<(Expr, Expr)> {
    let (head, arguments) = application(expr)?;
    (head == Name::from_components(name.split('.')) && arguments.len() == 2)
        .then(|| (arguments[0].clone(), arguments[1].clone()))
}
fn not(proposition: Expr) -> Expr {
    apply(constant("Not"), [proposition])
}
fn and(left: Expr, right: Expr) -> Expr {
    apply(constant("And"), [left, right])
}
fn or(left: Expr, right: Expr) -> Expr {
    apply(constant("Or"), [left, right])
}
fn negated(proposition: &Expr) -> Option<Expr> {
    unary(proposition, "Not").or_else(|| match proposition.node() {
        ExprNode::ForallE {
            binder_type, body, ..
        } if is_constant(body, "False") => Some(binder_type.clone()),
        _ => None,
    })
}
fn implication(proposition: &Expr) -> Option<(Expr, Expr)> {
    match proposition.node() {
        ExprNode::ForallE {
            binder_type, body, ..
        } if !body.has_loose_bvars() => Some((binder_type.clone(), body.clone())),
        _ => None,
    }
}
fn domain(natural: bool) -> Expr {
    constant(if natural { "Nat" } else { "Int" })
}
fn relation_expression(comparison: &Comparison) -> Expr {
    let name = match (comparison.natural, comparison.relation) {
        (true, Relation::Le) => "Nat.le",
        (false, Relation::Le) => "Int.le",
        (true, Relation::Lt) => "Nat.lt",
        (false, Relation::Lt) => "Int.lt",
        (_, Relation::Eq) => "Eq",
        (_, Relation::Ne) => "Ne",
    };
    if matches!(comparison.relation, Relation::Eq | Relation::Ne) {
        apply(
            Expr::const_(Name::from_components([name]), vec![Level::one()]),
            [
                domain(comparison.natural),
                comparison.left.clone(),
                comparison.right.clone(),
            ],
        )
    } else {
        apply(
            constant(name),
            [comparison.left.clone(), comparison.right.clone()],
        )
    }
}
pub(super) fn comparison(proposition: &Expr) -> Option<Comparison> {
    // Grind's abbreviation reduction exposes a class field as a projection
    // even when the dictionary itself stays semireducible. Recognize only the
    // pinned arithmetic dictionaries: an arbitrary LE/LT instance need not
    // express the natural or integer ordering.
    let mut projected_head = proposition;
    let mut projected_arguments = Vec::new();
    loop {
        match projected_head.node() {
            ExprNode::App { f, a } if projected_arguments.len() < 2 => {
                projected_arguments.push(a);
                projected_head = f;
            }
            ExprNode::MData { expr, .. } => projected_head = expr,
            _ => break,
        }
    }
    if let ExprNode::Proj {
        struct_name,
        idx: 0,
        expr: dictionary,
    } = projected_head.node()
        && projected_arguments.len() == 2
    {
        for (natural, le, lt) in [
            (true, "instLENat", "instLTNat"),
            (false, "Int.instLEInt", "Int.instLTInt"),
        ] {
            let relation = if *struct_name == Name::from_components(["LE"])
                && is_constant(dictionary, le)
            {
                Some(Relation::Le)
            } else if *struct_name == Name::from_components(["LT"]) && is_constant(dictionary, lt) {
                Some(Relation::Lt)
            } else {
                None
            };
            if let Some(relation) = relation {
                return Some(Comparison {
                    relation,
                    natural,
                    left: projected_arguments[1].clone(),
                    right: projected_arguments[0].clone(),
                });
            }
        }
    }
    let (head, arguments) = application(proposition)?;
    for (natural, prefix, le, lt) in [
        (true, "Nat", "instLENat", "instLTNat"),
        (false, "Int", "Int.instLEInt", "Int.instLTInt"),
    ] {
        if arguments.len() == 2 {
            let relation = if head == Name::from_components([prefix, "le"]) {
                Some(Relation::Le)
            } else if head == Name::from_components([prefix, "lt"]) {
                Some(Relation::Lt)
            } else {
                None
            };
            if let Some(relation) = relation {
                return Some(Comparison {
                    relation,
                    natural,
                    left: arguments[0].clone(),
                    right: arguments[1].clone(),
                });
            }
        }
        if arguments.len() == 3 && is_constant(&arguments[0], prefix) {
            let relation = if head == Name::from_components(["Eq"]) {
                Some(Relation::Eq)
            } else if head == Name::from_components(["Ne"]) {
                Some(Relation::Ne)
            } else {
                None
            };
            if let Some(relation) = relation {
                return Some(Comparison {
                    relation,
                    natural,
                    left: arguments[1].clone(),
                    right: arguments[2].clone(),
                });
            }
        }
        if arguments.len() == 4 && is_constant(&arguments[0], prefix) {
            for (field, relation, dictionary, reverse) in [
                ("LE.le", Relation::Le, le, false),
                ("LT.lt", Relation::Lt, lt, false),
                ("GE.ge", Relation::Le, le, true),
                ("GT.gt", Relation::Lt, lt, true),
            ] {
                if head == Name::from_components(field.split('.'))
                    && is_constant(&arguments[1], dictionary)
                {
                    let (left, right) = if reverse {
                        (&arguments[3], &arguments[2])
                    } else {
                        (&arguments[2], &arguments[3])
                    };
                    return Some(Comparison {
                        relation,
                        natural,
                        left: left.clone(),
                        right: right.clone(),
                    });
                }
            }
        }
    }
    None
}

enum ConditionalKind {
    Ite,
    Min { natural: bool, x: Expr, y: Expr },
    Max { natural: bool, x: Expr, y: Expr },
}

struct OmegaConditional {
    alpha: Expr,
    cond: Expr,
    dec: Expr,
    then_val: Expr,
    else_val: Expr,
    kind: ConditionalKind,
}

/// Extract `(α, c, d, t, e)` from a `Nat`/`Int` conditional (`ite`, `min`, or `max`)
/// whose definition is definitionally equal to `@ite.{1} α c d t e`.
fn omega_conditional_parts(expr: &Expr) -> Option<OmegaConditional> {
    let make_minmax = |natural: bool, is_max: bool, x: &Expr, y: &Expr| {
        let (alpha, le_inst, dec_le) = if natural {
            (
                constant("Nat"),
                constant("instLENat"),
                constant("Nat.decLe"),
            )
        } else {
            (
                constant("Int"),
                constant("Int.instLEInt"),
                constant("Int.decLe"),
            )
        };
        let cond = apply(
            Expr::const_(Name::from_components(["LE", "le"]), vec![Level::zero()]),
            [alpha.clone(), le_inst, x.clone(), y.clone()],
        );
        let dec = apply(dec_le, [x.clone(), y.clone()]);
        let (then_val, else_val, kind) = if is_max {
            (
                y.clone(),
                x.clone(),
                ConditionalKind::Max {
                    natural,
                    x: x.clone(),
                    y: y.clone(),
                },
            )
        } else {
            (
                x.clone(),
                y.clone(),
                ConditionalKind::Min {
                    natural,
                    x: x.clone(),
                    y: y.clone(),
                },
            )
        };
        OmegaConditional {
            alpha,
            cond,
            dec,
            then_val,
            else_val,
            kind,
        }
    };

    // Handle projected `Min.0 inst x y` / `Max.0 inst x y` if already reduced past the class proj.
    let mut projected_head = expr;
    let mut projected_arguments = Vec::new();
    loop {
        match projected_head.node() {
            ExprNode::App { f, a } if projected_arguments.len() < 2 => {
                projected_arguments.push(a);
                projected_head = f;
            }
            ExprNode::MData { expr, .. } => projected_head = expr,
            _ => break,
        }
    }
    if let ExprNode::Proj {
        struct_name,
        idx: 0,
        expr: dictionary,
    } = projected_head.node()
        && projected_arguments.len() == 2
    {
        let (x, y) = (projected_arguments[1], projected_arguments[0]);
        if *struct_name == Name::from_components(["Min"]) {
            if is_constant(dictionary, "instMinNat") {
                return Some(make_minmax(true, false, x, y));
            }
            if is_constant(dictionary, "Int.instMin") {
                return Some(make_minmax(false, false, x, y));
            }
        } else if *struct_name == Name::from_components(["Max"]) {
            if is_constant(dictionary, "Nat.instMax") {
                return Some(make_minmax(true, true, x, y));
            }
            if is_constant(dictionary, "Int.instMax") {
                return Some(make_minmax(false, true, x, y));
            }
        }
    }

    let (head, arguments) = application(expr)?;
    if head == Name::from_components(["ite"])
        && arguments.len() == 5
        && (is_constant(&arguments[0], "Nat") || is_constant(&arguments[0], "Int"))
    {
        return Some(OmegaConditional {
            alpha: arguments[0].clone(),
            cond: arguments[1].clone(),
            dec: arguments[2].clone(),
            then_val: arguments[3].clone(),
            else_val: arguments[4].clone(),
            kind: ConditionalKind::Ite,
        });
    }
    if arguments.len() == 2 {
        if head == Name::from_components(["Nat", "min"]) {
            return Some(make_minmax(true, false, &arguments[0], &arguments[1]));
        }
        if head == Name::from_components(["Nat", "max"]) {
            return Some(make_minmax(true, true, &arguments[0], &arguments[1]));
        }
        if head == Name::from_components(["Int", "min"]) {
            return Some(make_minmax(false, false, &arguments[0], &arguments[1]));
        }
        if head == Name::from_components(["Int", "max"]) {
            return Some(make_minmax(false, true, &arguments[0], &arguments[1]));
        }
    }
    if arguments.len() == 4 {
        let is_nat = is_constant(&arguments[0], "Nat");
        let is_int = is_constant(&arguments[0], "Int");
        if !is_nat && !is_int {
            return None;
        }
        if head == Name::from_components(["Min", "min"]) {
            let valid = (is_nat && is_constant(&arguments[1], "instMinNat"))
                || (is_int && is_constant(&arguments[1], "Int.instMin"));
            if valid {
                return Some(make_minmax(is_nat, false, &arguments[2], &arguments[3]));
            }
        } else if head == Name::from_components(["Max", "max"]) {
            let valid = (is_nat && is_constant(&arguments[1], "Nat.instMax"))
                || (is_int && is_constant(&arguments[1], "Int.instMax"));
            if valid {
                return Some(make_minmax(is_nat, true, &arguments[2], &arguments[3]));
            }
        }
    }
    None
}

/// Inspect linear rows `(rhs - lhs ≥ 0)` and classify each top-level additive atom's
/// polarity (`pos`, `neg`, strict `<`, equality `=`) so `omega_refute` prioritizes
/// dichotomies that actually bound active variables instead of splitting irrelevant terms.
struct LinearPolarity {
    pos: HashSet<Expr>,
    neg: HashSet<Expr>,
    strict_pos: HashSet<Expr>,
    strict_neg: HashSet<Expr>,
    in_eq: HashSet<Expr>,
}

fn is_int_literal(expr: &Expr) -> Option<u64> {
    if let Some(n) = small_numeral(expr) {
        return Some(n);
    }
    if let Some(inner) = unary(expr, "Int.ofNat") {
        return small_numeral(&inner);
    }
    None
}

fn collect_additive_atoms(
    expr: &Expr,
    positive: bool,
    pos: &mut HashSet<Expr>,
    neg: &mut HashSet<Expr>,
) {
    let mut stack = vec![(expr.clone(), positive)];
    while let Some((cur, sign)) = stack.pop() {
        if let Some((op, l, r)) = normalize::binary_expression(&cur, "Int") {
            match op {
                Binary::Add => {
                    stack.push((l, sign));
                    stack.push((r, sign));
                    continue;
                }
                Binary::Sub => {
                    stack.push((l, sign));
                    stack.push((r, !sign));
                    continue;
                }
                _ => {}
            }
        }
        if let Some(inner) = unary(&cur, "Int.neg") {
            stack.push((inner, !sign));
            continue;
        }
        if let Some((head, args)) = application(&cur)
            && head == Name::from_components(["Neg", "neg"])
            && args.len() == 3
        {
            stack.push((args[2].clone(), !sign));
            continue;
        }
        if is_int_literal(&cur).is_some() {
            continue;
        }
        if sign {
            pos.insert(cur);
        } else {
            neg.insert(cur);
        }
    }
}

fn linear_polarity(rows: &[(Expr, Expr)]) -> LinearPolarity {
    let mut pos = HashSet::new();
    let mut neg = HashSet::new();
    let mut strict_pos = HashSet::new();
    let mut strict_neg = HashSet::new();
    let mut in_eq = HashSet::new();
    let mut pairs: HashSet<(Expr, Expr)> = HashSet::new();
    for (term, _) in rows {
        if let Some((Binary::Sub, rhs, lhs)) = normalize::binary_expression(term, "Int") {
            let is_strict = matches!(
                normalize::binary_expression(&lhs, "Int"),
                Some((Binary::Add, _, ref c)) if is_int_literal(c) == Some(1)
            );
            let mut row_pos = HashSet::new();
            let mut row_neg = HashSet::new();
            collect_additive_atoms(&rhs, true, &mut row_pos, &mut row_neg);
            collect_additive_atoms(&lhs, false, &mut row_pos, &mut row_neg);
            if is_strict {
                strict_pos.extend(row_pos.iter().cloned());
                strict_neg.extend(row_neg.iter().cloned());
            } else if pairs.contains(&(lhs.clone(), rhs.clone())) {
                in_eq.extend(row_pos.iter().cloned());
                in_eq.extend(row_neg.iter().cloned());
            } else {
                pairs.insert((rhs, lhs));
            }
            pos.extend(row_pos);
            neg.extend(row_neg);
        }
    }
    LinearPolarity {
        pos,
        neg,
        strict_pos,
        strict_neg,
        in_eq,
    }
}

fn disjunction_priority(left: &Expr, right: &Expr, pol: &LinearPolarity) -> u8 {
    if comparison(left).is_some() && comparison(right).is_some() {
        return 0;
    }
    if let Some((_, eq_part)) = binary(left, "And")
        && let Some(c) = comparison(&eq_part)
        && matches!(c.relation, Relation::Eq)
    {
        if !c.natural
            && let Some(inner) = unary(&c.left, "Int.ofNat")
            && let Some((sub_l, sub_r)) = normalize::nat_subtraction(&inner)
        {
            if pol.strict_pos.contains(&c.left)
                || pol.strict_neg.contains(&c.left)
                || pol.in_eq.contains(&c.left)
            {
                return 1;
            }
            let cast_l = apply(constant("Int.ofNat"), [sub_l]);
            let cast_r = apply(constant("Int.ofNat"), [sub_r]);
            if pol.in_eq.contains(&cast_l) || pol.in_eq.contains(&cast_r) {
                return 3;
            }
            if pol.pos.contains(&c.left) || pol.neg.contains(&c.left) {
                return 4;
            }
            return 5;
        }
        if let Some(cond_info) = omega_conditional_parts(&c.left) {
            let atom = if c.natural {
                apply(constant("Int.ofNat"), [c.left])
            } else {
                c.left
            };
            match cond_info.kind {
                ConditionalKind::Min { .. } => {
                    // Non-branching `min ≤ x` and `min ≤ y` already supply upper bounds,
                    // so `D_min` is needed when `min` has a strict upper bound (`min < ...`),
                    // is purely negatively bounded, or is equated.
                    if pol.strict_neg.contains(&atom)
                        || (pol.neg.contains(&atom) && !pol.pos.contains(&atom))
                    {
                        return 2;
                    }
                    if pol.in_eq.contains(&atom) {
                        return 3;
                    }
                    return 6;
                }
                ConditionalKind::Max { .. } => {
                    // Non-branching `x ≤ max` and `y ≤ max` already supply lower bounds,
                    // so `D_max` is needed when `max` has a strict lower bound (`... < max`),
                    // is purely positively bounded, or is equated.
                    if pol.strict_pos.contains(&atom)
                        || (pol.pos.contains(&atom) && !pol.neg.contains(&atom))
                    {
                        return 2;
                    }
                    if pol.in_eq.contains(&atom) {
                        return 3;
                    }
                    return 6;
                }
                ConditionalKind::Ite => {
                    if pol.strict_pos.contains(&atom)
                        || pol.strict_neg.contains(&atom)
                        || pol.in_eq.contains(&atom)
                    {
                        return 2;
                    }
                    return 5;
                }
            }
        }
    }
    5
}

fn select_disjunction(facts: &mut Facts) -> (Expr, Expr, Expr) {
    if facts.disjunctions.len() <= 1 {
        return facts
            .disjunctions
            .pop_front()
            .expect("checked non-empty disjunctions");
    }
    let pol = linear_polarity(&facts.linear);
    let mut best_index = 0;
    let mut best_score = u8::MAX;
    for (index, (left, right, _)) in facts.disjunctions.iter().enumerate() {
        let score = disjunction_priority(left, right, &pol);
        if score < best_score {
            best_score = score;
            best_index = index;
            if score == 0 {
                break;
            }
        }
    }
    facts
        .disjunctions
        .remove(best_index)
        .expect("selected disjunction index in bounds")
}

fn strip_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

/// Decompose a `Nat` expression `e` into `(base, offset)` where `e` is
/// definitionally `Nat.succ^offset base` (`offset <= 8`), peeling only
/// right-hand `Nat.succ` and `Nat` addition of small numerals (never `k + e`,
/// which is not definitionally `Nat.succ^k e`).
fn nat_defeq_offset(expr: &Expr) -> (Expr, u32) {
    const MAX_OFFSET: u32 = 8;
    let mut current = strip_mdata(expr).clone();
    let mut offset = 0u32;
    loop {
        if let Some(inner) = unary(&current, "Nat.succ")
            && offset < MAX_OFFSET
        {
            current = strip_mdata(&inner).clone();
            offset += 1;
            continue;
        }
        if let Some((Binary::Add, left, right)) = normalize::binary_expression(&current, "Nat")
            && let Some(k) = small_numeral(strip_mdata(&right))
            && let Ok(k32) = u32::try_from(k)
            && offset.saturating_add(k32) <= MAX_OFFSET
        {
            current = strip_mdata(&left).clone();
            offset += k32;
            continue;
        }
        break;
    }
    (current, offset)
}

fn nat_succ_chain(mut base: Expr, count: u32) -> Expr {
    for _ in 0..count {
        base = apply(constant("Nat.succ"), [base]);
    }
    base
}

fn nat_le_step_chain(lhs: &Expr, rhs_base: &Expr, from_k: u32, to_k: u32, mut proof: Expr) -> Expr {
    let mut cur_rhs = nat_succ_chain(rhs_base.clone(), from_k);
    for _ in from_k..to_k {
        proof = apply(
            constant("Nat.le.step"),
            [lhs.clone(), cur_rhs.clone(), proof],
        );
        cur_rhs = apply(constant("Nat.succ"), [cur_rhs]);
    }
    proof
}

impl Context {
    fn omega_proposition(&mut self, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let mut value = self.instantiate(value)?;
        while let ExprNode::MData { expr, .. } = value.node() {
            self.tick()?;
            value = expr.clone();
        }
        if comparison(&value).is_some()
            || negated(&value).is_some()
            || binary(&value, "And").is_some()
            || binary(&value, "Or").is_some()
            || binary(&value, "Iff").is_some()
            || matches!(value.node(), ExprNode::ForallE { .. })
        {
            return Ok(value);
        }
        self.reduce_source_head(&value, UnificationTransparency::Abbreviations, true)
    }

    fn omega_is_proposition(&mut self, value: &Expr) -> Result<bool, NatDefinitionElabError> {
        let Some(type_) = self.known_type(value)? else {
            return Ok(false);
        };
        // Imported and local types can retain raw imax levels. As in the pin's
        // Meta.isProp, an implication is a proposition when that level is
        // always zero, even if it is not the literal Zero constructor.
        Ok(matches!(self.whnf(&type_)?.node(), ExprNode::Sort { level } if level.is_always_zero()))
    }

    /// A failed ordinary synthesis attempt must leave no instance hole behind.
    /// Resource and cancellation errors are never caught by this fallback.
    fn omega_decidable(
        &mut self,
        proposition: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let saved = self.clone();
        match self.decision_dictionary(proposition) {
            Ok(dictionary) => Ok((dictionary, false)),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::InstanceSynthesisRequired(_),
            )) => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = saved;
                self.txn.budget.heartbeats_consumed = spent;
                let name = Name::from_components(["Classical", "propDecidable"]);
                if !self.txn.env.contains(&name) {
                    return Err(error(TacticError::ArithmeticUnsupported));
                }
                Ok((
                    apply(constant("Classical.propDecidable"), [proposition.clone()]),
                    true,
                ))
            }
            Err(problem) => Err(problem),
        }
    }

    pub(super) fn omega_proof_goal(
        &mut self,
        mut goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        // The pin tries assumption once before falseOrByContra introduces binders.
        if let Some(proof) = self.matching_assumption(&goal)? {
            return self.close_proof_goal(goal, proof);
        }
        loop {
            self.tick()?;
            let mut raw = self.instantiate(&goal.target)?;
            while let ExprNode::MData { expr, .. } = raw.node() {
                self.tick()?;
                raw = expr.clone();
            }
            // Expose head lets before predicate recognition: a general head
            // reduction would continue into the arithmetic relation itself.
            let mut peek = raw.clone();
            loop {
                self.tick()?;
                match peek.node() {
                    ExprNode::LetE { body, value, .. } => {
                        peek = self.substitute(body, value)?;
                    }
                    ExprNode::MData { expr, .. } => peek = expr.clone(),
                    _ => break,
                }
            }
            let target = self.omega_proposition(&peek)?;
            let binder = matches!(target.node(), ExprNode::ForallE { .. })
                || unary(&target, "Not").is_some()
                || comparison(&target).is_some_and(|c| matches!(c.relation, Relation::Ne));
            // Like falseOrByContra, inspect the reduced head but introduce from
            // the original goal when a let precedes a binder. Its local value
            // must remain opaque inside divisors. A let ending in a proposition
            // is zeta-substituted instead, with conversion against the original
            // goal still checked when close_proof_goal assigns its metavariable.
            goal.target = if binder && matches!(raw.node(), ExprNode::LetE { .. }) {
                raw
            } else {
                target
            };
            if !binder {
                break;
            }
            let name = self.fresh_name()?;
            self.introduce_proof_binder(&mut goal, name)?;
            goal.lctx = self.txn.lctx.clone();
        }
        goal.target = self.instantiate(&goal.target)?;
        self.require_resolved(std::slice::from_ref(&goal.target))?;
        if !self.omega_is_proposition(&goal.target)? {
            return Err(error(TacticError::ExpectedProposition));
        }
        let locals = self.txn.lctx.decls().to_vec();
        let mut pending = VecDeque::new();
        for local in locals {
            self.tick()?;
            if self.is_matrix_hypothesis(&local) || !self.omega_is_proposition(&local.type_)? {
                continue;
            }
            pending.push_back((local.type_, Expr::fvar(local.id)));
        }
        if let Some(proof) = self.try_direct_nat_omega_proof(&goal.target, &pending)? {
            return self.close_proof_goal(goal, proof);
        }
        let value = self.omega_proof_from_facts(&goal.target, pending)?;
        self.close_proof_goal(goal, value)
    }

    /// Construct a direct kernel-checked `Nat` order proof for elementary
    /// one-step goals (`a ≤ a + k`, `a < a + (k + 1)`, `0 ≤ a`, `0 < a + 1`,
    /// `h : a < b ⊢ a < b + k`, `h : a ≤ b ⊢ a ≤ b + k`, `h : a < b ⊢ a ≤ b + k`,
    /// `h : a < b + 1 ⊢ a ≤ b`) before falling back to `Decidable.byContradiction`
    /// and `Lean.Omega.IntList` certificate replay.
    fn try_direct_nat_omega_proof(
        &mut self,
        target: &Expr,
        pending: &VecDeque<(Expr, Expr)>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(goal_cmp) = comparison(target) else {
            return Ok(None);
        };
        if !goal_cmp.natural || !matches!(goal_cmp.relation, Relation::Le | Relation::Lt) {
            return Ok(None);
        }
        if !matches!(
            self.txn
                .env
                .find(&Name::from_components(["Nat", "le", "refl"])),
            Some(ConstantInfo::Ctor(_))
        ) || !matches!(
            self.txn
                .env
                .find(&Name::from_components(["Nat", "le", "step"])),
            Some(ConstantInfo::Ctor(_))
        ) || !matches!(
            self.txn.env.find(&Name::from_components(["Nat", "succ"])),
            Some(ConstantInfo::Ctor(_))
        ) {
            return Ok(None);
        }
        let (lhs_base, mut lhs_k) = nat_defeq_offset(&goal_cmp.left);
        let (rhs_base, rhs_k) = nat_defeq_offset(&goal_cmp.right);
        if matches!(goal_cmp.relation, Relation::Lt) {
            lhs_k = lhs_k.saturating_add(1);
        }
        // `0 ≤ rhs` -> `Nat.zero_le rhs`.
        if lhs_k == 0
            && small_numeral(&lhs_base) == Some(0)
            && self
                .txn
                .env
                .contains(&Name::from_components(["Nat", "zero_le"]))
        {
            return Ok(Some(apply(constant("Nat.zero_le"), [goal_cmp.right])));
        }
        // `0 < rhs_base + (k + 1)` -> `Nat.succ_pos (Nat.succ^k rhs_base)`.
        if lhs_k == 1
            && rhs_k >= 1
            && small_numeral(&lhs_base) == Some(0)
            && self
                .txn
                .env
                .contains(&Name::from_components(["Nat", "succ_pos"]))
        {
            return Ok(Some(apply(
                constant("Nat.succ_pos"),
                [nat_succ_chain(rhs_base, rhs_k - 1)],
            )));
        }
        // `base + lhs_k ≤ base + rhs_k` (`lhs_k ≤ rhs_k`) -> `Nat.le.step^(rhs_k - lhs_k) (Nat.le.refl _)`.
        if lhs_base.is_alpha_equiv(&rhs_base) && lhs_k <= rhs_k {
            let lhs_expr = nat_succ_chain(lhs_base.clone(), lhs_k);
            let base_proof = apply(constant("Nat.le.refl"), [lhs_expr.clone()]);
            return Ok(Some(nat_le_step_chain(
                &lhs_expr, &rhs_base, lhs_k, rhs_k, base_proof,
            )));
        }
        // Single matching `Nat` order hypothesis in context.
        for (hyp_ty, hyp_proof) in pending {
            self.tick()?;
            let hyp_ty = self.instantiate(hyp_ty)?;
            let Some(hyp_cmp) = comparison(&hyp_ty) else {
                continue;
            };
            if !hyp_cmp.natural || !matches!(hyp_cmp.relation, Relation::Le | Relation::Lt) {
                continue;
            }
            let (h_lhs_base, mut h_lhs_k) = nat_defeq_offset(&hyp_cmp.left);
            let (h_rhs_base, h_rhs_k) = nat_defeq_offset(&hyp_cmp.right);
            if matches!(hyp_cmp.relation, Relation::Lt) {
                h_lhs_k = h_lhs_k.saturating_add(1);
            }
            if !h_lhs_base.is_alpha_equiv(&lhs_base) || !h_rhs_base.is_alpha_equiv(&rhs_base) {
                continue;
            }
            if h_lhs_k == lhs_k && h_rhs_k <= rhs_k {
                let lhs_expr = nat_succ_chain(lhs_base, lhs_k);
                return Ok(Some(nat_le_step_chain(
                    &lhs_expr,
                    &rhs_base,
                    h_rhs_k,
                    rhs_k,
                    hyp_proof.clone(),
                )));
            }
            if h_lhs_k == lhs_k + 1
                && h_rhs_k == rhs_k + 1
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Nat", "le_of_succ_le_succ"]))
            {
                let n_expr = nat_succ_chain(lhs_base, lhs_k);
                let m_expr = nat_succ_chain(rhs_base, rhs_k);
                return Ok(Some(apply(
                    constant("Nat.le_of_succ_le_succ"),
                    [n_expr, m_expr, hyp_proof.clone()],
                )));
            }
            if h_lhs_k == lhs_k + 1
                && h_rhs_k <= rhs_k
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Nat", "le_of_succ_le"]))
            {
                let lhs_expr = nat_succ_chain(lhs_base, lhs_k);
                let h_rhs_expr = nat_succ_chain(rhs_base.clone(), h_rhs_k);
                let lifted = apply(
                    constant("Nat.le_of_succ_le"),
                    [lhs_expr.clone(), h_rhs_expr, hyp_proof.clone()],
                );
                return Ok(Some(nat_le_step_chain(
                    &lhs_expr, &rhs_base, h_rhs_k, rhs_k, lifted,
                )));
            }
        }
        Ok(None)
    }

    /// The arithmetic theory hook consumes only Nat/Int comparisons, including
    /// their negations. Propositional search and quantified instantiation belong
    /// to the caller; in particular this does not unfold arbitrary definitions.
    pub(super) fn omega_arithmetic_proposition(
        &mut self,
        proposition: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let proposition = self.omega_proposition(proposition)?;
        if comparison(&proposition).is_some() {
            return Ok(true);
        }
        match negated(&proposition) {
            Some(inner) => Ok(comparison(&self.omega_proposition(&inner)?).is_some()),
            None => Ok(false),
        }
    }

    /// Produce an ordinary proof from explicitly supplied facts. This is shared
    /// by omega and grind's arithmetic hook: it cannot close a goal, publish a
    /// declaration, or turn a solver verdict into admission authority.
    pub(super) fn omega_proof_from_facts(
        &mut self,
        target: &Expr,
        mut pending: VecDeque<(Expr, Expr)>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut fuel = 256_usize;
        let value = if is_constant(target, "False") {
            self.omega_refute(Facts::new(pending), &mut fuel)?
        } else {
            let (dictionary, classical) = self.omega_decidable(target)?;
            let negative = not(target.clone());
            let saved = self.txn.lctx.clone();
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                id.0.clone(),
                negative.clone(),
                BinderInfo::Default,
            );
            pending.push_back((negative.clone(), Expr::fvar(id.clone())));
            let result = self.omega_refute(Facts::new(pending), &mut fuel);
            self.txn.lctx = saved;
            let body = result?
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let function = Expr::lam(id.0, negative, body, BinderInfo::Default);
            if classical {
                apply(
                    constant("Classical.byContradiction"),
                    [target.clone(), function],
                )
            } else {
                apply(
                    constant("Decidable.byContradiction"),
                    [target.clone(), dictionary, function],
                )
            }
        };
        Ok(value)
    }

    fn omega_scan_subtractions(
        &mut self,
        proposition: &Expr,
        facts: &mut Facts,
    ) -> Result<(), NatDefinitionElabError> {
        let mut pending = vec![proposition.clone()];
        let mut visited = HashSet::new();
        let mut deferred_subtractions = Vec::new();
        while let Some(value) = pending.pop() {
            self.tick()?;
            if !visited.insert(value.clone()) {
                continue;
            }
            if !value.has_loose_bvars()
                && let Some((left, right)) = normalize::nat_subtraction(&value)
            {
                if let Some((inner_left, inner_right)) = normalize::nat_subtraction(&left)
                    && self.txn.env.contains(&Name::from_components([
                        "Lean",
                        "Omega",
                        "Int",
                        "ofNat_sub_sub",
                    ]))
                {
                    let combined = normalize::standard_add("Nat", inner_right, right.clone());
                    pending.push(normalize::standard_sub("Nat", inner_left, combined));
                }
                let key = normalize::standard_sub("Nat", left.clone(), right.clone());
                if facts.subtractions.insert(key.clone()) {
                    let cast = |x| apply(constant("Int.ofNat"), [x]);
                    let linear =
                        normalize::standard_sub("Int", cast(left.clone()), cast(right.clone()));
                    let eq = |x, y| replay::equation(constant("Int"), x, y);
                    let proposition = or(
                        and(
                            apply(constant("Nat.le"), [right.clone(), left.clone()]),
                            eq(cast(key.clone()), linear),
                        ),
                        and(
                            apply(constant("Nat.lt"), [left.clone(), right.clone()]),
                            eq(cast(key), integer(&BigInt::zero())),
                        ),
                    );
                    deferred_subtractions.push((
                        proposition,
                        apply(
                            constant("Lean.Omega.Int.ofNat_sub_dichotomy"),
                            [left, right],
                        ),
                    ));
                }
            }
            // `min`/`max`/`ite` over `Nat` or `Int` reduces definitionally to
            // `@ite α c d t e`, so `Decidable.falseTrueCases` proves both the
            // non-branching `min`/`max` bounds (`min x y ≤ x`, `min x y ≤ y`,
            // `x ≤ max x y`, `y ≤ max x y`, matching `OmegaM.lean:226-229`) and
            // the branch dichotomy `(c ∧ v = t) ∨ (¬c ∧ v = e)` without extra lemmas.
            if !value.has_loose_bvars()
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Decidable", "falseTrueCases"]))
                && let Some(OmegaConditional {
                    alpha,
                    cond,
                    dec,
                    then_val,
                    else_val,
                    kind,
                }) = omega_conditional_parts(&value)
                && facts.conditionals.insert(value.clone())
            {
                let not_c = not(cond.clone());
                let eq_ty = |lhs: Expr, rhs: Expr| replay::equation(alpha.clone(), lhs, rhs);
                let d_bvar = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
                let ite_bvar = apply(
                    Expr::const_(Name::from_components(["ite"]), vec![Level::one()]),
                    [
                        alpha.clone(),
                        cond.clone(),
                        d_bvar,
                        then_val.clone(),
                        else_val.clone(),
                    ],
                );
                let h_bvar = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
                let is_max = matches!(kind, ConditionalKind::Max { .. });
                match kind {
                    ConditionalKind::Min { natural, x, y }
                    | ConditionalKind::Max { natural, x, y } => {
                        let (le_name, le_of_eq_name, le_of_lt_name, gt_of_not_le_name) = if natural
                        {
                            ("Nat.le", "Nat.le_of_eq", "Nat.le_of_lt", "Nat.gt_of_not_le")
                        } else {
                            (
                                "Int.le",
                                "Int.le_of_eq",
                                "Int.le_of_lt",
                                "Lean.Omega.Int.lt_of_not_le",
                            )
                        };
                        let has_bounds_lemmas = self
                            .txn
                            .env
                            .contains(&Name::from_components(le_of_eq_name.split('.')))
                            && self
                                .txn
                                .env
                                .contains(&Name::from_components(le_of_lt_name.split('.')))
                            && self
                                .txn
                                .env
                                .contains(&Name::from_components(gt_of_not_le_name.split('.')));
                        if has_bounds_lemmas {
                            let le_op = |lhs: Expr, rhs: Expr| apply(constant(le_name), [lhs, rhs]);
                            let le_refl = |v: Expr| {
                                apply(
                                    constant(le_of_eq_name),
                                    [
                                        v.clone(),
                                        v.clone(),
                                        apply(
                                            Expr::const_(
                                                Name::from_components(["Eq", "refl"]),
                                                vec![Level::one()],
                                            ),
                                            [alpha.clone(), v],
                                        ),
                                    ],
                                )
                            };
                            let y_le_x_of_not_le = apply(
                                constant(le_of_lt_name),
                                [
                                    y.clone(),
                                    x.clone(),
                                    apply(
                                        constant(gt_of_not_le_name),
                                        [x.clone(), y.clone(), h_bvar.clone()],
                                    ),
                                ],
                            );
                            let mk_bound_proof =
                                |motive_body: Expr, is_false_body: Expr, is_true_body: Expr| {
                                    let motive = Expr::lam(
                                        Name::anonymous(),
                                        apply(constant("Decidable"), [cond.clone()]),
                                        motive_body,
                                        BinderInfo::Default,
                                    );
                                    let is_false_proof = Expr::lam(
                                        Name::anonymous(),
                                        not_c.clone(),
                                        is_false_body,
                                        BinderInfo::Default,
                                    );
                                    let is_true_proof = Expr::lam(
                                        Name::anonymous(),
                                        cond.clone(),
                                        is_true_body,
                                        BinderInfo::Default,
                                    );
                                    apply(
                                        Expr::const_(
                                            Name::from_components(["Decidable", "falseTrueCases"]),
                                            vec![Level::zero()],
                                        ),
                                        [
                                            cond.clone(),
                                            motive,
                                            is_false_proof,
                                            is_true_proof,
                                            dec.clone(),
                                        ],
                                    )
                                };
                            if is_max {
                                // `x ≤ max x y` and `y ≤ max x y`
                                let p1 = mk_bound_proof(
                                    le_op(x.clone(), ite_bvar.clone()),
                                    le_refl(x.clone()),
                                    h_bvar.clone(),
                                );
                                facts.push(le_op(x.clone(), value.clone()), p1)?;
                                let p2 = mk_bound_proof(
                                    le_op(y.clone(), ite_bvar.clone()),
                                    y_le_x_of_not_le,
                                    le_refl(y.clone()),
                                );
                                facts.push(le_op(y, value.clone()), p2)?;
                            } else {
                                // `min x y ≤ x` and `min x y ≤ y`
                                let p1 = mk_bound_proof(
                                    le_op(ite_bvar.clone(), x.clone()),
                                    y_le_x_of_not_le,
                                    le_refl(x.clone()),
                                );
                                facts.push(le_op(value.clone(), x), p1)?;
                                let p2 = mk_bound_proof(
                                    le_op(ite_bvar.clone(), y.clone()),
                                    le_refl(y.clone()),
                                    h_bvar.clone(),
                                );
                                facts.push(le_op(value.clone(), y), p2)?;
                            }
                        }
                    }
                    ConditionalKind::Ite => {}
                }
                let dichotomy = or(
                    and(cond.clone(), eq_ty(value.clone(), then_val.clone())),
                    and(not_c.clone(), eq_ty(value.clone(), else_val.clone())),
                );
                let motive = Expr::lam(
                    Name::anonymous(),
                    apply(constant("Decidable"), [cond.clone()]),
                    or(
                        and(cond.clone(), eq_ty(ite_bvar.clone(), then_val.clone())),
                        and(not_c.clone(), eq_ty(ite_bvar, else_val.clone())),
                    ),
                    BinderInfo::Default,
                );
                let is_false_proof = Expr::lam(
                    Name::anonymous(),
                    not_c.clone(),
                    apply(
                        constant("Or.inr"),
                        [
                            and(cond.clone(), eq_ty(else_val.clone(), then_val.clone())),
                            and(not_c.clone(), eq_ty(else_val.clone(), else_val.clone())),
                            apply(
                                constant("And.intro"),
                                [
                                    not_c.clone(),
                                    eq_ty(else_val.clone(), else_val.clone()),
                                    h_bvar.clone(),
                                    apply(
                                        Expr::const_(
                                            Name::from_components(["Eq", "refl"]),
                                            vec![Level::one()],
                                        ),
                                        [alpha.clone(), else_val.clone()],
                                    ),
                                ],
                            ),
                        ],
                    ),
                    BinderInfo::Default,
                );
                let is_true_proof = Expr::lam(
                    Name::anonymous(),
                    cond.clone(),
                    apply(
                        constant("Or.inl"),
                        [
                            and(cond.clone(), eq_ty(then_val.clone(), then_val.clone())),
                            and(not_c.clone(), eq_ty(then_val.clone(), else_val.clone())),
                            apply(
                                constant("And.intro"),
                                [
                                    cond.clone(),
                                    eq_ty(then_val.clone(), then_val.clone()),
                                    h_bvar,
                                    apply(
                                        Expr::const_(
                                            Name::from_components(["Eq", "refl"]),
                                            vec![Level::one()],
                                        ),
                                        [alpha, then_val],
                                    ),
                                ],
                            ),
                        ],
                    ),
                    BinderInfo::Default,
                );
                let proof = apply(
                    Expr::const_(
                        Name::from_components(["Decidable", "falseTrueCases"]),
                        vec![Level::zero()],
                    ),
                    [cond, motive, is_false_proof, is_true_proof, dec],
                );
                facts.push(dichotomy, proof)?;
            }
            // The pin's `analyzeAtom` (`OmegaM.lean:175-177`) + `Int.natAbs_dichotomy`
            // (`Init/Omega/Int.lean:133`): emit non-branching `a ≤ ↑a.natAbs` and
            // `-a ≤ ↑a.natAbs` bounds plus the deferred sign dichotomy.
            if !value.has_loose_bvars()
                && let Some(a) = unary(&value, "Int.natAbs")
                && facts.nat_abs.insert(a.clone())
            {
                let cast_abs = apply(constant("Int.ofNat"), [value.clone()]);
                if self
                    .txn
                    .env
                    .contains(&Name::from_components(["Int", "le_natAbs"]))
                {
                    facts.push(
                        apply(constant("Int.le"), [a.clone(), cast_abs.clone()]),
                        apply(constant("Int.le_natAbs"), [a.clone()]),
                    )?;
                }
                if self.txn.env.contains(&Name::from_components([
                    "Lean",
                    "Omega",
                    "Int",
                    "neg_le_natAbs",
                ])) {
                    facts.push(
                        apply(
                            constant("Int.le"),
                            [apply(constant("Int.neg"), [a.clone()]), cast_abs.clone()],
                        ),
                        apply(constant("Lean.Omega.Int.neg_le_natAbs"), [a.clone()]),
                    )?;
                }
                if self.txn.env.contains(&Name::from_components([
                    "Lean",
                    "Omega",
                    "Int",
                    "natAbs_dichotomy",
                ])) {
                    let zero = integer(&BigInt::zero());
                    let eq = |x, y| replay::equation(constant("Int"), x, y);
                    let proposition = or(
                        and(
                            apply(constant("Int.le"), [zero.clone(), a.clone()]),
                            eq(cast_abs.clone(), a.clone()),
                        ),
                        and(
                            apply(constant("Int.lt"), [a.clone(), zero]),
                            eq(cast_abs, apply(constant("Int.neg"), [a.clone()])),
                        ),
                    );
                    deferred_subtractions.push((
                        proposition,
                        apply(constant("Lean.Omega.Int.natAbs_dichotomy"), [a]),
                    ));
                }
            }
            // The pin's `Frontend.lean:289`: `(a.toNat : Int) = max a 0` via `Int.toNat_eq_max`,
            // then scan `max a 0` so `omega_conditional_parts` emits both its non-branching
            // bounds and its branch dichotomy.
            if !value.has_loose_bvars()
                && let Some(a) = unary(&value, "Int.toNat")
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Int", "toNat_eq_max"]))
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Int", "instMax"]))
                && facts.to_nats.insert(a.clone())
            {
                let max_a_0 = apply(
                    Expr::const_(Name::from_components(["Max", "max"]), vec![Level::zero()]),
                    [
                        constant("Int"),
                        constant("Int.instMax"),
                        a.clone(),
                        integer(&BigInt::zero()),
                    ],
                );
                let cast_to_nat = apply(constant("Int.ofNat"), [value.clone()]);
                facts.push(
                    replay::equation(constant("Int"), cast_to_nat, max_a_0.clone()),
                    apply(constant("Int.toNat_eq_max"), [a]),
                )?;
                pending.push(max_a_0);
            }
            // The pin's `analyzeAtom` (vendored `Lean/Elab/Tactic/Omega/OmegaM.lean:178-179`): a
            // `Fin.val n i` atom brings its bound `↑i < n`, `Fin.isLt n i`.
            if !value.has_loose_bvars()
                && let ExprNode::App { f, a: index } = value.node()
                && let ExprNode::App { f: head, a: bound } = f.node()
                && is_constant(head, "Fin.val")
                && facts.fins.insert(value.clone())
            {
                facts.push(
                    apply(constant("Nat.lt"), [value.clone(), bound.clone()]),
                    apply(constant("Fin.isLt"), [bound.clone(), index.clone()]),
                )?;
            }
            match value.node() {
                ExprNode::App { f, a } => {
                    pending.push(f.clone());
                    pending.push(a.clone());
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push(expr.clone())
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.push(type_.clone());
                    pending.push(value.clone());
                    pending.push(body.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push(binder_type.clone());
                    pending.push(body.clone());
                }
                ExprNode::FVar { id } => {
                    if let Some(value) =
                        self.txn.lctx.find(id).and_then(|local| local.value.clone())
                    {
                        pending.push(value);
                    }
                }
                _ => {}
            }
        }
        // Enqueue `Nat.sub` dichotomies after `min`/`max`/`ite` conditionals so
        // conditional identities collapse equal subterms before case-splitting
        // truncated subtractions.
        for (proposition, proof) in deferred_subtractions {
            facts.push(proposition, proof)?;
        }
        Ok(())
    }

    fn omega_linear_fact(
        &mut self,
        mut c: Comparison,
        mut proof: Expr,
        facts: &mut Facts,
    ) -> Result<(), NatDefinitionElabError> {
        if c.natural {
            proof = apply(
                constant(if matches!(c.relation, Relation::Lt) {
                    "Lean.Omega.Int.ofNat_lt_of_lt"
                } else {
                    "Lean.Omega.Int.ofNat_le_of_le"
                }),
                [c.left.clone(), c.right.clone(), proof],
            );
            c.left = apply(constant("Int.ofNat"), [c.left]);
            c.right = apply(constant("Int.ofNat"), [c.right]);
        }
        if matches!(c.relation, Relation::Lt) {
            proof = apply(
                constant("Int.add_one_le_of_lt"),
                [c.left.clone(), c.right.clone(), proof],
            );
            c.left = apply(constant("Int.add"), [c.left, integer(&BigInt::from_u64(1))]);
        }
        let term = normalize::standard_sub("Int", c.right.clone(), c.left.clone());
        let proof = apply(constant("Int.sub_nonneg_of_le"), [c.right, c.left, proof]);
        if facts.linear.len() >= OmegaLimits::default().max_rows {
            return Err(resource(
                OmegaResource::Rows,
                OmegaLimits::default().max_rows,
                facts.linear.len() + 1,
            ));
        }
        facts.linear.push((term, proof));
        Ok(())
    }

    fn omega_comparison_fact(
        &mut self,
        c: Comparison,
        proof: Expr,
        facts: &mut Facts,
    ) -> Result<(), NatDefinitionElabError> {
        match c.relation {
            Relation::Le | Relation::Lt => self.omega_linear_fact(c, proof, facts),
            Relation::Eq => {
                let symmetric = apply(
                    Expr::const_(Name::from_components(["Eq", "symm"]), vec![Level::one()]),
                    [
                        domain(c.natural),
                        c.left.clone(),
                        c.right.clone(),
                        proof.clone(),
                    ],
                );
                let rule = constant(if c.natural {
                    "Nat.le_of_eq"
                } else {
                    "Int.le_of_eq"
                });
                for (left, right, evidence) in [
                    (c.left.clone(), c.right.clone(), proof),
                    (c.right, c.left, symmetric),
                ] {
                    let evidence = apply(rule.clone(), [left.clone(), right.clone(), evidence]);
                    self.omega_linear_fact(
                        Comparison {
                            relation: Relation::Le,
                            natural: c.natural,
                            left,
                            right,
                        },
                        evidence,
                        facts,
                    )?;
                }
                Ok(())
            }
            Relation::Ne => {
                let first = Comparison {
                    relation: Relation::Lt,
                    ..c.clone()
                };
                let second = Comparison {
                    relation: Relation::Lt,
                    left: c.right.clone(),
                    right: c.left.clone(),
                    ..c.clone()
                };
                facts.push(
                    or(relation_expression(&first), relation_expression(&second)),
                    apply(
                        constant(if c.natural {
                            "Nat.lt_or_gt_of_ne"
                        } else {
                            "Int.lt_or_gt_of_ne"
                        }),
                        [c.left, c.right, proof],
                    ),
                )
            }
        }
    }

    fn omega_negative_comparison(
        &mut self,
        mut c: Comparison,
        proof: Expr,
        facts: &mut Facts,
    ) -> Result<(), NatDefinitionElabError> {
        match c.relation {
            Relation::Eq => {
                c.relation = Relation::Ne;
                self.omega_comparison_fact(c, proof, facts)
            }
            Relation::Ne => {
                c.relation = Relation::Eq;
                let equality = relation_expression(&c);
                let (dictionary, _) = self.omega_decidable(&equality)?;
                self.omega_comparison_fact(
                    c,
                    apply(
                        constant("Decidable.of_not_not"),
                        [equality, dictionary, proof],
                    ),
                    facts,
                )
            }
            Relation::Le | Relation::Lt => {
                let name = match (c.natural, c.relation) {
                    (true, Relation::Le) => "Nat.gt_of_not_le",
                    (true, _) => "Nat.le_of_not_lt",
                    (false, Relation::Le) => "Lean.Omega.Int.lt_of_not_le",
                    (false, _) => "Lean.Omega.Int.le_of_not_lt",
                };
                let evidence = apply(constant(name), [c.left.clone(), c.right.clone(), proof]);
                c.relation = if matches!(c.relation, Relation::Le) {
                    Relation::Lt
                } else {
                    Relation::Le
                };
                std::mem::swap(&mut c.left, &mut c.right);
                self.omega_linear_fact(c, evidence, facts)
            }
        }
    }

    fn omega_branch(
        &mut self,
        mut facts: Facts,
        proposition: Expr,
        fuel: &mut usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            id.clone(),
            id.0.clone(),
            proposition.clone(),
            BinderInfo::Default,
        );
        let result = (|| {
            facts.push(proposition.clone(), Expr::fvar(id.clone()))?;
            self.omega_refute(facts, fuel)
        })();
        self.txn.lctx = saved;
        let body = result?
            .abstract_fvar(&id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        Ok(Expr::lam(id.0, proposition, body, BinderInfo::Default))
    }

    fn omega_refute(
        &mut self,
        mut facts: Facts,
        fuel: &mut usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if *fuel == 0 {
            return Err(resource(OmegaResource::Rows, 256, 257));
        }
        *fuel -= 1;
        while let Some((proposition, proof)) = facts.pending.pop_front() {
            self.tick()?;
            let proposition = self.omega_proposition(&proposition)?;
            if !facts.processed.insert(proposition.clone()) {
                continue;
            }
            self.omega_scan_subtractions(&proposition, &mut facts)?;
            if let Some(c) = comparison(&proposition) {
                self.omega_comparison_fact(c, proof, &mut facts)?;
                continue;
            }
            if let Some((left, right)) = binary(&proposition, "And") {
                facts.push(
                    left.clone(),
                    apply(
                        constant("And.left"),
                        [left.clone(), right.clone(), proof.clone()],
                    ),
                )?;
                facts.push(
                    right.clone(),
                    apply(constant("And.right"), [left, right, proof]),
                )?;
                continue;
            }
            if let Some((left, right)) = binary(&proposition, "Or") {
                // Defer disjunction splitting until all non-branching facts in
                // `pending` have been extracted into `linear`. Atomic comparison
                // dichotomies (such as `m < k ∨ m > k` from `m ≠ k`) go to the
                // front so tight linear bounds are pruned before expanding
                // unrelated compound disjunctions.
                if comparison(&left).is_some() && comparison(&right).is_some() {
                    facts.disjunctions.push_front((left, right, proof));
                } else {
                    facts.disjunctions.push_back((left, right, proof));
                }
                continue;
            }
            if let Some(inner) = negated(&proposition) {
                let inner = self.omega_proposition(&inner)?;
                if let Some(c) = comparison(&inner) {
                    self.omega_negative_comparison(c, proof, &mut facts)?;
                    continue;
                }
                if let Some(positive) = negated(&inner) {
                    let (dictionary, _) = self.omega_decidable(&positive)?;
                    facts.push(
                        positive.clone(),
                        apply(
                            constant("Decidable.of_not_not"),
                            [positive, dictionary, proof],
                        ),
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "Or") {
                    facts.push(
                        and(not(left.clone()), not(right.clone())),
                        apply(
                            constant("Lean.Omega.and_not_not_of_not_or"),
                            [left, right, proof],
                        ),
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "And") {
                    let (dl, _) = self.omega_decidable(&left)?;
                    let (dr, _) = self.omega_decidable(&right)?;
                    facts.push(
                        or(not(left.clone()), not(right.clone())),
                        apply(
                            constant("Lean.Omega.Decidable.or_not_not_of_not_and"),
                            [left, right, dl, dr, proof],
                        ),
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "Iff") {
                    let (dl, _) = self.omega_decidable(&left)?;
                    let (dr, _) = self.omega_decidable(&right)?;
                    facts.push(
                        or(
                            and(left.clone(), not(right.clone())),
                            and(not(left.clone()), right.clone()),
                        ),
                        apply(
                            constant("Lean.Omega.Decidable.and_not_or_not_and_of_not_iff"),
                            [left, right, dl, dr, proof],
                        ),
                    )?;
                    continue;
                }
                if let Some((left, right)) = implication(&inner)
                    && self.omega_is_proposition(&left)?
                    && self.omega_is_proposition(&right)?
                {
                    let (dictionary, _) = self.omega_decidable(&left)?;
                    facts.push(
                        and(left.clone(), not(right.clone())),
                        apply(
                            constant("Lean.Omega.Decidable.and_not_of_not_imp"),
                            [left, right, dictionary, proof],
                        ),
                    )?;
                }
                continue;
            }
            if let Some((left, right)) = binary(&proposition, "Iff") {
                let (dictionary, _) = self.omega_decidable(&right)?;
                facts.push(
                    or(
                        and(left.clone(), right.clone()),
                        and(not(left.clone()), not(right.clone())),
                    ),
                    apply(
                        constant("Lean.Omega.Decidable.and_or_not_and_not_of_iff"),
                        [left, right, dictionary, proof],
                    ),
                )?;
                continue;
            }
            if let Some((left, right)) = implication(&proposition)
                && self.omega_is_proposition(&left)?
                && self.omega_is_proposition(&right)?
            {
                let (dictionary, _) = self.omega_decidable(&left)?;
                facts.push(
                    or(not(left.clone()), right.clone()),
                    apply(
                        constant("Decidable.not_or_of_imp"),
                        [left, right, dictionary, proof],
                    ),
                )?;
            }
        }
        if facts.disjunctions.is_empty() {
            return self.omega_contradiction(facts.linear);
        }
        if facts.linear.len() > facts.checked_linear_len {
            facts.checked_linear_len = facts.linear.len();
            match self.omega_contradiction(facts.linear.clone()) {
                Ok(proof) => return Ok(proof),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::ArithmeticNoContradiction,
                ))) => {}
                Err(err) => return Err(err),
            }
        }
        let (left, right, proof) = select_disjunction(&mut facts);
        // Both branches inherit the processed original and all generated
        // dichotomies, so this disjunction cannot regenerate itself.
        let first = self.omega_branch(facts.clone(), left.clone(), fuel)?;
        let second = self.omega_branch(facts, right.clone(), fuel)?;
        Ok(apply(
            constant("Or.elim"),
            [left, right, constant("False"), proof, first, second],
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projected_orderings_require_the_pinned_dictionary_and_field() {
        let left = Expr::fvar(FVarId(Name::from_components(["i"])));
        let right = Expr::fvar(FVarId(Name::from_components(["j"])));
        let projected = |class: &str, index, dictionary: &str| {
            apply(
                Expr::proj(Name::from_components([class]), index, constant(dictionary)),
                [left.clone(), right.clone()],
            )
        };
        for (class, dictionary, natural, strict) in [
            ("LE", "instLENat", true, false),
            ("LT", "instLTNat", true, true),
            ("LE", "Int.instLEInt", false, false),
            ("LT", "Int.instLTInt", false, true),
        ] {
            let found = comparison(&projected(class, 0, dictionary)).unwrap();
            assert_eq!(found.natural, natural);
            assert_eq!(matches!(found.relation, Relation::Lt), strict);
            assert_eq!(found.left, left);
            assert_eq!(found.right, right);
        }
        for (class, index, dictionary) in [
            ("LE", 0, "customOrdering"),
            ("LT", 0, "customOrdering"),
            ("LE", 0, "instLTNat"),
            ("LT", 0, "instLENat"),
            ("LE", 1, "instLENat"),
            ("LT", 1, "Int.instLTInt"),
            ("Custom", 0, "instLENat"),
        ] {
            assert!(comparison(&projected(class, index, dictionary)).is_none());
        }
        let ordering = Expr::proj(Name::from_components(["LE"]), 0, constant("instLENat"));
        assert!(comparison(&Expr::app(ordering, left.clone())).is_none());
        assert!(comparison(&Expr::app(projected("LE", 0, "instLENat"), right)).is_none());
    }

    #[test]
    fn implication_hypotheses_are_propositions_under_raw_imax_levels() {
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let mut parameter = |name: &str, level: Level| {
            let name = Name::from_components([name]);
            let id = FVarId(name.clone());
            context
                .txn
                .lctx
                .add_param(id.clone(), name, Expr::sort(level), BinderInfo::Default);
            Expr::fvar(id)
        };
        let proposition = parameter("P", Level::zero());
        let conclusion = parameter("Q", Level::zero());
        let data = parameter("T", Level::one());
        let raw_proposition = parameter("R", Level::imax(Level::one(), Level::zero()).unwrap());
        let implication = Expr::forall_e(
            Name::anonymous(),
            proposition.clone(),
            conclusion,
            BinderInfo::Default,
        );
        let inferred = context.known_type(&implication).unwrap().unwrap();
        assert!(matches!(inferred.node(), ExprNode::Sort { level } if level.is_zero()));
        assert!(context.omega_is_proposition(&implication).unwrap());
        let inferred = context.known_type(&raw_proposition).unwrap().unwrap();
        assert!(matches!(inferred.node(), ExprNode::Sort { level }
            if !level.is_zero() && level.is_always_zero()));
        assert!(context.omega_is_proposition(&raw_proposition).unwrap());
        let data_function =
            Expr::forall_e(Name::anonymous(), proposition, data, BinderInfo::Default);
        assert!(!context.omega_is_proposition(&data_function).unwrap());
    }
}
