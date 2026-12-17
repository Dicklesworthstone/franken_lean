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
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq)]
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
#[derive(Clone, Copy, PartialEq, Eq)]
enum FactOrigin {
    Goal,
    Hypothesis,
    Tautology,
}
impl FactOrigin {
    fn is_goal(self) -> bool {
        matches!(self, Self::Goal)
    }
    fn is_nontautological(self) -> bool {
        !matches!(self, Self::Tautology)
    }
}
#[derive(Clone)]
struct Facts {
    pending: VecDeque<(Expr, Expr, FactOrigin)>,
    disjunctions: VecDeque<(Expr, Expr, Expr, FactOrigin)>,
    processed: HashMap<Expr, Expr>,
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
    /// True once at least one linear row originating from the negated goal or a
    /// context hypothesis (not purely an auto-emitted tautology) is in `linear`.
    has_nontautological_linear: bool,
    /// When true, skip emitting `max a 0` bounds/dichotomies for `Int.toNat a`
    /// atoms while still emitting paired `Int.toNat_sub_toNat_neg` linear
    /// identities (used for a lightweight fast-path pass before full fallback).
    to_nat_lightweight: bool,
}
impl Facts {
    fn new_with_mode(
        pending: VecDeque<(Expr, Expr, FactOrigin)>,
        to_nat_lightweight: bool,
    ) -> Self {
        Self {
            pending,
            disjunctions: VecDeque::new(),
            processed: HashMap::new(),
            subtractions: HashSet::new(),
            fins: HashSet::new(),
            conditionals: HashSet::new(),
            nat_abs: HashSet::new(),
            to_nats: HashSet::new(),
            linear: Vec::new(),
            checked_linear_len: 0,
            has_nontautological_linear: false,
            to_nat_lightweight,
        }
    }
    fn push(&mut self, proposition: Expr, evidence: Expr) -> Result<(), NatDefinitionElabError> {
        self.push_with_origin(proposition, evidence, FactOrigin::Tautology)
    }
    fn push_with_origin(
        &mut self,
        proposition: Expr,
        evidence: Expr,
        origin: FactOrigin,
    ) -> Result<(), NatDefinitionElabError> {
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
        self.pending.push_back((proposition, evidence, origin));
        Ok(())
    }
    fn push_front_with_origin(
        &mut self,
        proposition: Expr,
        evidence: Expr,
        origin: FactOrigin,
    ) -> Result<(), NatDefinitionElabError> {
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
        self.pending.push_front((proposition, evidence, origin));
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

/// Match canonical `Dvd.dvd` over `Nat` or `Int` (either as `@Dvd.dvd α inst k x`
/// or projected `Dvd.0 inst k x`), returning `(is_nat, k, x)`.
fn dvd_expression(proposition: &Expr) -> Option<(bool, Expr, Expr)> {
    let stripped = strip_mdata_and_ascription(proposition);
    if let ExprNode::App { f, a: rhs } = stripped.node()
        && let ExprNode::App { f: head, a: lhs } = f.node()
        && let ExprNode::Proj {
            struct_name,
            idx: 0,
            expr: dict,
        } = strip_mdata_and_ascription(head).node()
        && *struct_name == Name::from_components(["Dvd"])
    {
        if is_constant(dict, "Int.instDvd") {
            return Some((false, lhs.clone(), rhs.clone()));
        }
        if is_constant(dict, "Nat.instDvd") {
            return Some((true, lhs.clone(), rhs.clone()));
        }
    }
    if let Some((head, args)) = application(stripped)
        && head == Name::from_components(["Dvd", "dvd"])
        && args.len() == 4
    {
        if is_constant(&args[0], "Int") && is_constant(&args[1], "Int.instDvd") {
            return Some((false, args[2].clone(), args[3].clone()));
        }
        if is_constant(&args[0], "Nat") && is_constant(&args[1], "Nat.instDvd") {
            return Some((true, args[2].clone(), args[3].clone()));
        }
    }
    None
}

fn standard_zero(natural: bool) -> Expr {
    let lit0 = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(0)));
    let (alpha, inst) = if natural {
        ("Nat", "instOfNatNat")
    } else {
        ("Int", "instOfNat")
    };
    apply(
        Expr::const_(
            Name::from_components(["OfNat", "ofNat"]),
            vec![Level::zero()],
        ),
        [constant(alpha), lit0.clone(), apply(constant(inst), [lit0])],
    )
}

fn standard_mod(natural: bool, dividend: Expr, divisor: Expr) -> Expr {
    let alpha = domain(natural);
    let mod_inst = constant(if natural {
        "Nat.instMod"
    } else {
        "Int.instMod"
    });
    let hmod_inst = apply(
        Expr::const_(Name::from_components(["instHMod"]), vec![Level::zero()]),
        [alpha.clone(), mod_inst],
    );
    apply(
        Expr::const_(
            Name::from_components(["HMod", "hMod"]),
            vec![Level::zero(); 3],
        ),
        [
            alpha.clone(),
            alpha.clone(),
            alpha,
            hmod_inst,
            dividend,
            divisor,
        ],
    )
}

fn standard_lt_prop(natural: bool, left: Expr, right: Expr) -> Expr {
    let lt_inst = constant(if natural {
        "instLTNat"
    } else {
        "Int.instLTInt"
    });
    apply(
        Expr::const_(Name::from_components(["LT", "lt"]), vec![Level::zero()]),
        [domain(natural), lt_inst, left, right],
    )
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
        let cur = strip_mdata(&cur).clone();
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
        if let Some(arg) = normalize::cast_argument(&cur) {
            let arg = strip_mdata(&arg).clone();
            if small_numeral(&arg).is_some() {
                continue;
            }
            if let Some((Binary::Add, l, r)) = normalize::binary_expression(&arg, "Nat") {
                stack.push((apply(constant("Int.ofNat"), [l]), sign));
                stack.push((apply(constant("Int.ofNat"), [r]), sign));
                continue;
            }
            if let Some(inner) = unary(&arg, "Nat.succ") {
                stack.push((apply(constant("Int.ofNat"), [inner]), sign));
                continue;
            }
            if let Some(inner) = unary(&arg, "Int.natAbs")
                && let Some(inner_nat) = normalize::cast_argument(&inner)
            {
                stack.push((apply(constant("Int.ofNat"), [inner_nat]), sign));
                continue;
            }
            if let Some(a) = unary(&arg, "Int.toNat") {
                let max_a_0 = apply(
                    Expr::const_(Name::from_components(["Max", "max"]), vec![Level::zero()]),
                    [
                        constant("Int"),
                        constant("Int.instMax"),
                        a,
                        integer(&BigInt::zero()),
                    ],
                );
                if sign {
                    pos.insert(max_a_0);
                } else {
                    neg.insert(max_a_0);
                }
                continue;
            }
            let normalized = if let Some((sub_l, sub_r)) = normalize::nat_subtraction(&arg) {
                apply(
                    constant("Int.ofNat"),
                    [normalize::standard_sub("Nat", sub_l, sub_r)],
                )
            } else {
                apply(constant("Int.ofNat"), [arg])
            };
            if sign {
                pos.insert(normalized);
            } else {
                neg.insert(normalized);
            }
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

fn collect_comparison_atoms(c: &Comparison, out: &mut HashSet<Expr>) {
    let mut unused = HashSet::new();
    let (left, right) = if c.natural {
        (
            apply(constant("Int.ofNat"), [c.left.clone()]),
            apply(constant("Int.ofNat"), [c.right.clone()]),
        )
    } else {
        (c.left.clone(), c.right.clone())
    };
    collect_additive_atoms(&left, true, out, &mut unused);
    collect_additive_atoms(&right, true, out, &mut unused);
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

fn disjunction_priority(left: &Expr, right: &Expr, from_goal: bool, pol: &LinearPolarity) -> u8 {
    if from_goal {
        return 0;
    }
    if let (Some(cl), Some(cr)) = (comparison(left), comparison(right)) {
        let mut atoms = HashSet::new();
        collect_comparison_atoms(&cl, &mut atoms);
        collect_comparison_atoms(&cr, &mut atoms);
        if atoms.is_empty() {
            return 0;
        }
        if atoms
            .iter()
            .any(|atom| pol.strict_pos.contains(atom) || pol.strict_neg.contains(atom))
        {
            return 2;
        }
        if atoms.iter().any(|atom| pol.in_eq.contains(atom)) {
            return 3;
        }
        if atoms
            .iter()
            .any(|atom| pol.pos.contains(atom) || pol.neg.contains(atom))
        {
            return 4;
        }
        return 6;
    }
    if let Some((_, eq_part)) = binary(left, "And")
        && let Some(c) = comparison(&eq_part)
        && matches!(c.relation, Relation::Eq)
    {
        if !c.natural
            && let Some(inner) = unary(&c.left, "Int.ofNat")
            && let Some((sub_l, sub_r)) = normalize::nat_subtraction(&inner)
        {
            if pol.strict_pos.contains(&c.left) || pol.strict_neg.contains(&c.left) {
                return 1;
            }
            if pol.in_eq.contains(&c.left) {
                return 2;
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
        if !c.natural
            && let Some(inner) = unary(&c.left, "Int.ofNat")
            && unary(&inner, "Int.natAbs").is_some()
        {
            if pol.strict_pos.contains(&c.left) || pol.strict_neg.contains(&c.left) {
                return 1;
            }
            if pol.in_eq.contains(&c.left) {
                return 2;
            }
            if pol.pos.contains(&c.left) || pol.neg.contains(&c.left) {
                return 3;
            }
            return 7;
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
                        return 1;
                    }
                    return 5;
                }
            }
        }
    }
    5
}

/// Whether `prop` is an atomic arithmetic comparison (or its negation),
/// so closing directly from `processed` matches linear-arithmetic refutation
/// without admitting arbitrary propositional atoms (which Lean's `omega` refuses).
fn is_direct_arithmetic_atom(prop: &Expr) -> bool {
    comparison(prop).is_some()
        || negated(prop)
            .as_ref()
            .is_some_and(|inner| comparison(inner).is_some())
}

/// Build a direct `prop → False` lambda if `prop` (or a conjunct of an
/// `And`) is an arithmetic comparison atom that directly contradicts a fact
/// already recorded in `processed`.
/// Eliminates redundant branching and solver calls when a hypothesis already
/// decides a disjunction (e.g. `¬¬(c = 0) ∨ Eq` with `¬(c = 0)` known, or a
/// second `ite` sharing the same condition as an already-split `ite`).
fn direct_refutation_lambda(prop: &Expr, processed: &HashMap<Expr, Expr>) -> Option<Expr> {
    let bvar0 = Expr::bvar(0).ok()?;
    if is_direct_arithmetic_atom(prop) {
        if let Some(h_not) = processed.get(&not(prop.clone()))
            && !h_not.has_loose_bvars()
        {
            return Some(Expr::lam(
                Name::anonymous(),
                prop.clone(),
                Expr::app(h_not.clone(), bvar0),
                BinderInfo::Default,
            ));
        }
        if let Some(inner) = negated(prop)
            && let Some(h_pos) = processed.get(&inner)
            && !h_pos.has_loose_bvars()
        {
            return Some(Expr::lam(
                Name::anonymous(),
                prop.clone(),
                Expr::app(bvar0, h_pos.clone()),
                BinderInfo::Default,
            ));
        }
    }
    if let Some((conj_l, conj_r)) = binary(prop, "And") {
        let left_proj = apply(
            constant("And.left"),
            [conj_l.clone(), conj_r.clone(), bvar0.clone()],
        );
        if is_direct_arithmetic_atom(&conj_l) {
            if let Some(h_not) = processed.get(&not(conj_l.clone()))
                && !h_not.has_loose_bvars()
            {
                return Some(Expr::lam(
                    Name::anonymous(),
                    prop.clone(),
                    Expr::app(h_not.clone(), left_proj),
                    BinderInfo::Default,
                ));
            }
            if let Some(inner) = negated(&conj_l)
                && let Some(h_pos) = processed.get(&inner)
                && !h_pos.has_loose_bvars()
            {
                return Some(Expr::lam(
                    Name::anonymous(),
                    prop.clone(),
                    Expr::app(left_proj, h_pos.clone()),
                    BinderInfo::Default,
                ));
            }
        }
        let right_proj = apply(constant("And.right"), [conj_l, conj_r.clone(), bvar0]);
        if is_direct_arithmetic_atom(&conj_r) {
            if let Some(h_not) = processed.get(&not(conj_r.clone()))
                && !h_not.has_loose_bvars()
            {
                return Some(Expr::lam(
                    Name::anonymous(),
                    prop.clone(),
                    Expr::app(h_not.clone(), right_proj),
                    BinderInfo::Default,
                ));
            }
            if let Some(inner) = negated(&conj_r)
                && let Some(h_pos) = processed.get(&inner)
                && !h_pos.has_loose_bvars()
            {
                return Some(Expr::lam(
                    Name::anonymous(),
                    prop.clone(),
                    Expr::app(right_proj, h_pos.clone()),
                    BinderInfo::Default,
                ));
            }
        }
    }
    None
}

fn select_disjunction(facts: &mut Facts) -> (Expr, Expr, Expr, FactOrigin) {
    if facts.disjunctions.len() <= 1 {
        return facts
            .disjunctions
            .pop_front()
            .expect("checked non-empty disjunctions");
    }
    let pol = linear_polarity(&facts.linear);
    let mut best_index = 0;
    let mut best_score = u8::MAX;
    for (index, (left, right, _, origin)) in facts.disjunctions.iter().enumerate() {
        let score = disjunction_priority(left, right, origin.is_goal(), &pol);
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

/// Strip `MData` wrappers and anonymous identity ascriptions (`let _ : T := e; _`),
/// which source elaboration emits for `(e : T)` annotations.
fn strip_mdata_and_ascription(mut expr: &Expr) -> &Expr {
    loop {
        match expr.node() {
            ExprNode::MData { expr: inner, .. } => expr = inner,
            ExprNode::LetE {
                decl_name,
                value,
                body,
                ..
            } if decl_name.is_anonymous() && matches!(body.node(), ExprNode::BVar { idx: 0 }) => {
                expr = value;
            }
            _ => return expr,
        }
    }
}

/// Decompose a `Nat` expression `e` into `(base, offset)` where `e` is
/// definitionally `Nat.succ^offset base` (`offset <= 8`), peeling only
/// right-hand `Nat.succ` and `Nat` addition of small numerals (never `k + e`,
/// which is not definitionally `Nat.succ^k e`).
fn nat_defeq_offset(expr: &Expr) -> (Expr, u32) {
    const MAX_OFFSET: u32 = 8;
    let mut current = strip_mdata_and_ascription(expr).clone();
    let mut offset = 0u32;
    loop {
        if let Some(inner) = unary(&current, "Nat.succ")
            && offset < MAX_OFFSET
        {
            current = strip_mdata_and_ascription(&inner).clone();
            offset += 1;
            continue;
        }
        if let Some((Binary::Add, left, right)) = normalize::binary_expression(&current, "Nat")
            && let Some(k) = small_numeral(strip_mdata_and_ascription(&right))
            && let Ok(k32) = u32::try_from(k)
            && offset.saturating_add(k32) <= MAX_OFFSET
        {
            current = strip_mdata_and_ascription(&left).clone();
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

fn nat_succ_le_succ_chain(lhs_base: &Expr, rhs_base: &Expr, count: u32, mut proof: Expr) -> Expr {
    let mut cur_lhs = lhs_base.clone();
    let mut cur_rhs = rhs_base.clone();
    for _ in 0..count {
        proof = apply(
            constant("Nat.succ_le_succ"),
            [cur_lhs.clone(), cur_rhs.clone(), proof],
        );
        cur_lhs = apply(constant("Nat.succ"), [cur_lhs]);
        cur_rhs = apply(constant("Nat.succ"), [cur_rhs]);
    }
    proof
}

/// Extract a `Nat` term `n` such that `Int.ofNat n` is definitionally equal to `expr`
/// (`Int.ofNat`, `Nat.cast`, `OfNat.ofNat Int`, `Int.add` of casts, `Int.ofNat (Int.natAbs (Int.ofNat n))`).
pub(super) fn int_defeq_of_nat(expr: &Expr, depth: u8) -> Option<Expr> {
    if depth >= 16 {
        return None;
    }
    let expr = strip_mdata_and_ascription(expr);
    if let Some(arg) = normalize::cast_argument(expr) {
        let arg = strip_mdata_and_ascription(&arg);
        if let Some(inner) = unary(arg, "Int.natAbs")
            && let Some(n) = int_defeq_of_nat(&inner, depth + 1)
        {
            return Some(n);
        }
        return Some(arg.clone());
    }
    if let Some(k) = small_numeral(expr) {
        return Some(Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(k))));
    }
    if let Some((Binary::Add, left, right)) = normalize::binary_expression(expr, "Int")
        && let (Some(ml), Some(mr)) = (
            int_defeq_of_nat(&left, depth + 1),
            int_defeq_of_nat(&right, depth + 1),
        )
    {
        return Some(apply(constant("Nat.add"), [ml, mr]));
    }
    None
}

/// Evaluate a small closed `Int` expression definitionally (`|v| <= 1_000_000`).
fn int_defeq_literal(expr: &Expr, depth: u8) -> Option<i64> {
    const MAX_ABS: i64 = 1_000_000;
    if depth >= 16 {
        return None;
    }
    let expr = strip_mdata_and_ascription(expr);
    if let Some(k) = is_int_literal(expr) {
        return i64::try_from(k).ok().filter(|&v| v <= MAX_ABS);
    }
    if let Some(inner) = unary(expr, "Int.negSucc") {
        let k = i64::try_from(small_numeral(&inner)?).ok()?;
        return k
            .checked_add(1)
            .and_then(i64::checked_neg)
            .filter(|&v| v >= -MAX_ABS);
    }
    if let Some(inner) = unary(expr, "Int.neg") {
        return int_defeq_literal(&inner, depth + 1)
            .and_then(i64::checked_neg)
            .filter(|v| v.abs() <= MAX_ABS);
    }
    if let Some((head, args)) = application(expr)
        && head == Name::from_components(["Neg", "neg"])
        && args.len() == 3
        && is_constant(&args[0], "Int")
        && is_constant(&args[1], "Int.instNegInt")
    {
        return int_defeq_literal(&args[2], depth + 1)
            .and_then(i64::checked_neg)
            .filter(|v| v.abs() <= MAX_ABS);
    }
    if let Some((op, left, right)) = normalize::binary_expression(expr, "Int") {
        let a = int_defeq_literal(&left, depth + 1)?;
        let b = int_defeq_literal(&right, depth + 1)?;
        let v = match op {
            Binary::Add => a.checked_add(b)?,
            Binary::Sub => a.checked_sub(b)?,
            Binary::Mul => a.checked_mul(b)?,
        };
        return (v.abs() <= MAX_ABS).then_some(v);
    }
    None
}

/// Collect all `FVarId`s and `Const` names occurring in `expr` (bounded walk).
fn collect_fvars_and_consts(expr: &Expr, fvars: &mut HashSet<FVarId>, consts: &mut HashSet<Name>) {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 4096 || !seen.insert(cur.allocation_identity()) {
            continue;
        }
        match cur.node() {
            ExprNode::FVar { id } => {
                fvars.insert(id.clone());
            }
            ExprNode::Const { name, .. } => {
                consts.insert(name.clone());
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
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
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                stack.push(expr);
            }
            _ => {}
        }
    }
}

/// Heuristic relevance filter for the fast-path subset attempt in `omega_proof_goal`.
/// Keeps hypotheses whose free variables are contained in `goal_fvars` and that do not
/// introduce `Iff` or non-linear helper operations (`natAbs`, `sign`, `div`/`mod`) absent
/// from the goal. On `ArithmeticNoContradiction`, `omega_proof_goal` falls back to all facts.
fn omega_hyp_is_goal_focused(
    hyp_ty: &Expr,
    goal_fvars: &HashSet<FVarId>,
    goal_consts: &HashSet<Name>,
) -> bool {
    let stripped = strip_mdata_and_ascription(hyp_ty);
    let iff_name = Name::from_components(["Iff"]);
    if binary(stripped, "Iff").is_some() && !goal_consts.contains(&iff_name) {
        return false;
    }
    let mut hyp_fvars = HashSet::new();
    let mut hyp_consts = HashSet::new();
    collect_fvars_and_consts(stripped, &mut hyp_fvars, &mut hyp_consts);
    if hyp_fvars.is_empty() || !hyp_fvars.is_subset(goal_fvars) {
        return false;
    }
    for helper in [
        Name::from_components(["Int", "natAbs"]),
        Name::from_components(["Int", "sign"]),
    ] {
        if hyp_consts.contains(&helper) && !goal_consts.contains(&helper) {
            return false;
        }
    }
    let div_mod_helpers = [
        Name::from_components(["HMod", "hMod"]),
        Name::from_components(["Int", "emod"]),
        Name::from_components(["Int", "tmod"]),
        Name::from_components(["Int", "fmod"]),
        Name::from_components(["HDiv", "hDiv"]),
        Name::from_components(["Int", "ediv"]),
        Name::from_components(["Int", "tdiv"]),
        Name::from_components(["Int", "fdiv"]),
    ];
    let goal_has_div_mod = div_mod_helpers.iter().any(|h| goal_consts.contains(h));
    goal_has_div_mod || !div_mod_helpers.iter().any(|h| hyp_consts.contains(h))
}

impl Context {
    /// Direct canonical `Decidable` instance construction for elementary
    /// propositions (`True`, `False`, `Nat`/`Int` comparisons and divisibility,
    /// `Bool` equality, and propositional connectives), avoiding a full
    /// `Context::clone` + typeclass table search on every decision/omega/ite step.
    ///
    /// When `registered` is `Some(registry)`, every constant emitted must also
    /// appear in `registry`'s active `Decidable`/`DecidableEq`/`DecidableRel`/
    /// `DecidablePred` candidate tables (matching `#synth` exactly).
    pub(super) fn canonical_decidable_expr(
        &mut self,
        proposition: &Expr,
        registered: Option<&crate::instances::InstanceRegistry>,
        depth: u8,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if depth >= 16
            || proposition.has_loose_bvars()
            || proposition.has_expr_mvar()
            || proposition.has_level_mvar()
        {
            return Ok(None);
        }
        let dec_classes = [
            Name::from_components(["Decidable"]),
            Name::from_components(["DecidableEq"]),
            Name::from_components(["DecidableRel"]),
            Name::from_components(["DecidablePred"]),
        ];
        let has = |env: &crate::Environment, path: &[&str]| {
            let name = Name::from_components(path.iter().copied());
            if !env.contains(&name) {
                return false;
            }
            let Some(registry) = registered else {
                return true;
            };
            dec_classes.iter().any(|class| {
                registry
                    .candidates(class)
                    .iter()
                    .any(|entry| entry.declaration == name)
            })
        };
        let prop = strip_mdata_and_ascription(proposition);
        if is_constant(prop, "True") && has(&self.txn.env, &["instDecidableTrue"]) {
            return Ok(Some(constant("instDecidableTrue")));
        }
        if is_constant(prop, "False") && has(&self.txn.env, &["instDecidableFalse"]) {
            return Ok(Some(constant("instDecidableFalse")));
        }
        if let Some(c) = comparison(prop) {
            let env = &self.txn.env;
            let dict = match (c.natural, c.relation) {
                (true, Relation::Le) if has(env, &["Nat", "decLe"]) => {
                    Some(apply(constant("Nat.decLe"), [c.left, c.right]))
                }
                (true, Relation::Lt) if has(env, &["Nat", "decLt"]) => {
                    Some(apply(constant("Nat.decLt"), [c.left, c.right]))
                }
                (true, Relation::Eq) if has(env, &["instDecidableEqNat"]) => {
                    Some(apply(constant("instDecidableEqNat"), [c.left, c.right]))
                }
                (true, Relation::Eq) if registered.is_none() && has(env, &["Nat", "decEq"]) => {
                    Some(apply(constant("Nat.decEq"), [c.left, c.right]))
                }
                (true, Relation::Ne)
                    if has(env, &["instDecidableEqNat"]) && has(env, &["instDecidableNot"]) =>
                {
                    let eq = replay::equation(constant("Nat"), c.left.clone(), c.right.clone());
                    let dec_eq = apply(constant("instDecidableEqNat"), [c.left, c.right]);
                    Some(apply(constant("instDecidableNot"), [eq, dec_eq]))
                }
                (true, Relation::Ne)
                    if registered.is_none()
                        && has(env, &["Nat", "decEq"])
                        && has(env, &["instDecidableNot"]) =>
                {
                    let eq = replay::equation(constant("Nat"), c.left.clone(), c.right.clone());
                    let dec_eq = apply(constant("Nat.decEq"), [c.left, c.right]);
                    Some(apply(constant("instDecidableNot"), [eq, dec_eq]))
                }
                (false, Relation::Le) if has(env, &["Int", "decLe"]) => {
                    Some(apply(constant("Int.decLe"), [c.left, c.right]))
                }
                (false, Relation::Lt) if has(env, &["Int", "decLt"]) => {
                    Some(apply(constant("Int.decLt"), [c.left, c.right]))
                }
                (false, Relation::Eq) if has(env, &["Int", "instDecidableEq"]) => {
                    Some(apply(constant("Int.instDecidableEq"), [c.left, c.right]))
                }
                (false, Relation::Eq) if registered.is_none() && has(env, &["Int", "decEq"]) => {
                    Some(apply(constant("Int.decEq"), [c.left, c.right]))
                }
                (false, Relation::Ne)
                    if has(env, &["Int", "instDecidableEq"]) && has(env, &["instDecidableNot"]) =>
                {
                    let eq = replay::equation(constant("Int"), c.left.clone(), c.right.clone());
                    let dec_eq = apply(constant("Int.instDecidableEq"), [c.left, c.right]);
                    Some(apply(constant("instDecidableNot"), [eq, dec_eq]))
                }
                (false, Relation::Ne)
                    if registered.is_none()
                        && has(env, &["Int", "decEq"])
                        && has(env, &["instDecidableNot"]) =>
                {
                    let eq = replay::equation(constant("Int"), c.left.clone(), c.right.clone());
                    let dec_eq = apply(constant("Int.decEq"), [c.left, c.right]);
                    Some(apply(constant("instDecidableNot"), [eq, dec_eq]))
                }
                _ => None,
            };
            return Ok(dict);
        }
        if let ExprNode::App { f, a: rhs } = prop.node()
            && let ExprNode::App { f: head, a: lhs } = f.node()
            && let ExprNode::Proj {
                struct_name,
                idx: 0,
                expr: dict,
            } = strip_mdata_and_ascription(head).node()
            && *struct_name == Name::from_components(["Dvd"])
        {
            let env = &self.txn.env;
            if is_constant(dict, "Int.instDvd") && has(env, &["Int", "decidableDvd"]) {
                return Ok(Some(apply(
                    constant("Int.decidableDvd"),
                    [lhs.clone(), rhs.clone()],
                )));
            }
            if is_constant(dict, "Nat.instDvd") && has(env, &["Nat", "decidable_dvd"]) {
                return Ok(Some(apply(
                    constant("Nat.decidable_dvd"),
                    [lhs.clone(), rhs.clone()],
                )));
            }
        }
        if let Some((head, args)) = application(prop) {
            let env = &self.txn.env;
            if args.len() == 3 && is_constant(&args[0], "Bool") {
                if head == Name::from_components(["Eq"]) && has(env, &["instDecidableEqBool"]) {
                    return Ok(Some(apply(
                        constant("instDecidableEqBool"),
                        [args[1].clone(), args[2].clone()],
                    )));
                }
                if head == Name::from_components(["Ne"])
                    && has(env, &["instDecidableEqBool"])
                    && has(env, &["instDecidableNot"])
                {
                    let eq = replay::equation(constant("Bool"), args[1].clone(), args[2].clone());
                    let dec_eq = apply(
                        constant("instDecidableEqBool"),
                        [args[1].clone(), args[2].clone()],
                    );
                    return Ok(Some(apply(constant("instDecidableNot"), [eq, dec_eq])));
                }
            }
            if head == Name::from_components(["Dvd", "dvd"]) && args.len() == 4 {
                if is_constant(&args[0], "Int")
                    && is_constant(&args[1], "Int.instDvd")
                    && has(env, &["Int", "decidableDvd"])
                {
                    return Ok(Some(apply(
                        constant("Int.decidableDvd"),
                        [args[2].clone(), args[3].clone()],
                    )));
                }
                if is_constant(&args[0], "Nat")
                    && is_constant(&args[1], "Nat.instDvd")
                    && has(env, &["Nat", "decidable_dvd"])
                {
                    return Ok(Some(apply(
                        constant("Nat.decidable_dvd"),
                        [args[2].clone(), args[3].clone()],
                    )));
                }
            }
        }
        if let Some(inner) = negated(prop)
            && has(&self.txn.env, &["instDecidableNot"])
            && let Some(d_inner) = self.canonical_decidable_expr(&inner, registered, depth + 1)?
        {
            return Ok(Some(apply(constant("instDecidableNot"), [inner, d_inner])));
        }
        for (conn, inst) in [
            ("And", "instDecidableAnd"),
            ("Or", "instDecidableOr"),
            ("Iff", "instDecidableIff"),
        ] {
            if let Some((left, right)) = binary(prop, conn)
                && has(&self.txn.env, &[inst])
                && let Some(dl) = self.canonical_decidable_expr(&left, registered, depth + 1)?
                && let Some(dr) = self.canonical_decidable_expr(&right, registered, depth + 1)?
            {
                return Ok(Some(apply(constant(inst), [left, right, dl, dr])));
            }
        }
        Ok(None)
    }

    fn omega_canonical_decidable(
        &mut self,
        proposition: &Expr,
        depth: u8,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if !self.txn.env.contains(&Name::from_components([
            "Lean",
            "Omega",
            "Constraint",
            "sat'",
        ])) {
            return Ok(None);
        }
        self.canonical_decidable_expr(proposition, None, depth)
    }

    fn omega_decidable_cached(
        &mut self,
        proposition: &Expr,
        cache: &mut HashMap<Expr, (Expr, bool)>,
        can_cache_fallback: bool,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        if let Some(cached) = cache.get(proposition) {
            return Ok(cached.clone());
        }
        if let Some(dictionary) = self.omega_canonical_decidable(proposition, 0)? {
            let entry = (dictionary, false);
            cache.insert(proposition.clone(), entry.clone());
            return Ok(entry);
        }
        let entry = self.omega_decidable(proposition)?;
        if can_cache_fallback || !entry.0.has_fvar() {
            cache.insert(proposition.clone(), entry.clone());
        }
        Ok(entry)
    }

    /// Construct a direct kernel-checked `Int` proof for elementary goals
    /// (concrete integer order, non-negative cast order, definitional cast
    /// equalities, `Ne` via `<`, `¬ (a < b)`/`¬ (a ≤ b)`/`a < b`/`a ≤ b`
    /// negation flips, single-hypothesis shifted bounds `m' ≤ x ⊢ m ≤/< x + k`,
    /// pinned integer equality `¬ (c+1 ≤ x), m ≤ x + k ⊢ x = c`, and direct
    /// two-hypothesis contradictions `m₁ ≤ x, x + k ≤ m₂ ⊢ False`) before
    /// falling back to `Decidable.byContradiction` + `Lean.Omega.IntList` replay.
    fn try_direct_int_omega_proof(
        &mut self,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let env_has = |env: &crate::Environment, names: &[&[&str]]| {
            names
                .iter()
                .all(|parts| env.contains(&Name::from_components(parts.iter().copied())))
        };
        let int_le_expr = |a: Expr, b: Expr| {
            apply(
                Expr::const_(Name::from_components(["LE", "le"]), vec![Level::zero()]),
                [constant("Int"), constant("Int.instLEInt"), a, b],
            )
        };
        let int_lt_expr = |a: Expr, b: Expr| {
            apply(
                Expr::const_(Name::from_components(["LT", "lt"]), vec![Level::zero()]),
                [constant("Int"), constant("Int.instLTInt"), a, b],
            )
        };
        let int_add_expr = |a: Expr, b: Expr| {
            let inst_hadd = apply(
                Expr::const_(Name::from_components(["instHAdd"]), vec![Level::zero()]),
                [constant("Int"), constant("Int.instAdd")],
            );
            apply(
                Expr::const_(
                    Name::from_components(["HAdd", "hAdd"]),
                    vec![Level::zero(), Level::zero(), Level::zero()],
                ),
                [
                    constant("Int"),
                    constant("Int"),
                    constant("Int"),
                    inst_hadd,
                    a,
                    b,
                ],
            )
        };
        let not_expr = |p: Expr| Expr::app(constant("Not"), p);
        let target_stripped = strip_mdata_and_ascription(target);

        // Direct 2-hypothesis contradiction: `m₁ ≤ x` and `x + k ≤ m₂` with `m₁ + k > m₂`.
        if is_constant(target_stripped, "False")
            && matches!(
                self.txn
                    .env
                    .find(&Name::from_components(["Int", "NonNeg", "mk"])),
                Some(ConstantInfo::Ctor(_))
            )
            && env_has(
                &self.txn.env,
                &[
                    &["Not"],
                    &["LE", "le"],
                    &["LT", "lt"],
                    &["HAdd", "hAdd"],
                    &["instHAdd"],
                    &["Int", "instAdd"],
                    &["Int", "instLEInt"],
                    &["Int", "instLTInt"],
                    &["Iff", "mpr"],
                    &["Int", "not_le"],
                    &["Int", "le_trans"],
                    &["Int", "add_le_add_right"],
                ],
            )
        {
            let mut lower_bounds: Vec<(FVarId, Expr, i64, Expr)> = Vec::new();
            let mut upper_shifts: Vec<(FVarId, Expr, Expr, i64, Expr, i64)> = Vec::new();
            for decl in self.txn.lctx.decls() {
                if self.is_matrix_hypothesis(decl)
                    || decl.type_.has_expr_mvar()
                    || decl.type_.has_level_mvar()
                {
                    continue;
                }
                let Some(c) = comparison(strip_mdata_and_ascription(&decl.type_)) else {
                    continue;
                };
                if c.natural || !matches!(c.relation, Relation::Le) {
                    continue;
                }
                if let Some(m1) = int_defeq_literal(&c.left, 0) {
                    lower_bounds.push((decl.id.clone(), c.left.clone(), m1, c.right.clone()));
                }
                if let Some((Binary::Add, x, k_expr)) = normalize::binary_expression(&c.left, "Int")
                    && let Some(k) = int_defeq_literal(&k_expr, 0)
                    && let Some(m2) = int_defeq_literal(&c.right, 0)
                {
                    upper_shifts.push((decl.id.clone(), x, k_expr, k, c.right, m2));
                }
            }
            for (h_lo_id, m1_expr, m1, x_lo) in &lower_bounds {
                for (h_hi_id, x_hi, k_expr, k, m2_expr, m2) in &upper_shifts {
                    if let Some(m1_plus_k) = m1.checked_add(*k)
                        && m1_plus_k > *m2
                        && let Some(diff) = m1_plus_k
                            .checked_sub(*m2)
                            .and_then(|d| d.checked_sub(1))
                            .and_then(|d| u64::try_from(d).ok())
                        && x_lo.is_alpha_equiv(x_hi)
                    {
                        let m1_k = int_add_expr(m1_expr.clone(), k_expr.clone());
                        let x_k = int_add_expr(x_lo.clone(), k_expr.clone());
                        let h_shift = apply(
                            constant("Int.add_le_add_right"),
                            [
                                m1_expr.clone(),
                                x_lo.clone(),
                                Expr::fvar(h_lo_id.clone()),
                                k_expr.clone(),
                            ],
                        );
                        let h_absurd_le = apply(
                            constant("Int.le_trans"),
                            [
                                m1_k.clone(),
                                x_k,
                                m2_expr.clone(),
                                h_shift,
                                Expr::fvar(h_hi_id.clone()),
                            ],
                        );
                        let h_strict = apply(
                            constant("Int.NonNeg.mk"),
                            [Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(
                                diff,
                            )))],
                        );
                        let h_not_le = apply(
                            constant("Iff.mpr"),
                            [
                                not_expr(int_le_expr(m1_k.clone(), m2_expr.clone())),
                                int_lt_expr(m2_expr.clone(), m1_k.clone()),
                                apply(constant("Int.not_le"), [m1_k, m2_expr.clone()]),
                                h_strict,
                            ],
                        );
                        return Ok(Some(Expr::app(h_not_le, h_absurd_le)));
                    }
                }
            }
            return Ok(None);
        }

        // Direct negation of an Int comparison: `¬ (a < b)` from `b ≤ a`, or `¬ (a ≤ b)` from `b < a`.
        if let Some(inner) = negated(target_stripped)
            && let Some(inner_cmp) = comparison(strip_mdata_and_ascription(&inner))
            && !inner_cmp.natural
            && env_has(
                &self.txn.env,
                &[
                    &["Not"],
                    &["LE", "le"],
                    &["LT", "lt"],
                    &["Int", "instLEInt"],
                    &["Int", "instLTInt"],
                    &["Iff", "mpr"],
                    &["Int", "not_lt"],
                    &["Int", "not_le"],
                ],
            )
        {
            let flipped_rel = match inner_cmp.relation {
                Relation::Lt => Some((Relation::Le, "Int.not_lt")),
                Relation::Le => Some((Relation::Lt, "Int.not_le")),
                _ => None,
            };
            if let Some((need_rel, lemma_name)) = flipped_rel {
                let mut found_proof = None;
                for decl in self.txn.lctx.decls().iter().rev() {
                    if self.is_matrix_hypothesis(decl)
                        || decl.type_.has_expr_mvar()
                        || decl.type_.has_level_mvar()
                    {
                        continue;
                    }
                    if let Some(hc) = comparison(strip_mdata_and_ascription(&decl.type_))
                        && !hc.natural
                        && hc.relation == need_rel
                        && hc.left.is_alpha_equiv(&inner_cmp.right)
                        && hc.right.is_alpha_equiv(&inner_cmp.left)
                    {
                        found_proof = Some(Expr::fvar(decl.id.clone()));
                        break;
                    }
                }
                let (inner_prop, flipped_prop) = match need_rel {
                    Relation::Le => (
                        int_lt_expr(inner_cmp.left.clone(), inner_cmp.right.clone()),
                        int_le_expr(inner_cmp.right.clone(), inner_cmp.left.clone()),
                    ),
                    Relation::Lt => (
                        int_le_expr(inner_cmp.left.clone(), inner_cmp.right.clone()),
                        int_lt_expr(inner_cmp.right.clone(), inner_cmp.left.clone()),
                    ),
                    _ => unreachable!(),
                };
                if found_proof.is_none() {
                    found_proof = self.try_direct_int_omega_proof(&flipped_prop)?;
                }
                if let Some(pf) = found_proof {
                    return Ok(Some(apply(
                        constant("Iff.mpr"),
                        [
                            not_expr(inner_prop),
                            flipped_prop,
                            apply(constant(lemma_name), [inner_cmp.left, inner_cmp.right]),
                            pf,
                        ],
                    )));
                }
            }
            return Ok(None);
        }

        let Some(goal_cmp) = comparison(target_stripped) else {
            return Ok(None);
        };
        if goal_cmp.natural {
            return Ok(None);
        }
        if matches!(goal_cmp.relation, Relation::Ne)
            && env_has(
                &self.txn.env,
                &[
                    &["LT", "lt"],
                    &["Int", "instLTInt"],
                    &["Int", "ne_of_gt"],
                    &["Int", "ne_of_lt"],
                ],
            )
        {
            let lt_ba = int_lt_expr(goal_cmp.right.clone(), goal_cmp.left.clone());
            if let Some(pf) = self.try_direct_int_omega_proof(&lt_ba)? {
                return Ok(Some(apply(
                    constant("Int.ne_of_gt"),
                    [goal_cmp.left, goal_cmp.right, pf],
                )));
            }
            let lt_ab = int_lt_expr(goal_cmp.left.clone(), goal_cmp.right.clone());
            if let Some(pf) = self.try_direct_int_omega_proof(&lt_ab)? {
                return Ok(Some(apply(
                    constant("Int.ne_of_lt"),
                    [goal_cmp.left, goal_cmp.right, pf],
                )));
            }
            return Ok(None);
        }
        if matches!(goal_cmp.relation, Relation::Eq) {
            if let (Some(m), Some(n)) = (
                int_defeq_of_nat(&goal_cmp.left, 0),
                int_defeq_of_nat(&goal_cmp.right, 0),
            ) && m.is_alpha_equiv(&n)
            {
                return Ok(Some(replay::reflexivity(constant("Int"), goal_cmp.right)));
            }
            // Pinned integer equality `x = c` from `¬ (c + 1 ≤ x)` and `m ≤ x + k` with `m - k = c`.
            if let Some(c_val) = int_defeq_literal(&goal_cmp.right, 0)
                && let Some(c_plus_1) = c_val.checked_add(1)
                && env_has(
                    &self.txn.env,
                    &[
                        &["Not"],
                        &["LE", "le"],
                        &["LT", "lt"],
                        &["Int", "instLEInt"],
                        &["Int", "instLTInt"],
                        &["Iff", "mp"],
                        &["Int", "not_le"],
                        &["Int", "le_sub_one_of_lt"],
                        &["Int", "sub_right_le_of_le_add"],
                        &["Int", "le_antisymm"],
                    ],
                )
            {
                let mut upper_pf = None;
                let mut lower_pf = None;
                for decl in self.txn.lctx.decls().iter().rev() {
                    if self.is_matrix_hypothesis(decl)
                        || decl.type_.has_expr_mvar()
                        || decl.type_.has_level_mvar()
                    {
                        continue;
                    }
                    let ty = strip_mdata_and_ascription(&decl.type_);
                    if upper_pf.is_none()
                        && let Some(inner) = negated(ty)
                        && let Some(hc) = comparison(strip_mdata_and_ascription(&inner))
                        && !hc.natural
                        && matches!(hc.relation, Relation::Le)
                        && int_defeq_literal(&hc.left, 0) == Some(c_plus_1)
                        && hc.right.is_alpha_equiv(&goal_cmp.left)
                    {
                        let lt_pf = apply(
                            constant("Iff.mp"),
                            [
                                not_expr(int_le_expr(hc.left.clone(), hc.right.clone())),
                                int_lt_expr(hc.right.clone(), hc.left.clone()),
                                apply(constant("Int.not_le"), [hc.left.clone(), hc.right.clone()]),
                                Expr::fvar(decl.id.clone()),
                            ],
                        );
                        upper_pf = Some(apply(
                            constant("Int.le_sub_one_of_lt"),
                            [hc.right, hc.left, lt_pf],
                        ));
                    }
                    if lower_pf.is_none()
                        && let Some(hc) = comparison(ty)
                        && !hc.natural
                        && matches!(hc.relation, Relation::Le)
                        && let Some(m_val) = int_defeq_literal(&hc.left, 0)
                        && let Some((Binary::Add, x, k_expr)) =
                            normalize::binary_expression(&hc.right, "Int")
                        && let Some(k_val) = int_defeq_literal(&k_expr, 0)
                        && m_val.checked_sub(k_val) == Some(c_val)
                        && x.is_alpha_equiv(&goal_cmp.left)
                    {
                        lower_pf = Some(apply(
                            constant("Int.sub_right_le_of_le_add"),
                            [hc.left, x, k_expr, Expr::fvar(decl.id.clone())],
                        ));
                    }
                    if upper_pf.is_some() && lower_pf.is_some() {
                        break;
                    }
                }
                if let (Some(up), Some(lo)) = (upper_pf, lower_pf) {
                    return Ok(Some(apply(
                        constant("Int.le_antisymm"),
                        [goal_cmp.left, goal_cmp.right, up, lo],
                    )));
                }
            }
            return Ok(None);
        }
        if !matches!(goal_cmp.relation, Relation::Le | Relation::Lt) {
            return Ok(None);
        }
        if matches!(
            self.txn
                .env
                .find(&Name::from_components(["Int", "NonNeg", "mk"])),
            Some(ConstantInfo::Ctor(_))
        ) && let (Some(a), Some(b)) = (
            int_defeq_literal(&goal_cmp.left, 0),
            int_defeq_literal(&goal_cmp.right, 0),
        ) {
            let diff = match goal_cmp.relation {
                Relation::Le if a <= b => b.checked_sub(a).and_then(|d| u64::try_from(d).ok()),
                Relation::Lt if a < b => b
                    .checked_sub(a)
                    .and_then(|d| d.checked_sub(1))
                    .and_then(|d| u64::try_from(d).ok()),
                _ => None,
            };
            if let Some(d) = diff {
                return Ok(Some(apply(
                    constant("Int.NonNeg.mk"),
                    [Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(d)))],
                )));
            }
        }
        // Direct negated-hypothesis flip: `¬ (b ≤ a) ⊢ a < b` or `¬ (b < a) ⊢ a ≤ b`.
        if env_has(
            &self.txn.env,
            &[
                &["Not"],
                &["LE", "le"],
                &["LT", "lt"],
                &["Int", "instLEInt"],
                &["Int", "instLTInt"],
                &["Iff", "mp"],
                &["Int", "not_le"],
                &["Int", "not_lt"],
            ],
        ) {
            let (need_rel, lemma_name) = match goal_cmp.relation {
                Relation::Lt => (Relation::Le, "Int.not_le"),
                Relation::Le => (Relation::Lt, "Int.not_lt"),
                _ => unreachable!(),
            };
            for decl in self.txn.lctx.decls().iter().rev() {
                if self.is_matrix_hypothesis(decl)
                    || decl.type_.has_expr_mvar()
                    || decl.type_.has_level_mvar()
                {
                    continue;
                }
                if let Some(inner) = negated(strip_mdata_and_ascription(&decl.type_))
                    && let Some(hc) = comparison(strip_mdata_and_ascription(&inner))
                    && !hc.natural
                    && hc.relation == need_rel
                    && hc.left.is_alpha_equiv(&goal_cmp.right)
                    && hc.right.is_alpha_equiv(&goal_cmp.left)
                {
                    let (inner_prop, goal_prop) = match goal_cmp.relation {
                        Relation::Lt => (
                            int_le_expr(hc.left.clone(), hc.right.clone()),
                            int_lt_expr(goal_cmp.left.clone(), goal_cmp.right.clone()),
                        ),
                        Relation::Le => (
                            int_lt_expr(hc.left.clone(), hc.right.clone()),
                            int_le_expr(goal_cmp.left.clone(), goal_cmp.right.clone()),
                        ),
                        _ => unreachable!(),
                    };
                    return Ok(Some(apply(
                        constant("Iff.mp"),
                        [
                            not_expr(inner_prop),
                            goal_prop,
                            apply(constant(lemma_name), [hc.left, hc.right]),
                            Expr::fvar(decl.id.clone()),
                        ],
                    )));
                }
            }
        }
        // Single-hypothesis shifted bound: `m' ≤ x ⊢ m ≤ x + k` or `m' ≤ x ⊢ m < x + k`.
        if matches!(
            self.txn
                .env
                .find(&Name::from_components(["Int", "NonNeg", "mk"])),
            Some(ConstantInfo::Ctor(_))
        ) && let Some(m_val) = int_defeq_literal(&goal_cmp.left, 0)
            && let Some((Binary::Add, x, k_expr)) =
                normalize::binary_expression(&goal_cmp.right, "Int")
            && let Some(k_val) = int_defeq_literal(&k_expr, 0)
            && env_has(
                &self.txn.env,
                &[
                    &["HAdd", "hAdd"],
                    &["instHAdd"],
                    &["Int", "instAdd"],
                    &["Int", "add_le_add_right"],
                    &["Int", "le_trans"],
                    &["Int", "lt_of_lt_of_le"],
                ],
            )
        {
            for decl in self.txn.lctx.decls().iter().rev() {
                if self.is_matrix_hypothesis(decl)
                    || decl.type_.has_expr_mvar()
                    || decl.type_.has_level_mvar()
                {
                    continue;
                }
                if let Some(hc) = comparison(strip_mdata_and_ascription(&decl.type_))
                    && !hc.natural
                    && matches!(hc.relation, Relation::Le)
                    && let Some(m_prime) = int_defeq_literal(&hc.left, 0)
                    && let Some(shifted) = m_prime.checked_add(k_val)
                    && hc.right.is_alpha_equiv(&x)
                {
                    let diff = match goal_cmp.relation {
                        Relation::Le if m_val <= shifted => shifted
                            .checked_sub(m_val)
                            .and_then(|d| u64::try_from(d).ok()),
                        Relation::Lt if m_val < shifted => shifted
                            .checked_sub(m_val)
                            .and_then(|d| d.checked_sub(1))
                            .and_then(|d| u64::try_from(d).ok()),
                        _ => None,
                    };
                    if let Some(d) = diff {
                        let m_prime_k = int_add_expr(hc.left.clone(), k_expr.clone());
                        let x_k = int_add_expr(x.clone(), k_expr.clone());
                        let h_lit = apply(
                            constant("Int.NonNeg.mk"),
                            [Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(d)))],
                        );
                        let h_shifted = apply(
                            constant("Int.add_le_add_right"),
                            [hc.left, x, Expr::fvar(decl.id.clone()), k_expr],
                        );
                        let trans_lemma = match goal_cmp.relation {
                            Relation::Le => "Int.le_trans",
                            Relation::Lt => "Int.lt_of_lt_of_le",
                            _ => unreachable!(),
                        };
                        return Ok(Some(apply(
                            constant(trans_lemma),
                            [goal_cmp.left, m_prime_k, x_k, h_lit, h_shifted],
                        )));
                    }
                }
            }
        }
        if let (Some(m), Some(n)) = (
            int_defeq_of_nat(&goal_cmp.left, 0),
            int_defeq_of_nat(&goal_cmp.right, 0),
        ) && matches!(
            self.txn.env.find(&Name::from_components(["Int", "ofNat"])),
            Some(ConstantInfo::Ctor(_))
        ) && matches!(
            self.txn
                .env
                .find(&Name::from_components(["Nat", "le", "refl"])),
            Some(ConstantInfo::Ctor(_))
        ) && matches!(
            self.txn
                .env
                .find(&Name::from_components(["Nat", "le", "step"])),
            Some(ConstantInfo::Ctor(_))
        ) && matches!(
            self.txn.env.find(&Name::from_components(["Nat", "succ"])),
            Some(ConstantInfo::Ctor(_))
        ) && self
            .txn
            .env
            .contains(&Name::from_components(["Nat", "zero_le"]))
            && self
                .txn
                .env
                .contains(&Name::from_components(["Nat", "succ_le_succ"]))
            && self.txn.env.contains(&Name::from_components([
                "Lean",
                "Omega",
                "Int",
                "ofNat_le_of_le",
            ]))
        {
            let (m_base, mut m_k) = nat_defeq_offset(&m);
            let (n_base, n_k) = nat_defeq_offset(&n);
            if matches!(goal_cmp.relation, Relation::Lt) {
                m_k = m_k.saturating_add(1);
            }
            if let Some(m0) = small_numeral(&m_base)
                && let Ok(m0) = u32::try_from(m0)
                && let Some(m_total) = m0.checked_add(m_k)
                && m_total <= n_k
            {
                let zero = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(0)));
                let rhs_rem = nat_succ_chain(n_base, n_k - m_total);
                let base_proof = apply(constant("Nat.zero_le"), [rhs_rem.clone()]);
                let nat_proof = nat_succ_le_succ_chain(&zero, &rhs_rem, m_total, base_proof);
                let lhs_nat = nat_succ_chain(zero, m_total);
                return Ok(Some(apply(
                    constant("Lean.Omega.Int.ofNat_le_of_le"),
                    [lhs_nat, n, nat_proof],
                )));
            }
            if m_base.is_alpha_equiv(&n_base) && m_k <= n_k {
                let lhs_nat = nat_succ_chain(m_base, m_k);
                let base_proof = apply(constant("Nat.le.refl"), [lhs_nat.clone()]);
                let nat_proof = nat_le_step_chain(&lhs_nat, &n_base, m_k, n_k, base_proof);
                return Ok(Some(apply(
                    constant("Lean.Omega.Int.ofNat_le_of_le"),
                    [lhs_nat, n, nat_proof],
                )));
            }
        }
        Ok(None)
    }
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
        // Context-free elementary `Nat`/`Int` proofs are kernel-checked and
        // proof-irrelevant, avoiding O(|lctx|) default-transparency unification
        // sweeps inside `matching_assumption` on trivial numeric subgoals.
        let initial_target = self.instantiate(&goal.target)?;
        if !initial_target.has_expr_mvar()
            && !initial_target.has_level_mvar()
            && self.omega_is_proposition(&initial_target)?
        {
            if let Some(proof) = self.try_direct_int_omega_proof(&initial_target)? {
                return self.close_proof_goal(goal, proof);
            }
            if let Some(proof) =
                self.try_direct_nat_omega_proof(&initial_target, &VecDeque::new())?
            {
                return self.close_proof_goal(goal, proof);
            }
        }
        // The pin tries assumption once before falseOrByContra introduces binders.
        if let Some(proof) = self.matching_assumption(&goal)? {
            return self.close_proof_goal(goal, proof);
        }
        let initial_lctx_len = self.txn.lctx.decls().len();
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
        if is_constant(strip_mdata_and_ascription(&goal.target), "False")
            && let Some(proof) = self.try_direct_int_omega_proof(&goal.target)?
        {
            return self.close_proof_goal(goal, proof);
        }
        let locals = self.txn.lctx.decls().to_vec();
        let mut pending = VecDeque::new();
        let mut introduced_locals = Vec::new();
        for (idx, local) in locals.into_iter().enumerate().rev() {
            self.tick()?;
            if self.is_matrix_hypothesis(&local) {
                continue;
            }
            let raw_ty = strip_mdata_and_ascription(&local.type_);
            if matches!(raw_ty.node(), ExprNode::Sort { .. })
                || is_constant(raw_ty, "Nat")
                || is_constant(raw_ty, "Int")
                || is_constant(raw_ty, "Bool")
            {
                continue;
            }
            if !self.omega_is_proposition(&local.type_)? {
                continue;
            }
            if idx >= initial_lctx_len {
                introduced_locals.push((local.type_.clone(), Expr::fvar(local.id.clone())));
            }
            pending.push_back((local.type_, Expr::fvar(local.id)));
        }
        if let Some(proof) = self.try_direct_int_omega_proof(&goal.target)? {
            return self.close_proof_goal(goal, proof);
        }
        if let Some(proof) = self.try_direct_nat_omega_proof(&goal.target, &pending)? {
            return self.close_proof_goal(goal, proof);
        }
        // For goals mentioning `Int.toNat`, try a lightweight pass first that
        // emits paired `Int.toNat_sub_toNat_neg` linear equalities without
        // expanding every `Int.toNat` into `max a 0` bounds and dichotomies
        // (falling back to the full pass when bounds or case splits are needed).
        let mut goal_fvars = HashSet::new();
        let mut goal_consts = HashSet::new();
        let need_goal_analysis = !is_constant(&goal.target, "False")
            || (!pending.is_empty() && !introduced_locals.is_empty());
        if need_goal_analysis {
            collect_fvars_and_consts(&goal.target, &mut goal_fvars, &mut goal_consts);
            for (ty, _) in &introduced_locals {
                collect_fvars_and_consts(ty, &mut goal_fvars, &mut goal_consts);
            }
        }
        let focused_pending = if !pending.is_empty() && !goal_fvars.is_empty() {
            let mut focused = VecDeque::new();
            for (ty, proof) in &pending {
                let is_introduced = introduced_locals
                    .iter()
                    .any(|(_, intro_proof)| intro_proof == proof);
                if is_introduced || omega_hyp_is_goal_focused(ty, &goal_fvars, &goal_consts) {
                    focused.push_back((ty.clone(), proof.clone()));
                }
            }
            (focused.len() < pending.len()).then_some(focused)
        } else {
            None
        };
        if !is_constant(&goal.target, "False")
            && goal_consts.contains(&Name::from_components(["Int", "toNat"]))
        {
            let light_facts = focused_pending.clone().unwrap_or_else(|| pending.clone());
            match self.omega_proof_from_facts_configured(&goal.target, light_facts, 16, true) {
                Ok(value) => return self.close_proof_goal(goal, value),
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::Tactic(
                        TacticError::ArithmeticNoContradiction | TacticError::ArithmeticUnsupported,
                    )
                    | SourceInferenceError::ArithmeticInconclusive(_),
                )) => {}
                Err(err) => return Err(err),
            }
        }
        // When the context carries unrelated hypotheses (e.g. auxiliary `div`/`mod`/
        // `natAbs`/`sign`/`Iff` facts from earlier proof steps), try solving first
        // with only the goal-relevant subset of hypotheses (those whose free
        // variables and non-linear helper constants are contained in the goal and
        // its introduced negation binders), falling back to the full context on
        // `ArithmeticNoContradiction` or fuel exhaustion.
        if !pending.is_empty()
            && (!is_constant(&goal.target, "False") || !introduced_locals.is_empty())
        {
            // For conditional arithmetic goals (e.g. `a/d + 1 = a/d + ite .. + ite ..`),
            // try proving the goal purely from itself + introduced binders first so
            // unrelated context hypotheses (`div`/`mod`/divisibility) do not bloat
            // every branch leaf's `LinearCombo` vectors.
            if !is_constant(&goal.target, "False")
                && goal_consts.contains(&Name::from_components(["ite"]))
            {
                let self_only: VecDeque<_> = introduced_locals.iter().cloned().collect();
                match self.omega_proof_from_facts_with_fuel(&goal.target, self_only, 32) {
                    Ok(value) => return self.close_proof_goal(goal, value),
                    Err(NatDefinitionElabError::Inference(
                        SourceInferenceError::Tactic(
                            TacticError::ArithmeticNoContradiction
                            | TacticError::ArithmeticUnsupported,
                        )
                        | SourceInferenceError::ArithmeticInconclusive(_),
                    )) => {}
                    Err(err) => return Err(err),
                }
            }
            if let Some(focused) = focused_pending {
                match self.omega_proof_from_facts_with_fuel(&goal.target, focused, 64) {
                    Ok(value) => return self.close_proof_goal(goal, value),
                    Err(NatDefinitionElabError::Inference(
                        SourceInferenceError::Tactic(
                            TacticError::ArithmeticNoContradiction
                            | TacticError::ArithmeticUnsupported,
                        )
                        | SourceInferenceError::ArithmeticInconclusive(_),
                    )) => {}
                    Err(err) => return Err(err),
                }
            }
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
        // `m0 + lhs_k ≤ rhs_base + rhs_k` (`m0 + lhs_k ≤ rhs_k`) via `Nat.succ_le_succ^(m0+lhs_k) (Nat.zero_le _)`.
        if let Some(m0) = small_numeral(&lhs_base)
            && let Ok(m0) = u32::try_from(m0)
            && let Some(m_total) = m0.checked_add(lhs_k)
            && m_total <= rhs_k
            && self
                .txn
                .env
                .contains(&Name::from_components(["Nat", "zero_le"]))
            && self
                .txn
                .env
                .contains(&Name::from_components(["Nat", "succ_le_succ"]))
        {
            let zero = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(0)));
            let rhs_rem = nat_succ_chain(rhs_base, rhs_k - m_total);
            let base_proof = apply(constant("Nat.zero_le"), [rhs_rem.clone()]);
            return Ok(Some(nat_succ_le_succ_chain(
                &zero, &rhs_rem, m_total, base_proof,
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
        pending: VecDeque<(Expr, Expr)>,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.omega_proof_from_facts_with_fuel(target, pending, 256)
    }

    fn omega_proof_from_facts_with_fuel(
        &mut self,
        target: &Expr,
        pending: VecDeque<(Expr, Expr)>,
        fuel: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.omega_proof_from_facts_configured(target, pending, fuel, false)
    }

    fn omega_proof_from_facts_configured(
        &mut self,
        target: &Expr,
        pending: VecDeque<(Expr, Expr)>,
        mut fuel: usize,
        to_nat_lightweight: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut tagged: VecDeque<(Expr, Expr, FactOrigin)> = pending
            .into_iter()
            .map(|(prop, proof)| (prop, proof, FactOrigin::Hypothesis))
            .collect();
        let mut decidable_cache = HashMap::new();
        let value = if is_constant(target, "False") {
            self.omega_refute(
                Facts::new_with_mode(tagged, to_nat_lightweight),
                &mut fuel,
                &mut decidable_cache,
                0,
            )?
        } else {
            let (dictionary, classical) =
                self.omega_decidable_cached(target, &mut decidable_cache, true)?;
            let negative = not(target.clone());
            let saved = self.txn.lctx.clone();
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                id.0.clone(),
                negative.clone(),
                BinderInfo::Default,
            );
            // Put the negated goal first so goal atoms receive the lowest
            // coordinates in `Normalization` (shrinking used `LinearCombo`
            // vectors when unrelated hypotheses are also in context).
            tagged.push_front((negative.clone(), Expr::fvar(id.clone()), FactOrigin::Goal));
            let result = self.omega_refute(
                Facts::new_with_mode(tagged, to_nat_lightweight),
                &mut fuel,
                &mut decidable_cache,
                0,
            );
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
        let mut deferred_to_nat_neg_bases = Vec::new();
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
                && int_defeq_of_nat(&a, 0).is_none()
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
            // The pin's `Frontend.lean:289`: `normalize.rs` rewrites `(a.toNat : Int)`
            // directly to `max a 0` via `Int.toNat_eq_max`; scan `max a 0` here so
            // `omega_conditional_parts` emits its non-branching bounds and dichotomy.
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
                if !facts.to_nat_lightweight {
                    let max_a_0 = apply(
                        Expr::const_(Name::from_components(["Max", "max"]), vec![Level::zero()]),
                        [
                            constant("Int"),
                            constant("Int.instMax"),
                            a.clone(),
                            integer(&BigInt::zero()),
                        ],
                    );
                    pending.push(max_a_0);
                }
                // When both `base.toNat` and `(-base).toNat` appear in the same goal
                // (e.g. `toRat_mul` with 6 `.toNat` terms), add the non-branching
                // linear identity `Int.toNat_sub_toNat_neg base : ↑base.toNat - ↑(-base).toNat = base`
                // so the linear solver discharges paired casts without 2^k case splits.
                let neg_base = unary(&a, "Int.neg").or_else(|| {
                    let (head, args) = application(&a)?;
                    (head == Name::from_components(["Neg", "neg"])
                        && args.len() == 3
                        && is_constant(&args[0], "Int")
                        && is_constant(&args[1], "Int.instNegInt"))
                    .then(|| args[2].clone())
                });
                if let Some(base) = neg_base
                    && facts.to_nats.contains(&base)
                {
                    deferred_to_nat_neg_bases.push(base);
                } else {
                    let neg_a = apply(
                        Expr::const_(Name::from_components(["Neg", "neg"]), vec![Level::zero()]),
                        [constant("Int"), constant("Int.instNegInt"), a.clone()],
                    );
                    if facts.to_nats.contains(&neg_a)
                        || facts
                            .to_nats
                            .contains(&apply(constant("Int.neg"), [a.clone()]))
                    {
                        deferred_to_nat_neg_bases.push(a);
                    }
                }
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
        // Emit paired `Int.toNat_sub_toNat_neg` linear identities before
        // dichotomies so `↑n.toNat - ↑(-n).toNat = n` resolves paired casts
        // without branching. Match both `Thm` and proof-erased module-imported
        // `Axiom` signatures (`info.constant_val().type_`).
        if !deferred_to_nat_neg_bases.is_empty()
            && let Some(info) = self
                .txn
                .env
                .find(&Name::from_components(["Int", "toNat_sub_toNat_neg"]))
                .cloned()
            && matches!(info, ConstantInfo::Thm(_) | ConstantInfo::Axiom(_))
            && info.constant_val().level_params.is_empty()
            && let ExprNode::ForallE { body, .. } = info.constant_val().type_.node()
        {
            let mut emitted = HashSet::new();
            for base in deferred_to_nat_neg_bases {
                if emitted.insert(base.clone()) {
                    let proposition = self.substitute(body, &base)?;
                    facts.push_front_with_origin(
                        proposition,
                        apply(constant("Int.toNat_sub_toNat_neg"), [base]),
                        FactOrigin::Tautology,
                    )?;
                }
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
        origin: FactOrigin,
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
        if origin.is_nontautological() {
            facts.has_nontautological_linear = true;
        }
        Ok(())
    }

    fn omega_comparison_fact(
        &mut self,
        c: Comparison,
        proof: Expr,
        origin: FactOrigin,
        facts: &mut Facts,
    ) -> Result<(), NatDefinitionElabError> {
        match c.relation {
            Relation::Le | Relation::Lt => self.omega_linear_fact(c, proof, origin, facts),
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
                        origin,
                        facts,
                    )?;
                }
                Ok(())
            }
            Relation::Ne => {
                // Over `Nat`, `a ≠ 0` (and `0 ≠ a`) is directly `0 < a` via
                // `Nat.pos_of_ne_zero`, avoiding a spurious `a < 0 ∨ 0 < a` split.
                if c.natural
                    && self
                        .txn
                        .env
                        .contains(&Name::from_components(["Nat", "pos_of_ne_zero"]))
                {
                    if small_numeral(&c.right) == Some(0) {
                        let evidence =
                            apply(constant("Nat.pos_of_ne_zero"), [c.left.clone(), proof]);
                        return self.omega_linear_fact(
                            Comparison {
                                relation: Relation::Lt,
                                natural: true,
                                left: standard_zero(true),
                                right: c.left,
                            },
                            evidence,
                            origin,
                            facts,
                        );
                    }
                    if small_numeral(&c.left) == Some(0)
                        && self
                            .txn
                            .env
                            .contains(&Name::from_components(["Ne", "symm"]))
                    {
                        let symm = apply(
                            Expr::const_(Name::from_components(["Ne", "symm"]), vec![Level::one()]),
                            [constant("Nat"), c.left, c.right.clone(), proof],
                        );
                        let evidence =
                            apply(constant("Nat.pos_of_ne_zero"), [c.right.clone(), symm]);
                        return self.omega_linear_fact(
                            Comparison {
                                relation: Relation::Lt,
                                natural: true,
                                left: standard_zero(true),
                                right: c.right,
                            },
                            evidence,
                            origin,
                            facts,
                        );
                    }
                }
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
                facts.push_with_origin(
                    or(relation_expression(&first), relation_expression(&second)),
                    apply(
                        constant(if c.natural {
                            "Nat.lt_or_gt_of_ne"
                        } else {
                            "Int.lt_or_gt_of_ne"
                        }),
                        [c.left, c.right, proof],
                    ),
                    origin,
                )
            }
        }
    }

    fn omega_negative_comparison(
        &mut self,
        mut c: Comparison,
        proof: Expr,
        origin: FactOrigin,
        facts: &mut Facts,
        decidable_cache: &mut HashMap<Expr, (Expr, bool)>,
        branch_depth: usize,
    ) -> Result<(), NatDefinitionElabError> {
        match c.relation {
            Relation::Eq => {
                c.relation = Relation::Ne;
                self.omega_comparison_fact(c, proof, origin, facts)
            }
            Relation::Ne => {
                c.relation = Relation::Eq;
                let equality = relation_expression(&c);
                let (dictionary, _) =
                    self.omega_decidable_cached(&equality, decidable_cache, branch_depth == 0)?;
                self.omega_comparison_fact(
                    c,
                    apply(
                        constant("Decidable.of_not_not"),
                        [equality, dictionary, proof],
                    ),
                    origin,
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
                self.omega_linear_fact(c, evidence, origin, facts)
            }
        }
    }

    fn omega_branch(
        &mut self,
        mut facts: Facts,
        proposition: Expr,
        origin: FactOrigin,
        fuel: &mut usize,
        decidable_cache: &mut HashMap<Expr, (Expr, bool)>,
        branch_depth: usize,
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
            facts.push_with_origin(proposition.clone(), Expr::fvar(id.clone()), origin)?;
            self.omega_refute(facts, fuel, decidable_cache, branch_depth + 1)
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
        decidable_cache: &mut HashMap<Expr, (Expr, bool)>,
        branch_depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if *fuel == 0 {
            return Err(resource(OmegaResource::Rows, 256, 257));
        }
        *fuel -= 1;
        while let Some((proposition, proof, origin)) = facts.pending.pop_front() {
            self.tick()?;
            let proposition = self.omega_proposition(&proposition)?;
            if is_direct_arithmetic_atom(&proposition) {
                if let Some(h_not) = facts.processed.get(&not(proposition.clone())) {
                    return Ok(Expr::app(h_not.clone(), proof));
                }
                if let Some(inner) = negated(&proposition) {
                    let inner_norm = self.omega_proposition(&inner)?;
                    if let Some(h_pos) = facts
                        .processed
                        .get(&inner_norm)
                        .or_else(|| facts.processed.get(&inner))
                    {
                        return Ok(Expr::app(proof, h_pos.clone()));
                    }
                }
            }
            if facts.processed.contains_key(&proposition) {
                continue;
            }
            facts.processed.insert(proposition.clone(), proof.clone());
            self.omega_scan_subtractions(&proposition, &mut facts)?;
            if let Some(c) = comparison(&proposition) {
                self.omega_comparison_fact(c, proof, origin, &mut facts)?;
                continue;
            }
            if let Some((natural, k, x)) = dvd_expression(&proposition) {
                let lemma = if natural {
                    Name::from_components(["Nat", "mod_eq_zero_of_dvd"])
                } else {
                    Name::from_components(["Int", "emod_eq_zero_of_dvd"])
                };
                if self.txn.env.contains(&lemma) {
                    let eq_zero = relation_expression(&Comparison {
                        relation: Relation::Eq,
                        natural,
                        left: standard_mod(natural, x.clone(), k.clone()),
                        right: standard_zero(natural),
                    });
                    facts.push_with_origin(
                        eq_zero,
                        apply(Expr::const_(lemma, Vec::new()), [k, x, proof]),
                        origin,
                    )?;
                    continue;
                }
            }
            if let Some((left, right)) = binary(&proposition, "And") {
                facts.push_with_origin(
                    left.clone(),
                    apply(
                        constant("And.left"),
                        [left.clone(), right.clone(), proof.clone()],
                    ),
                    origin,
                )?;
                facts.push_with_origin(
                    right.clone(),
                    apply(constant("And.right"), [left, right, proof]),
                    origin,
                )?;
                continue;
            }
            if let Some((left, right)) = binary(&proposition, "Or") {
                // Defer disjunction splitting until all non-branching facts in
                // `pending` have been extracted into `linear`. Goal-derived and
                // atomic comparison dichotomies go to the front so tie-breaking
                // favors them over unrelated compound disjunctions.
                if origin.is_goal() || (comparison(&left).is_some() && comparison(&right).is_some())
                {
                    facts.disjunctions.push_front((left, right, proof, origin));
                } else {
                    facts.disjunctions.push_back((left, right, proof, origin));
                }
                continue;
            }
            if let Some(inner) = negated(&proposition) {
                let inner = self.omega_proposition(&inner)?;
                if let Some(c) = comparison(&inner) {
                    self.omega_negative_comparison(
                        c,
                        proof,
                        origin,
                        &mut facts,
                        decidable_cache,
                        branch_depth,
                    )?;
                    continue;
                }
                if let Some((natural, k, x)) = dvd_expression(&inner) {
                    let lemma = if natural {
                        Name::from_components(["Nat", "emod_pos_of_not_dvd"])
                    } else {
                        Name::from_components(["Int", "emod_pos_of_not_dvd"])
                    };
                    if self.txn.env.contains(&lemma) {
                        let zero = standard_zero(natural);
                        let pos = standard_lt_prop(
                            natural,
                            zero.clone(),
                            standard_mod(natural, x.clone(), k.clone()),
                        );
                        let derived = if natural {
                            pos
                        } else {
                            let k_zero = relation_expression(&Comparison {
                                relation: Relation::Eq,
                                natural: false,
                                left: k.clone(),
                                right: zero,
                            });
                            or(k_zero, pos)
                        };
                        facts.push_with_origin(
                            derived,
                            apply(Expr::const_(lemma, Vec::new()), [k, x, proof]),
                            origin,
                        )?;
                        continue;
                    }
                }
                if let Some(positive) = negated(&inner) {
                    let (dictionary, _) =
                        self.omega_decidable_cached(&positive, decidable_cache, branch_depth == 0)?;
                    facts.push_with_origin(
                        positive.clone(),
                        apply(
                            constant("Decidable.of_not_not"),
                            [positive, dictionary, proof],
                        ),
                        origin,
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "Or") {
                    facts.push_with_origin(
                        and(not(left.clone()), not(right.clone())),
                        apply(
                            constant("Lean.Omega.and_not_not_of_not_or"),
                            [left, right, proof],
                        ),
                        origin,
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "And") {
                    let (dl, _) =
                        self.omega_decidable_cached(&left, decidable_cache, branch_depth == 0)?;
                    let (dr, _) =
                        self.omega_decidable_cached(&right, decidable_cache, branch_depth == 0)?;
                    facts.push_with_origin(
                        or(not(left.clone()), not(right.clone())),
                        apply(
                            constant("Lean.Omega.Decidable.or_not_not_of_not_and"),
                            [left, right, dl, dr, proof],
                        ),
                        origin,
                    )?;
                    continue;
                }
                if let Some((left, right)) = binary(&inner, "Iff") {
                    let (dl, _) =
                        self.omega_decidable_cached(&left, decidable_cache, branch_depth == 0)?;
                    let (dr, _) =
                        self.omega_decidable_cached(&right, decidable_cache, branch_depth == 0)?;
                    facts.push_with_origin(
                        or(
                            and(left.clone(), not(right.clone())),
                            and(not(left.clone()), right.clone()),
                        ),
                        apply(
                            constant("Lean.Omega.Decidable.and_not_or_not_and_of_not_iff"),
                            [left, right, dl, dr, proof],
                        ),
                        origin,
                    )?;
                    continue;
                }
                if let Some((left, right)) = implication(&inner)
                    && self.omega_is_proposition(&left)?
                    && self.omega_is_proposition(&right)?
                {
                    let (dictionary, _) =
                        self.omega_decidable_cached(&left, decidable_cache, branch_depth == 0)?;
                    let not_right = not(right.clone());
                    let pair_proof = apply(
                        constant("Lean.Omega.Decidable.and_not_of_not_imp"),
                        [left.clone(), right, dictionary, proof],
                    );
                    // In `¬(P → Q)`, `P` is a hypothesis (antecedent) while `¬Q`
                    // is the negated conclusion; keep `Goal` only on `¬Q` so
                    // unrelated antecedent inequalities (e.g. `c ≠ 0`) do not
                    // pre-empt active conclusion or `ite` splits.
                    facts.push_with_origin(
                        left.clone(),
                        apply(
                            constant("And.left"),
                            [left.clone(), not_right.clone(), pair_proof.clone()],
                        ),
                        FactOrigin::Hypothesis,
                    )?;
                    facts.push_with_origin(
                        not_right.clone(),
                        apply(constant("And.right"), [left, not_right, pair_proof]),
                        origin,
                    )?;
                }
                continue;
            }
            if let Some((left, right)) = binary(&proposition, "Iff") {
                let (dictionary, _) =
                    self.omega_decidable_cached(&right, decidable_cache, branch_depth == 0)?;
                let left_norm = self.omega_proposition(&left)?;
                let right_norm = self.omega_proposition(&right)?;
                let left_arith = is_direct_arithmetic_atom(&left_norm);
                let right_arith = is_direct_arithmetic_atom(&right_norm);
                if left_arith
                    && let Some(h_left) = facts
                        .processed
                        .get(&left_norm)
                        .or_else(|| facts.processed.get(&left))
                        .cloned()
                {
                    facts.push_with_origin(
                        right.clone(),
                        apply(constant("Iff.mp"), [left, right, proof, h_left]),
                        origin,
                    )?;
                    continue;
                }
                if right_arith
                    && let Some(h_right) = facts
                        .processed
                        .get(&right_norm)
                        .or_else(|| facts.processed.get(&right))
                        .cloned()
                {
                    facts.push_with_origin(
                        left.clone(),
                        apply(constant("Iff.mpr"), [left, right, proof, h_right]),
                        origin,
                    )?;
                    continue;
                }
                if left_arith
                    && let Some(h_not_left) = facts
                        .processed
                        .get(&not(left_norm.clone()))
                        .or_else(|| facts.processed.get(&not(left.clone())))
                        .filter(|h| !h.has_loose_bvars())
                        .cloned()
                {
                    let bvar0 = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
                    let to_left = apply(
                        constant("Iff.mpr"),
                        [left.clone(), right.clone(), proof, bvar0],
                    );
                    let not_right_proof = Expr::lam(
                        Name::anonymous(),
                        right.clone(),
                        Expr::app(h_not_left, to_left),
                        BinderInfo::Default,
                    );
                    facts.push_with_origin(not(right), not_right_proof, origin)?;
                    continue;
                }
                if right_arith
                    && let Some(h_not_right) = facts
                        .processed
                        .get(&not(right_norm.clone()))
                        .or_else(|| facts.processed.get(&not(right.clone())))
                        .filter(|h| !h.has_loose_bvars())
                        .cloned()
                {
                    let bvar0 = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
                    let to_right = apply(
                        constant("Iff.mp"),
                        [left.clone(), right.clone(), proof, bvar0],
                    );
                    let not_left_proof = Expr::lam(
                        Name::anonymous(),
                        left.clone(),
                        Expr::app(h_not_right, to_right),
                        BinderInfo::Default,
                    );
                    facts.push_with_origin(not(left), not_left_proof, origin)?;
                    continue;
                }
                facts.push_with_origin(
                    or(
                        and(left.clone(), right.clone()),
                        and(not(left.clone()), not(right.clone())),
                    ),
                    apply(
                        constant("Lean.Omega.Decidable.and_or_not_and_not_of_iff"),
                        [left, right, dictionary, proof],
                    ),
                    origin,
                )?;
                continue;
            }
            if let Some((left, right)) = implication(&proposition)
                && self.omega_is_proposition(&left)?
                && self.omega_is_proposition(&right)?
            {
                let (dictionary, _) =
                    self.omega_decidable_cached(&left, decidable_cache, branch_depth == 0)?;
                let left_norm = self.omega_proposition(&left)?;
                if is_direct_arithmetic_atom(&left_norm)
                    && let Some(h_left) = facts
                        .processed
                        .get(&left_norm)
                        .or_else(|| facts.processed.get(&left))
                {
                    facts.push_with_origin(right, Expr::app(proof, h_left.clone()), origin)?;
                    continue;
                }
                let right_norm = self.omega_proposition(&right)?;
                if is_direct_arithmetic_atom(&right_norm)
                    && let Some(h_not_right) = facts
                        .processed
                        .get(&not(right_norm.clone()))
                        .or_else(|| facts.processed.get(&not(right.clone())))
                        .filter(|h| !h.has_loose_bvars())
                        .cloned()
                {
                    let bvar0 = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?;
                    let not_left_proof = Expr::lam(
                        Name::anonymous(),
                        left.clone(),
                        Expr::app(h_not_right, Expr::app(proof, bvar0)),
                        BinderInfo::Default,
                    );
                    facts.push_with_origin(not(left), not_left_proof, origin)?;
                    continue;
                }
                facts.push_with_origin(
                    or(not(left.clone()), right.clone()),
                    apply(
                        constant("Decidable.not_or_of_imp"),
                        [left, right, dictionary, proof],
                    ),
                    origin,
                )?;
            }
        }
        if facts.disjunctions.is_empty() {
            return self.omega_contradiction(facts.linear);
        }
        // Close immediately in O(1) if any queued disjunction has both branches
        // directly contradicted by `facts.processed`.
        for index in 0..facts.disjunctions.len() {
            let (left, right, _, _) = &facts.disjunctions[index];
            if let (Some(rl), Some(rr)) = (
                direct_refutation_lambda(left, &facts.processed),
                direct_refutation_lambda(right, &facts.processed),
            ) {
                let (left, right, proof, _) = facts
                    .disjunctions
                    .remove(index)
                    .expect("unit disjunction index in bounds");
                return Ok(apply(
                    constant("Or.elim"),
                    [left, right, constant("False"), proof, rl, rr],
                ));
            }
        }
        // Check linear arithmetic before unit-propagating irrelevant disjunctions
        // (such as an unused `Iff` hypothesis), so already-unsat goals close
        // without pulling unrelated atoms into the solver. Skip when `linear`
        // contains only auto-emitted tautologies (provably satisfiable before
        // splitting the negated goal equality `A < B ∨ B < A`).
        if facts.has_nontautological_linear && facts.linear.len() > facts.checked_linear_len {
            facts.checked_linear_len = facts.linear.len();
            match self.omega_contradiction(facts.linear.clone()) {
                Ok(proof) => return Ok(proof),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::ArithmeticNoContradiction,
                ))) => {}
                Err(err) => return Err(err),
            }
        }
        // Unit-propagate any queued disjunction with one branch directly
        // contradicted by `facts.processed` before binary case-splitting.
        for index in 0..facts.disjunctions.len() {
            let (left, right, _, _) = &facts.disjunctions[index];
            let refute_left = direct_refutation_lambda(left, &facts.processed);
            let refute_right = direct_refutation_lambda(right, &facts.processed);
            match (refute_left, refute_right) {
                (Some(rl), None) => {
                    let (left, right, proof, origin) = facts
                        .disjunctions
                        .remove(index)
                        .expect("unit disjunction index in bounds");
                    let second = self.omega_branch(
                        facts,
                        right.clone(),
                        origin,
                        fuel,
                        decidable_cache,
                        branch_depth,
                    )?;
                    return Ok(apply(
                        constant("Or.elim"),
                        [left, right, constant("False"), proof, rl, second],
                    ));
                }
                (None, Some(rr)) => {
                    let (left, right, proof, origin) = facts
                        .disjunctions
                        .remove(index)
                        .expect("unit disjunction index in bounds");
                    let first = self.omega_branch(
                        facts,
                        left.clone(),
                        origin,
                        fuel,
                        decidable_cache,
                        branch_depth,
                    )?;
                    return Ok(apply(
                        constant("Or.elim"),
                        [left, right, constant("False"), proof, first, rr],
                    ));
                }
                _ => {}
            }
        }
        let (left, right, proof, origin) = select_disjunction(&mut facts);
        // Both branches inherit the processed original and all generated
        // dichotomies, so this disjunction cannot regenerate itself.
        let first = self.omega_branch(
            facts.clone(),
            left.clone(),
            origin,
            fuel,
            decidable_cache,
            branch_depth,
        )?;
        let second = self.omega_branch(
            facts,
            right.clone(),
            origin,
            fuel,
            decidable_cache,
            branch_depth,
        )?;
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
