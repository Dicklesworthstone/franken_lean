//! Facts about `Fin`, subtypes and existentials, read as the pin's `omega`
//! reads them (`Lean/Elab/Tactic/Omega/Frontend.lean`, `addFact`, `pushNot` and
//! `handleFinVal`): each becomes a fact about natural numbers or integers.
//!
//! Only the orders and operations that `Fin` itself declares are read. Another
//! instance on the same type need not agree with the order of the values.

use super::super::*;
use super::normalize::{Binary, named_application, small_numeral, standard_add};
use super::replay::{apply, constant, equation, natural, reflexivity};
use super::{standard_mod, strip_mdata_and_ascription};
use fln_bignum::nat::BigNat;

enum Order {
    Eq,
    Le,
    Lt,
}

/// `a = b`, `a ≤ b` or `a < b` in `Fin n`, as `(relation, n, a, b)`.
fn relation(proposition: &Expr) -> Option<(Order, Expr, Expr, Expr)> {
    let (head, arguments) = named_application(proposition)?;
    let named = |parts: [&str; 2]| head == Name::from_components(parts);
    let (domain, left, right) = match arguments.as_slice() {
        [domain, left, right] | [domain, _, left, right] => (domain, left, right),
        _ => return None,
    };
    let (order, instance) = if head == Name::from_components(["Eq"]) && arguments.len() == 3 {
        (Order::Eq, None)
    } else if named(["LE", "le"]) && arguments.len() == 4 {
        (Order::Le, Some("instLEFin"))
    } else if named(["LT", "lt"]) && arguments.len() == 4 {
        (Order::Lt, Some("instLTFin"))
    } else {
        return None;
    };
    let bound = argument_of(strip_mdata_and_ascription(domain), "Fin")?;
    if let Some(instance) = instance
        && argument_of(&arguments[1], instance).as_ref() != Some(&bound)
    {
        return None;
    }
    Some((order, bound, left.clone(), right.clone()))
}

fn argument_of(expression: &Expr, function: &str) -> Option<Expr> {
    let (head, mut arguments) = named_application(expression)?;
    (head == Name::from_components(function.split('.')) && arguments.len() == 1)
        .then(|| arguments.pop())
        .flatten()
}

/// `↑index : Nat`.
pub(super) fn value(bound: &Expr, index: &Expr) -> Expr {
    apply(constant("Fin.val"), [bound.clone(), index.clone()])
}

fn lemma(name: &str, bound: &Expr, left: &Expr, right: &Expr, proof: &Expr) -> Expr {
    apply(
        constant(name),
        [bound.clone(), left.clone(), right.clone(), proof.clone()],
    )
}

/// The fact about values behind a relation in `Fin n`.
pub(super) fn natural_fact(proposition: &Expr, proof: &Expr) -> Option<(Expr, Expr)> {
    let (order, bound, left, right) = relation(proposition)?;
    let (a, b) = (value(&bound, &left), value(&bound, &right));
    let (fact, name) = match order {
        Order::Eq => (equation(constant("Nat"), a, b), "Fin.val_congr"),
        Order::Le => (apply(constant("Nat.le"), [a, b]), "Fin.val_le_of_le"),
        Order::Lt => {
            let one = apply(
                Expr::const_(
                    Name::from_components(["OfNat", "ofNat"]),
                    vec![Level::zero()],
                ),
                [
                    constant("Nat"),
                    natural(&BigNat::from_u64(1)),
                    apply(constant("instOfNatNat"), [natural(&BigNat::from_u64(1))]),
                ],
            );
            (
                apply(constant("Nat.le"), [standard_add("Nat", a, one), b]),
                "Fin.val_add_one_le_of_lt",
            )
        }
    };
    Some((fact, lemma(name, &bound, &left, &right, proof)))
}

/// What the negation of a relation in `Fin n` says, again in `Fin n`.
pub(super) fn negated_fact(proposition: &Expr, proof: &Expr) -> Option<(Expr, Expr)> {
    let (order, bound, left, right) = relation(proposition)?;
    let ordered = |class: [&str; 2], instance: &str, x: &Expr, y: &Expr| {
        apply(
            Expr::const_(Name::from_components(class), vec![Level::zero()]),
            [
                apply(constant("Fin"), [bound.clone()]),
                apply(constant(instance), [bound.clone()]),
                x.clone(),
                y.clone(),
            ],
        )
    };
    let less = |x: &Expr, y: &Expr| ordered(["LT", "lt"], "instLTFin", x, y);
    let (fact, name) = match order {
        Order::Eq => (
            apply(constant("Or"), [less(&left, &right), less(&right, &left)]),
            "Lean.Omega.Fin.lt_or_gt_of_ne",
        ),
        Order::Le => (less(&right, &left), "Lean.Omega.Fin.lt_of_not_le"),
        Order::Lt => (
            ordered(["LE", "le"], "instLEFin", &right, &left),
            "Lean.Omega.Fin.le_of_not_lt",
        ),
    };
    Some((fact, lemma(name, &bound, &left, &right, proof)))
}

/// `left + right`, `left * right`, or `left - right` for a known bound: the
/// operations of `Fin` whose value is expressed by the values of the operands.
pub(super) fn operation(bound: &Expr, index: &Expr) -> Option<(Binary, Expr, Expr)> {
    let (head, arguments) = named_application(index)?;
    let [domain, _, _, lifted, left, right] = arguments.as_slice() else {
        return None;
    };
    if argument_of(domain, "Fin").as_ref() != Some(bound) {
        return None;
    }
    let (lift, dictionary) = named_application(lifted)?;
    let [_, instance] = dictionary.as_slice() else {
        return None;
    };
    for (operation, class, method, expected, own) in [
        (Binary::Add, "HAdd", "hAdd", "instHAdd", "Fin.instAdd"),
        (Binary::Mul, "HMul", "hMul", "instHMul", "Fin.instMul"),
        (Binary::Sub, "HSub", "hSub", "instHSub", "Fin.instSub"),
    ] {
        if head == Name::from_components([class, method])
            && lift == Name::from_components([expected])
            && argument_of(instance, own).as_ref() == Some(bound)
        {
            if matches!(operation, Binary::Sub) && small_numeral(bound).is_none() {
                return None;
            }
            return Some((operation, left.clone(), right.clone()));
        }
    }
    None
}

/// `↑↑x : Int` for arithmetic or a numeral `x` in `Fin n`: the integer it is
/// equal to, and the proof.
pub(super) fn cast(argument: &Expr) -> Option<(Expr, Expr)> {
    let (head, arguments) = named_application(argument)?;
    let [bound, index] = arguments.as_slice() else {
        return None;
    };
    if head != Name::from_components(["Fin", "val"]) {
        return None;
    }
    let cast = |natural: Expr| apply(constant("Int.ofNat"), [natural]);
    if let Some((operation, left, right)) = operation(bound, index) {
        let (a, b) = (value(bound, &left), value(bound, &right));
        let (sum, name) = match operation {
            Binary::Add => (
                standard_add("Int", cast(a), cast(b)),
                "Lean.Omega.Fin.ofNat_val_add",
            ),
            Binary::Mul => (
                apply(constant("Int.mul"), [cast(a), cast(b)]),
                "Lean.Omega.Fin.ofNat_val_mul",
            ),
            Binary::Sub => (
                standard_add(
                    "Int",
                    cast(super::normalize::standard_sub("Nat", bound.clone(), b)),
                    cast(a),
                ),
                "Lean.Omega.Fin.ofNat_val_sub",
            ),
        };
        return Some((
            standard_mod(false, sum, cast(bound.clone())),
            apply(constant(name), [bound.clone(), left, right]),
        ));
    }
    let (head, arguments) = named_application(index)?;
    let [_, literal, _] = arguments.as_slice() else {
        return None;
    };
    if head != Name::from_components(["OfNat", "ofNat"]) {
        return None;
    }
    let (bound, literal) = (small_numeral(bound)?, small_numeral(literal)?);
    let predecessor = bound.checked_sub(1)?;
    let number = |value: u64| natural(&BigNat::from_u64(value));
    let reduced = number(literal % bound);
    Some((
        cast(reduced.clone()),
        apply(
            constant("Lean.Omega.Fin.ofNat_val_natCast"),
            [
                number(predecessor),
                number(literal),
                reduced.clone(),
                reflexivity(constant("Nat"), reduced),
            ],
        ),
    ))
}

/// `Exists p` or `{ x // p x }`, as the levels of its constant, its type and `p`.
fn quantified(proposition: &Expr, name: &str) -> Option<(Vec<Level>, Expr, Expr)> {
    let proposition = strip_mdata_and_ascription(proposition);
    let ExprNode::App { f, a: predicate } = proposition.node() else {
        return None;
    };
    let ExprNode::App { f: head, a: domain } = f.node() else {
        return None;
    };
    match head.node() {
        ExprNode::Const {
            name: found,
            levels,
        } if *found == Name::from_components([name]) => {
            Some((levels.to_vec(), domain.clone(), predicate.clone()))
        }
        _ => None,
    }
}

impl Context {
    fn predicate_at(
        &mut self,
        predicate: &Expr,
        value: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        match strip_mdata_and_ascription(predicate).node() {
            ExprNode::Lam { body, .. } => self.substitute(body, value),
            _ => Ok(Expr::app(predicate.clone(), value.clone())),
        }
    }

    /// `∃ x, p x` holds of the element it chooses.
    pub(super) fn witness_fact(
        &mut self,
        proposition: &Expr,
        proof: &Expr,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let Some((levels, domain, predicate)) = quantified(proposition, "Exists") else {
            return Ok(None);
        };
        let arguments = [domain, predicate.clone(), proof.clone()];
        let choose = |name: [&str; 2]| {
            apply(
                Expr::const_(Name::from_components(name), levels.clone()),
                arguments.clone(),
            )
        };
        let fact = self.predicate_at(&predicate, &choose(["Exists", "choose"]))?;
        Ok(Some((fact, choose(["Exists", "choose_spec"]))))
    }

    /// `x : { x // p x }` has the property `p`.
    pub(super) fn subtype_fact(
        &mut self,
        type_: &Expr,
        element: &Expr,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let Some((levels, domain, predicate)) = quantified(type_, "Subtype") else {
            return Ok(None);
        };
        let arguments = [domain, predicate.clone(), element.clone()];
        let part = |name: [&str; 2]| {
            apply(
                Expr::const_(Name::from_components(name), levels.clone()),
                arguments.clone(),
            )
        };
        let fact = self.predicate_at(&predicate, &part(["Subtype", "val"]))?;
        Ok(Some((fact, part(["Subtype", "property"]))))
    }
}
