//! Short proofs for contradictions between `Nat` inequalities.
//!
//! The certificate of a contradiction says how often each inequality is used.
//! When all of them are about `Nat`, they can be added up as they stand:
//! `l₁ + l₂ ≤ r₁ + r₂`. Both sides are then brought into one written form, the
//! same sum of variables plus a numeral on each side, by the ordinary laws of
//! addition. The variables cancel and two numerals in the wrong order remain.
//!
//! Every step states its two sides exactly as the cited law does, so checking
//! it compares terms instead of computing with them. Replaying the same
//! certificate through `Lean.Omega.LinearCombo` makes the checkers evaluate
//! coefficient lists for each addition in the source.
//!
//! Nothing here is trusted: a certificate that does not lead to two such sums
//! gives no proof, and the caller replays it in the general way.

use super::super::*;
use super::normalize::{Binary, binary_expression, named_application, nat_literal, standard_add};
use super::replay::{apply, combine_rows, constant, divide_row, natural};
use super::strip_mdata_and_ascription;
use crate::arithmetic::{LinearConstraint, OmegaCertificate, OmegaLimits, OmegaStep};
use fln_bignum::nat::BigNat;
use std::collections::HashMap;

/// The number of summands on one side up to which sums are sorted by the laws
/// of addition. Sorting takes a number of steps quadratic in it.
const MAX_SUMMANDS: usize = 64;
const MAX_DEPTH: usize = 64;

/// `c₁ * x₁ + c₂ * x₂ + … + k`: variables in ascending order, each once and
/// with a coefficient above zero.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sum {
    terms: Vec<Term>,
    constant: BigNat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Term {
    coefficient: BigNat,
    atom: usize,
}

/// A proof of an equation, or `None` when its two sides are the same term up
/// to the notation of numerals.
type Equation = Option<Expr>;

struct Sums {
    limits: OmegaLimits,
    nat: Expr,
    /// `(· + ·)` on `Nat`, without its operands.
    adder: Expr,
    multiplier: Expr,
    atoms: Vec<Expr>,
    index: HashMap<Expr, usize>,
    summands: usize,
}

/// One inequality `left ≤ right` between natural numbers.
struct Inequality {
    left: Expr,
    right: Expr,
    proof: Expr,
}

fn one() -> BigNat {
    BigNat::from_u64(1)
}

fn numeral(value: &BigNat) -> Expr {
    let value = natural(value);
    apply(
        Expr::const_(
            Name::from_components(["OfNat", "ofNat"]),
            vec![Level::zero()],
        ),
        [
            constant("Nat"),
            value.clone(),
            apply(constant("instOfNatNat"), [value]),
        ],
    )
}

fn law<const N: usize>(name: &str, arguments: [&Expr; N]) -> Expr {
    apply(constant(name), arguments.into_iter().cloned())
}

/// The arguments of `function` in `function a₁ … aₙ`.
fn arguments_of<const N: usize>(expression: &Expr, function: &str) -> Option<[Expr; N]> {
    let (head, arguments) = named_application(expression)?;
    if head != Name::from_components(function.split('.')) {
        return None;
    }
    arguments.try_into().ok()
}

/// The inequality between natural numbers a linear fact `0 ≤ e` was made from
/// (see `omega_linear_fact`), or the bare `0 ≤ x` of a natural number.
fn natural_inequality(evidence: &Expr) -> Option<Inequality> {
    if let Some([argument]) = arguments_of(evidence, "Int.natCast_nonneg") {
        return Some(Inequality {
            proof: law("Nat.zero_le", [&argument]),
            left: numeral(&BigNat::zero()),
            right: argument,
        });
    }
    let [_, _, proof] = arguments_of(evidence, "Int.sub_nonneg_of_le")?;
    if let Some([left, right, proof]) = arguments_of(&proof, "Lean.Omega.Int.ofNat_le_of_le") {
        return Some(Inequality { left, right, proof });
    }
    let [_, _, proof] = arguments_of(&proof, "Int.add_one_le_of_lt")?;
    let [left, right, proof] = arguments_of(&proof, "Lean.Omega.Int.ofNat_lt_of_lt")?;
    Some(Inequality {
        proof: law("Nat.add_one_le_of_lt", [&left, &right, &proof]),
        left: standard_add("Nat", left, numeral(&one())),
        right,
    })
}

impl Sums {
    fn new(limits: OmegaLimits) -> Self {
        let nat = constant("Nat");
        let operator = |class: &str, method: &str, lift: &str, instance: &str| {
            apply(
                Expr::const_(
                    Name::from_components([class, method]),
                    vec![Level::zero(); 3],
                ),
                [
                    nat.clone(),
                    nat.clone(),
                    nat.clone(),
                    apply(
                        Expr::const_(Name::from_components([lift]), vec![Level::zero()]),
                        [nat.clone(), constant(instance)],
                    ),
                ],
            )
        };
        Self {
            limits,
            adder: operator("HAdd", "hAdd", "instHAdd", "instAddNat"),
            multiplier: operator("HMul", "hMul", "instHMul", "instMulNat"),
            nat,
            atoms: Vec::new(),
            index: HashMap::new(),
            summands: 0,
        }
    }

    fn add(&self, left: &Expr, right: &Expr) -> Expr {
        apply(self.adder.clone(), [left.clone(), right.clone()])
    }

    fn times(&self, coefficient: &BigNat, value: &Expr) -> Expr {
        apply(
            self.multiplier.clone(),
            [numeral(coefficient), value.clone()],
        )
    }

    fn term(&self, term: &Term) -> Expr {
        let atom = &self.atoms[term.atom];
        if term.coefficient == one() {
            atom.clone()
        } else {
            self.times(&term.coefficient, atom)
        }
    }

    fn terms(&self, terms: &[Term]) -> Option<Expr> {
        let (first, rest) = terms.split_first()?;
        Some(rest.iter().fold(self.term(first), |sum, term| {
            self.add(&sum, &self.term(term))
        }))
    }

    /// A sum as it is written: a constant of zero is left out beside variables.
    fn written(&self, sum: &Sum) -> Expr {
        match self.terms(&sum.terms) {
            Some(terms) if sum.constant.is_zero() => terms,
            Some(terms) => self.add(&terms, &numeral(&sum.constant)),
            None => numeral(&sum.constant),
        }
    }

    /// `a = b` and `b = c` give `a = c`.
    fn chain(&self, a: &Expr, b: &Expr, c: &Expr, first: Equation, second: Equation) -> Equation {
        match (first, second) {
            (None, only) | (only, None) => only,
            (Some(first), Some(second)) => Some(apply(
                Expr::const_(Name::from_components(["Eq", "trans"]), vec![Level::one()]),
                [
                    self.nat.clone(),
                    a.clone(),
                    b.clone(),
                    c.clone(),
                    first,
                    second,
                ],
            )),
        }
    }

    /// `a = b` read backwards.
    fn reversed(&self, a: &Expr, b: &Expr, proof: Expr) -> Expr {
        apply(
            Expr::const_(Name::from_components(["Eq", "symm"]), vec![Level::one()]),
            [self.nat.clone(), a.clone(), b.clone(), proof],
        )
    }

    /// `x = x'` and `y = y'` give `x + y = x' + y'`.
    fn both(&self, x: [&Expr; 2], first: Equation, y: [&Expr; 2], second: Equation) -> Equation {
        let levels = || vec![Level::one(), Level::one()];
        let nat = || self.nat.clone();
        let Some(first) = first else {
            let second = second?;
            return Some(apply(
                Expr::const_(Name::from_components(["congrArg"]), levels()),
                [
                    nat(),
                    nat(),
                    y[0].clone(),
                    y[1].clone(),
                    Expr::app(self.adder.clone(), x[0].clone()),
                    second,
                ],
            ));
        };
        let unary = Expr::forall_e(Name::anonymous(), nat(), nat(), BinderInfo::Default);
        let operators = apply(
            Expr::const_(Name::from_components(["congrArg"]), levels()),
            [
                nat(),
                unary,
                x[0].clone(),
                x[1].clone(),
                self.adder.clone(),
                first,
            ],
        );
        let second = second.unwrap_or_else(|| {
            apply(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
                [nat(), y[0].clone()],
            )
        });
        Some(apply(
            Expr::const_(Name::from_components(["congr"]), levels()),
            [
                nat(),
                nat(),
                Expr::app(self.adder.clone(), x[0].clone()),
                Expr::app(self.adder.clone(), x[1].clone()),
                y[0].clone(),
                y[1].clone(),
                operators,
                second,
            ],
        ))
    }

    /// `c * x + d * x` as one term, with the proof.
    fn joined(&self, left: &Term, right: &Term) -> (Term, Equation) {
        let atom = &self.atoms[left.atom];
        let joined = Term {
            coefficient: left.coefficient.add(&right.coefficient),
            atom: left.atom,
        };
        let (c, d) = (&left.coefficient, &right.coefficient);
        let separate = self.add(&self.term(left), &self.term(right));
        if *c == one() && *d == one() {
            let proof = self.reversed(&self.term(&joined), &separate, law("Nat.two_mul", [atom]));
            return (joined, Some(proof));
        }
        // `Nat.add_mul` needs both coefficients written out.
        let written_out = |coefficient: &BigNat| {
            (*coefficient == one())
                .then(|| self.reversed(&self.times(&one(), atom), atom, law("Nat.one_mul", [atom])))
        };
        let (x, y) = (self.times(c, atom), self.times(d, atom));
        let first = self.both(
            [&self.term(left), &x],
            written_out(c),
            [&self.term(right), &y],
            written_out(d),
        );
        let products = self.add(&x, &y);
        let whole = self.term(&joined);
        let second = self.reversed(
            &whole,
            &products,
            law("Nat.add_mul", [&numeral(c), &numeral(d), atom]),
        );
        let proof = self.chain(&separate, &products, &whole, first, Some(second));
        (joined, proof)
    }

    /// The sum of two lists of terms, neither of them empty.
    fn merged(
        &self,
        context: &mut Context,
        left: &[Term],
        right: &[Term],
    ) -> Result<(Vec<Term>, Equation), NatDefinitionElabError> {
        context.tick()?;
        let (Some((m, before_m)), Some((n, before_n))) = (left.split_last(), right.split_last())
        else {
            return Ok(([left, right].concat(), None));
        };
        let (a, b) = (self.terms(left), self.terms(right));
        let (Some(a), Some(b)) = (a, b) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let whole = self.add(&a, &b);
        let (last_m, last_n) = (self.term(m), self.term(n));
        let (rest_m, rest_n) = (self.terms(before_m), self.terms(before_n));
        // What remains to be merged once the last variable stands alone at the
        // end: `whole = rest + last`.
        let (rest, last, terms, moved, ending) = match m.atom.cmp(&n.atom) {
            std::cmp::Ordering::Greater => {
                let Some(rest) = rest_m else {
                    let terms = [right, left].concat();
                    return Ok((terms, Some(law("Nat.add_comm", [&last_m, &b]))));
                };
                let moved = Some(law("Nat.add_right_comm", [&rest, &last_m, &b]));
                let inner = self.merged(context, before_m, right)?;
                (
                    self.add(&rest, &b),
                    [last_m.clone(), last_m],
                    inner,
                    moved,
                    (m.clone(), None),
                )
            }
            std::cmp::Ordering::Less => {
                let Some(rest) = rest_n else {
                    return Ok(([left, right].concat(), None));
                };
                let regrouped = self.add(&self.add(&a, &rest), &last_n);
                let moved = self.reversed(
                    &regrouped,
                    &whole,
                    law("Nat.add_assoc", [&a, &rest, &last_n]),
                );
                let inner = self.merged(context, left, before_n)?;
                (
                    self.add(&a, &rest),
                    [last_n.clone(), last_n],
                    inner,
                    Some(moved),
                    (n.clone(), None),
                )
            }
            std::cmp::Ordering::Equal => {
                let (term, joined) = self.joined(m, n);
                let ends = [self.add(&last_m, &last_n), self.term(&term)];
                match (rest_m, rest_n) {
                    (None, None) => return Ok((vec![term], joined)),
                    (None, Some(rest)) => (
                        rest.clone(),
                        ends,
                        (before_n.to_vec(), None),
                        Some(law("Nat.add_left_comm", [&last_m, &rest, &last_n])),
                        (term, joined),
                    ),
                    (Some(rest), None) => (
                        rest.clone(),
                        ends,
                        (before_m.to_vec(), None),
                        Some(law("Nat.add_assoc", [&rest, &last_m, &last_n])),
                        (term, joined),
                    ),
                    (Some(x), Some(y)) => (
                        self.add(&x, &y),
                        ends,
                        self.merged(context, before_m, before_n)?,
                        Some(law("Nat.add_add_add_comm", [&x, &last_m, &y, &last_n])),
                        (term, joined),
                    ),
                }
            }
        };
        let (mut merged, inner) = terms;
        let Some(front) = self.terms(&merged) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let (term, joined) = ending;
        let regrouped = self.add(&rest, &last[0]);
        let result = self.add(&front, &last[1]);
        let settled = self.both([&rest, &front], inner, [&last[0], &last[1]], joined);
        merged.push(term);
        Ok((
            merged,
            self.chain(&whole, &regrouped, &result, moved, settled),
        ))
    }

    /// `x + y` for two sums as written.
    fn total(
        &self,
        context: &mut Context,
        x: &Sum,
        y: &Sum,
    ) -> Result<(Sum, Equation), NatDefinitionElabError> {
        context.tick()?;
        let (left, right) = (self.written(x), self.written(y));
        let constant = x.constant.add(&y.constant);
        let (k, l) = (numeral(&x.constant), numeral(&y.constant));
        let (a, b) = match (self.terms(&x.terms), self.terms(&y.terms)) {
            (Some(a), Some(b)) => (a, b),
            (Some(a), None) => {
                let proof = if y.constant.is_zero() {
                    Some(law("Nat.add_zero", [&left]))
                } else if x.constant.is_zero() {
                    None
                } else {
                    Some(law("Nat.add_assoc", [&a, &k, &l]))
                };
                let terms = x.terms.clone();
                return Ok((Sum { terms, constant }, proof));
            }
            (None, Some(b)) => {
                let proof = if x.constant.is_zero() {
                    law("Nat.zero_add", [&right])
                } else if y.constant.is_zero() {
                    law("Nat.add_comm", [&k, &b])
                } else {
                    law("Nat.add_left_comm", [&k, &b, &l])
                };
                let terms = y.terms.clone();
                return Ok((Sum { terms, constant }, Some(proof)));
            }
            (None, None) => {
                let terms = Vec::new();
                return Ok((Sum { terms, constant }, None));
            }
        };
        let (terms, merged) = self.merged(context, &x.terms, &y.terms)?;
        let variables = self.add(&a, &b);
        let sum = Sum { terms, constant };
        if sum.constant.is_zero() {
            return Ok((sum, merged));
        }
        let k_and_l = numeral(&sum.constant);
        let regrouped = self.add(&variables, &k_and_l);
        let moved = match (x.constant.is_zero(), y.constant.is_zero()) {
            (false, false) => law("Nat.add_add_add_comm", [&a, &k, &b, &l]),
            (false, true) => law("Nat.add_right_comm", [&a, &k, &b]),
            _ => self.reversed(
                &regrouped,
                &self.add(&left, &right),
                law("Nat.add_assoc", [&a, &b, &l]),
            ),
        };
        let Some(front) = self.terms(&sum.terms) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let settled = self.both([&variables, &front], merged, [&k_and_l, &k_and_l], None);
        let proof = self.chain(
            &self.add(&left, &right),
            &regrouped,
            &self.written(&sum),
            Some(moved),
            settled,
        );
        Ok((sum, proof))
    }

    /// `k * x` for a sum as written.
    fn multiple(
        &self,
        context: &mut Context,
        k: &BigNat,
        x: &Sum,
    ) -> Result<(Sum, Equation), NatDefinitionElabError> {
        let whole = self.written(x);
        if k.is_zero() {
            let zero = Sum {
                terms: Vec::new(),
                constant: BigNat::zero(),
            };
            return Ok((zero, Some(law("Nat.zero_mul", [&whole]))));
        }
        if *k == one() {
            return Ok((x.clone(), Some(law("Nat.one_mul", [&whole]))));
        }
        let factor = numeral(k);
        let multiple =
            |value: &Expr| apply(self.multiplier.clone(), [factor.clone(), value.clone()]);
        // From the left: `so_far` is the part of the sum already multiplied.
        let mut so_far: Option<(Expr, Expr, Equation)> = None;
        let mut terms = Vec::new();
        let constant = k.mul(&x.constant);
        let summands = x
            .terms
            .iter()
            .map(Some)
            .chain((!x.constant.is_zero() || x.terms.is_empty()).then_some(None));
        for summand in summands {
            context.tick()?;
            let (value, product, proof) = match summand {
                Some(term) => {
                    let scaled = Term {
                        coefficient: k.mul(&term.coefficient),
                        atom: term.atom,
                    };
                    let (value, product) = (self.term(term), self.term(&scaled));
                    let proof = (term.coefficient != one()).then(|| {
                        let atom = &self.atoms[term.atom];
                        self.reversed(
                            &product,
                            &multiple(&value),
                            law(
                                "Nat.mul_assoc",
                                [&factor, &numeral(&term.coefficient), atom],
                            ),
                        )
                    });
                    terms.push(scaled);
                    (value, product, proof)
                }
                None => (numeral(&x.constant), numeral(&constant), None),
            };
            so_far = Some(match so_far {
                None => (value, product, proof),
                Some((front, scaled_front, front_proof)) => {
                    let sum = self.add(&front, &value);
                    let split = self.add(&multiple(&front), &multiple(&value));
                    let result = self.add(&scaled_front, &product);
                    let spread = law("Nat.mul_add", [&factor, &front, &value]);
                    let settled = self.both(
                        [&multiple(&front), &scaled_front],
                        front_proof,
                        [&multiple(&value), &product],
                        proof,
                    );
                    let proof = self.chain(&multiple(&sum), &split, &result, Some(spread), settled);
                    (sum, result, proof)
                }
            });
        }
        let proof = so_far.and_then(|(_, _, proof)| proof);
        Ok((Sum { terms, constant }, proof))
    }

    /// `expression` as a sum, with the proof that it equals the sum as written.
    /// `None` when there are too many summands to sort them one by one.
    fn sum_of(
        &mut self,
        context: &mut Context,
        expression: &Expr,
        depth: usize,
    ) -> Result<Option<(Sum, Equation)>, NatDefinitionElabError> {
        context.tick()?;
        if depth == 0 || self.summands >= MAX_SUMMANDS {
            return Ok(None);
        }
        let expression = strip_mdata_and_ascription(expression);
        if let Some(constant) = nat_literal(expression, self.limits)? {
            self.summands += 1;
            let terms = Vec::new();
            return Ok(Some((Sum { terms, constant }, None)));
        }
        let operands = binary_expression(expression, "Nat").or_else(|| {
            let [argument] = arguments_of(expression, "Nat.succ")?;
            Some((Binary::Add, argument, numeral(&one())))
        });
        match operands {
            Some((Binary::Add, left, right)) => {
                let Some((x, first)) = self.sum_of(context, &left, depth - 1)? else {
                    return Ok(None);
                };
                let Some((y, second)) = self.sum_of(context, &right, depth - 1)? else {
                    return Ok(None);
                };
                let (a, b) = (self.written(&x), self.written(&y));
                let parts = self.both([&left, &a], first, [&right, &b], second);
                let (sum, proof) = self.total(context, &x, &y)?;
                let proof = self.chain(
                    &self.add(&left, &right),
                    &self.add(&a, &b),
                    &self.written(&sum),
                    parts,
                    proof,
                );
                return Ok(Some((sum, proof)));
            }
            Some((Binary::Mul, left, right)) => {
                let (factor, value, swapped) = if let Some(k) = nat_literal(&left, self.limits)? {
                    (Some(k), right.clone(), None)
                } else {
                    let k = nat_literal(&right, self.limits)?;
                    (k, left.clone(), Some(law("Nat.mul_comm", [&left, &right])))
                };
                if let Some(k) = factor {
                    return self.product(context, &k, &value, swapped, depth - 1);
                }
            }
            _ => {}
        }
        let atom = match self.index.get(expression) {
            Some(&atom) => atom,
            None if self.atoms.len() >= self.limits.max_variables => return Ok(None),
            None => {
                self.atoms.push(expression.clone());
                self.index.insert(expression.clone(), self.atoms.len() - 1);
                self.atoms.len() - 1
            }
        };
        self.summands += 1;
        let sum = Sum {
            terms: vec![Term {
                coefficient: one(),
                atom,
            }],
            constant: BigNat::zero(),
        };
        Ok(Some((sum, None)))
    }

    /// `k * value`, or `value * k` with the proof `swapped` that turns it round.
    fn product(
        &mut self,
        context: &mut Context,
        k: &BigNat,
        value: &Expr,
        swapped: Equation,
        depth: usize,
    ) -> Result<Option<(Sum, Equation)>, NatDefinitionElabError> {
        let Some((sum, inner)) = self.sum_of(context, value, depth)? else {
            return Ok(None);
        };
        if k.limbs_le().len() + 1 >= self.limits.max_coefficient_limbs {
            return Ok(None);
        }
        let factor = numeral(k);
        let given = apply(self.multiplier.clone(), [value.clone(), factor.clone()]);
        let product = self.times(k, value);
        let written = self.written(&sum);
        let inner = inner.map(|proof| {
            apply(
                Expr::const_(
                    Name::from_components(["congrArg"]),
                    vec![Level::one(), Level::one()],
                ),
                [
                    self.nat.clone(),
                    self.nat.clone(),
                    value.clone(),
                    written.clone(),
                    Expr::app(self.multiplier.clone(), factor),
                    proof,
                ],
            )
        });
        let (scaled, spread) = self.multiple(context, k, &sum)?;
        let result = self.written(&scaled);
        let proof = self.chain(&product, &self.times(k, &written), &result, inner, spread);
        let proof = self.chain(&given, &product, &result, swapped, proof);
        Ok(Some((scaled, proof)))
    }
}

/// How often each input is used, with all numbers whole. A division by the
/// common divisor of a row undoes itself here unless it rounded the bound.
fn uses(
    context: &mut Context,
    certificate: &OmegaCertificate,
    limits: OmegaLimits,
) -> Result<Option<Vec<BigNat>>, NatDefinitionElabError> {
    let mut rows: Vec<LinearConstraint> = Vec::with_capacity(certificate.steps.len());
    let mut divisors = Vec::with_capacity(certificate.steps.len());
    for step in &certificate.steps {
        context.tick()?;
        let row = |index: &u32| rows.get(*index as usize);
        let (row, divisor) = match step {
            OmegaStep::Input { index } => match certificate.inputs.get(*index as usize) {
                Some(row) => (row.clone(), None),
                None => return Ok(None),
            },
            OmegaStep::Combine {
                left,
                right,
                left_scale,
                right_scale,
            } => {
                let (Some(left), Some(right)) = (row(left), row(right)) else {
                    return Ok(None);
                };
                let row = combine_rows(context, left, right, left_scale, right_scale, limits)?;
                (row, None)
            }
            OmegaStep::DivideGcd { source } => {
                let Some(source) = row(source) else {
                    return Ok(None);
                };
                let (row, divisor) = divide_row(context, source, limits)?;
                (row, Some(divisor))
            }
        };
        rows.push(row);
        divisors.push(divisor);
    }
    let mut used = vec![BigNat::zero(); certificate.steps.len()];
    let mut inputs = vec![BigNat::zero(); certificate.inputs.len()];
    let Some(conclusion) = used.get_mut(certificate.conclusion as usize) else {
        return Ok(None);
    };
    *conclusion = one();
    for index in (0..certificate.steps.len()).rev() {
        context.tick()?;
        if used[index].is_zero() {
            continue;
        }
        if let Some(divisor) = &divisors[index] {
            let common = divisor.gcd(&used[index]);
            let factor = divisor.div(&common);
            if factor != one() {
                for value in used.iter_mut().chain(&mut inputs) {
                    *value = value.mul(&factor);
                }
            }
        }
        let times = used[index].clone();
        if times.limbs_le().len() > limits.max_coefficient_limbs {
            return Ok(None);
        }
        let mut give = |target: u32, amount: BigNat| {
            let slot = used.get_mut(target as usize);
            slot.map(|slot| *slot = slot.add(&amount))
        };
        let given = match &certificate.steps[index] {
            OmegaStep::Input { index } => {
                let slot = inputs.get_mut(*index as usize);
                slot.map(|slot| *slot = slot.add(&times))
            }
            OmegaStep::Combine {
                left,
                right,
                left_scale,
                right_scale,
            } => give(*left, times.mul(left_scale))
                .and_then(|()| give(*right, times.mul(right_scale))),
            OmegaStep::DivideGcd { source } => divisors[index]
                .as_ref()
                .and_then(|divisor| give(*source, times.div(divisor))),
        };
        if given.is_none() {
            return Ok(None);
        }
    }
    Ok(Some(inputs))
}

impl Context {
    /// A proof of `False` from linear facts `0 ≤ e` between natural numbers.
    pub(super) fn omega_sum_proof(
        &mut self,
        facts: &[(usize, Expr)],
        certificate: &OmegaCertificate,
        limits: OmegaLimits,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        // The last lemma cited. Its module imports those of all the others.
        let closing = Name::from_components(["Lean", "Grind", "Nat", "eq_of_le_of_le"]);
        if certificate.inputs.len() != facts.len() || !self.txn.env.contains(&closing) {
            return Ok(None);
        }
        let Some(uses) = uses(self, certificate, limits)? else {
            return Ok(None);
        };
        let mut used = Vec::new();
        for ((_, evidence), times) in facts.iter().zip(uses) {
            if times.is_zero() {
                continue;
            }
            let Some(inequality) = natural_inequality(evidence) else {
                return Ok(None);
            };
            used.push((inequality, times));
        }
        let mut sums = Sums::new(limits);
        let Some(total) = sums.added_up(self, used)? else {
            return Ok(None);
        };
        sums.contradiction(self, total)
    }
}

impl Sums {
    /// All inequalities, each as often as it is used, as one.
    fn added_up(
        &self,
        context: &mut Context,
        used: Vec<(Inequality, BigNat)>,
    ) -> Result<Option<Inequality>, NatDefinitionElabError> {
        // `0 ≤ x` needs no summand on the left.
        let (bare, stated): (Vec<_>, Vec<_>) = used.into_iter().partition(|(inequality, _)| {
            arguments_of::<1>(&inequality.proof, "Nat.zero_le").is_some()
        });
        let mut total: Option<Inequality> = None;
        for (inequality, times) in stated {
            context.tick()?;
            let Inequality { left, right, proof } = inequality;
            let next = if times == one() {
                Inequality { left, right, proof }
            } else {
                Inequality {
                    proof: law(
                        "Nat.mul_le_mul_left",
                        [&left, &right, &numeral(&times), &proof],
                    ),
                    left: self.times(&times, &left),
                    right: self.times(&times, &right),
                }
            };
            total = Some(match total {
                None => next,
                Some(sum) => Inequality {
                    proof: law(
                        "Nat.add_le_add",
                        [
                            &sum.left,
                            &sum.right,
                            &next.left,
                            &next.right,
                            &sum.proof,
                            &next.proof,
                        ],
                    ),
                    left: self.add(&sum.left, &next.left),
                    right: self.add(&sum.right, &next.right),
                },
            });
        }
        let Some(mut total) = total else {
            return Ok(None);
        };
        for (inequality, times) in bare {
            context.tick()?;
            let summand = if times == one() {
                inequality.right
            } else {
                self.times(&times, &inequality.right)
            };
            total.proof = law(
                "Nat.le_add_right_of_le",
                [&total.left, &total.right, &summand, &total.proof],
            );
            total.right = self.add(&total.right, &summand);
        }
        Ok(Some(total))
    }

    /// `False` from an inequality whose sides differ only by their constants.
    fn contradiction(
        &mut self,
        context: &mut Context,
        total: Inequality,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some((x, first)) = self.sum_of(context, &total.left, MAX_DEPTH)? else {
            return Ok(None);
        };
        self.summands = 0;
        let Some((y, second)) = self.sum_of(context, &total.right, MAX_DEPTH)? else {
            return Ok(None);
        };
        if x.terms != y.terms || x.constant <= y.constant {
            return Ok(None);
        }
        let (k, l) = (numeral(&x.constant), numeral(&y.constant));
        let (left, mut right) = (self.written(&x), self.written(&y));
        let mut second = second;
        let variables = self.terms(&x.terms);
        if let Some(variables) = &variables
            && y.constant.is_zero()
        {
            // The law of cancellation wants a constant on both sides.
            let with_zero = self.add(variables, &l);
            let zero = self.reversed(&with_zero, variables, law("Nat.add_zero", [variables]));
            second = self.chain(&total.right, &right, &with_zero, second, Some(zero));
            right = with_zero;
        }
        let order = |name: &str| Expr::const_(Name::from_components([name]), vec![Level::zero()]);
        let instance = constant("instLENat");
        let mut proof = total.proof;
        if let Some(first) = first {
            proof = apply(
                order("le_of_eq_of_le"),
                [
                    self.nat.clone(),
                    left.clone(),
                    total.left.clone(),
                    total.right.clone(),
                    instance.clone(),
                    self.reversed(&total.left, &left, first),
                    proof,
                ],
            );
        }
        if let Some(second) = second {
            proof = apply(
                order("le_of_le_of_eq"),
                [
                    self.nat.clone(),
                    left,
                    total.right,
                    right,
                    instance,
                    proof,
                    second,
                ],
            );
        }
        if let Some(variables) = &variables {
            proof = law("Nat.le_of_add_le_add_left", [variables, &k, &l, &proof]);
        }
        let truth = |value: &str| {
            apply(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
                [constant("Bool"), constant(value)],
            )
        };
        let other = law("Nat.le_of_ble_eq_true", [&l, &k, &truth("Bool.true")]);
        let equal = law("Lean.Grind.Nat.eq_of_le_of_le", [&k, &l, &proof, &other]);
        Ok(Some(law(
            "Nat.ne_of_beq_eq_false",
            [&k, &l, &truth("Bool.false"), &equal],
        )))
    }
}
