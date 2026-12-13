//! A failed bounded search is not evidence that `try grind` may backtrack.
//! Look for a concrete interpretation of the problem visible to grind in
//! which all hypotheses hold and the goal is false. This witnesses failure
//! of the tactic, not falsity in Lean: `rfl` can unfold a definition that
//! `grind only` treats as an uninterpreted symbol. It never produces a proof.
//!
//! Predicates on Nat and Int are periodic truth tables. A quantified number
//! represents a whole parity class, not one sampled integer. Only operations
//! respecting that quotient may inspect it. Order and equality require
//! exact numbers or the very same binder. Unknown cases stay unsupported.
use super::super::omega;
use super::*;

const MAX_ASSIGNMENTS: usize = 1024;
const MAX_STEPS: usize = 32_768;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Truth(bool),
    Number(i128),
    Variable(usize, bool),
    Parity(bool),
    Predicate { arity: u8, bits: u16 },
    Identity,
    ConstantZero,
    BinaryZero,
    // Without funCC, f x and f x y have different first-order symbols.
    // At function sort use the zero function. At full arity also try the
    // first projection, independent of that function-sort interpretation.
    UnaryProjection,
    BinaryProjection,
    PartialProjection(i128),
    EmptyType,
}

impl Value {
    fn parity(self) -> Option<bool> {
        match self {
            Self::Parity(bit) | Self::Variable(_, bit) => Some(bit),
            Self::Number(n) => Some(n & 1 != 0),
            _ => None,
        }
    }

    fn apply(self, arg: Self) -> Option<Self> {
        match self {
            Self::Identity | Self::UnaryProjection => Some(arg),
            Self::ConstantZero => Some(Self::Number(0)),
            Self::BinaryZero => Some(Self::ConstantZero),
            Self::BinaryProjection => match arg {
                Self::Number(n) => Some(Self::PartialProjection(n)),
                _ => None,
            },
            Self::PartialProjection(n) => Some(Self::Number(n)),
            Self::Predicate { arity, bits } => {
                let remaining = arity.checked_sub(1)?;
                let shift = u8::from(arg.parity()?) << remaining;
                let bits = bits >> shift;
                Some(if remaining == 0 {
                    Self::Truth(bits & 1 != 0)
                } else {
                    Self::Predicate {
                        arity: remaining,
                        bits,
                    }
                })
            }
            _ => None,
        }
    }

    fn function_sort(self) -> Option<Self> {
        match self {
            Self::UnaryProjection | Self::PartialProjection(_) => Some(Self::ConstantZero),
            Self::Identity | Self::ConstantZero => Some(self),
            _ => None,
        }
    }
}

#[derive(Default)]
struct Model {
    assignments: HashMap<Expr, Value>,
    reductions: HashMap<Expr, Expr>,
    bound: Vec<Option<Value>>,
    steps: usize,
}

fn numeric(ty: &Expr) -> bool {
    *ty == constant("Nat") || *ty == constant("Int")
}

impl Model {
    // Never interpret an arbitrary dictionary as standard arithmetic.
    // A concrete implementation may nevertheless compute on open locals,
    // for example an Add instance that returns its left argument.
    fn prepare_operations(
        &mut self,
        context: &mut Context,
        target: &Expr,
        hypotheses: &[Expr],
    ) -> Result<(), Error> {
        let mut pending = vec![target];
        pending.extend(hypotheses);
        let mut seen = HashSet::new();
        while let Some(term) = pending.pop() {
            context.tick()?;
            if !seen.insert(term) {
                continue;
            }
            match term.node() {
                ExprNode::App { f, a } => {
                    pending.extend([f, a]);
                    if !term.has_loose_bvars() && omega::custom_operation(term) {
                        let reduced = context.whnf(term)?;
                        if reduced != *term {
                            self.reductions.insert(term.clone(), reduced);
                        }
                    }
                }
                ExprNode::MData { expr, .. } => pending.push(expr),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.extend([binder_type, body]);
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn empty(&self, domain: &Expr) -> bool {
        self.assignments.get(domain) == Some(&Value::EmptyType)
    }

    fn choices(&self, ty: &Expr) -> Option<Vec<Value>> {
        if *ty == Expr::sort(Level::zero()) {
            return Some(vec![Value::Truth(false), Value::Truth(true)]);
        }
        if *ty == Expr::sort(Level::one()) {
            // No element of this type can subsequently be assigned a value.
            return Some(vec![Value::EmptyType]);
        }
        if numeric(ty) {
            let lo = if *ty == constant("Nat") { 0 } else { -8 };
            return Some((lo..=8).map(Value::Number).collect());
        }
        let mut result = ty;
        let mut arity = 0;
        while let ExprNode::ForallE {
            binder_type, body, ..
        } = result.node()
        {
            if arity == 2 || !(numeric(binder_type) || self.empty(binder_type)) {
                return None;
            }
            if arity == 0 && numeric(binder_type) && binder_type == body {
                return Some(vec![Value::ConstantZero, Value::Identity]);
            }
            arity += 1;
            result = body;
        }
        (arity > 0 && *result == Expr::sort(Level::zero())).then(|| {
            (0..1 << (1 << arity))
                .map(|bits| Value::Predicate { arity, bits })
                .collect()
        })
    }

    fn proposition(&mut self, term: &Expr, depth: usize) -> Option<bool> {
        match self.eval(term, depth)? {
            Value::Truth(value) => Some(value),
            _ => None,
        }
    }

    fn quantified(
        &mut self,
        domain: &Expr,
        body: &Expr,
        exists: bool,
        depth: usize,
    ) -> Option<bool> {
        if self.empty(domain) {
            return Some(!exists);
        }
        if !numeric(domain) {
            return None;
        }
        for odd in [false, true] {
            let arg = Value::Variable(self.bound.len(), odd);
            let value = if exists && !matches!(body.node(), ExprNode::Lam { .. }) {
                let Value::Truth(value) = self.eval(body, depth)?.apply(arg)? else {
                    return None;
                };
                value
            } else {
                let body = match body.node() {
                    ExprNode::Lam { body, .. } if exists => body,
                    _ => body,
                };
                self.bound.push(Some(arg));
                let value = self.proposition(body, depth);
                self.bound.pop();
                value?
            };
            if value == exists {
                return Some(exists);
            }
        }
        Some(!exists)
    }

    fn eval(&mut self, term: &Expr, depth: usize) -> Option<Value> {
        if self.steps >= MAX_STEPS || depth >= 64 {
            return None;
        }
        self.steps += 1;
        let next = depth + 1;
        if let Some(value) = self.assignments.get(term) {
            return Some(*value);
        }
        if let Some(reduced) = self.reductions.get(term).cloned() {
            return self.eval(&reduced, next);
        }
        match term.node() {
            ExprNode::BVar { idx } => return *self.bound.iter().rev().nth(*idx as usize)?,
            ExprNode::MData { expr, .. } => return self.eval(expr, next),
            ExprNode::ForallE {
                binder_type, body, ..
            } => {
                if numeric(binder_type) || self.empty(binder_type) {
                    return self
                        .quantified(binder_type, body, false, next)
                        .map(Value::Truth);
                }
                let premise = self.proposition(binder_type, next)?;
                if !premise {
                    return Some(Value::Truth(true));
                }
                self.bound.push(None);
                let conclusion = self.proposition(body, next);
                self.bound.pop();
                return conclusion.map(Value::Truth);
            }
            _ => {}
        }
        if *term == constant("True") || *term == constant("False") {
            return Some(Value::Truth(*term == constant("True")));
        }
        if let Some(n) = omega::small_numeral(term) {
            return Some(Value::Number(i128::from(n)));
        }
        if let Some((domain, predicate)) = binary(term, "Exists") {
            return self
                .quantified(&domain, &predicate, true, next)
                .map(Value::Truth);
        }
        for op in ["And", "Or", "Iff"] {
            if let Some((left, right)) = binary(term, op) {
                let a = self.proposition(&left, next)?;
                let b = self.proposition(&right, next)?;
                return Some(Value::Truth(match op {
                    "And" => a && b,
                    "Or" => a || b,
                    _ => a == b,
                }));
            }
        }
        if let Some(cmp) = omega::comparison(term) {
            let a = self.eval(&cmp.left, next)?;
            let b = self.eval(&cmp.right, next)?;
            // The identity map preserves a binder exactly. Equal residues
            // alone (including two different binders) say nothing about Eq.
            if matches!(a, Value::Variable(..)) && a == b {
                return Some(Value::Truth(matches!(
                    cmp.relation,
                    omega::Relation::Eq | omega::Relation::Le
                )));
            }
            let (Value::Number(a), Value::Number(b)) = (a, b) else {
                return None;
            };
            return Some(Value::Truth(match cmp.relation {
                omega::Relation::Eq => a == b,
                omega::Relation::Ne => a != b,
                omega::Relation::Le => a <= b,
                omega::Relation::Lt => a < b,
            }));
        }
        if let Some((_, _, left, right)) = equality_target(term) {
            let a = self.eval(&left, next)?;
            let b = self.eval(&right, next)?;
            return match (a, b) {
                (Value::Truth(_), Value::Truth(_)) => Some(Value::Truth(a == b)),
                _ => Some(Value::Truth(a.function_sort()? == b.function_sort()?)),
            };
        }
        if let Some((op, left, right)) = omega::small_arithmetic(term) {
            let a = self.eval(&left, next)?;
            let b = self.eval(&right, next)?;
            return match op {
                omega::Binary::Add => Some(match (a, b) {
                    (Value::Number(a), Value::Number(b)) => Value::Number(a.checked_add(b)?),
                    _ => Value::Parity(a.parity()? ^ b.parity()?),
                }),
                omega::Binary::Mul => Some(match (a, b) {
                    (Value::Number(a), Value::Number(b)) => Value::Number(a.checked_mul(b)?),
                    _ => Value::Parity(a.parity()? & b.parity()?),
                }),
                omega::Binary::Sub => None,
            };
        }
        let ExprNode::App { f, a } = term.node() else {
            return None;
        };
        self.eval(f, next)?.apply(self.eval(a, next)?)
    }
}

pub(super) fn found(
    context: &mut Context,
    target: &Expr,
    mut hypotheses: Vec<Expr>,
    symbols: std::collections::BTreeSet<Name>,
    only: bool,
    fun_cc: &HashSet<Name>,
) -> Result<bool, Error> {
    use fln_env::constants::{ConstantInfo, DefinitionSafety, ReducibilityHints};

    let mut model = Model::default();
    let mut variables = Vec::new();
    // Opaque functions are uninterpreted. Enumerate their interpretations
    // once per name, in stable order, including inside selected hypotheses.
    for symbol in symbols {
        context.tick()?;
        let Some(info) = context.txn.env.find(&symbol) else {
            continue;
        };
        let base = info.constant_val();
        if !base.level_params.is_empty() {
            continue;
        }
        let first_order = !fun_cc.contains(&symbol);
        let term = Expr::const_(symbol, vec![]);
        let mut choices = model.choices(&base.type_);
        if matches!(info, ConstantInfo::Opaque(value) if !value.is_unsafe) {
            if let ExprNode::ForallE {
                binder_type, body, ..
            } = base.type_.node()
                && numeric(binder_type)
                && let ExprNode::ForallE {
                    binder_type: second,
                    body: result,
                    ..
                } = body.node()
                && second == binder_type
                && result == binder_type
            {
                choices = Some(vec![Value::BinaryZero]);
                if first_order {
                    choices = Some(vec![Value::BinaryZero, Value::BinaryProjection]);
                }
            } else if first_order
                && let Some(values) = &mut choices
                && values.first() == Some(&Value::ConstantZero)
            {
                values.push(Value::UnaryProjection);
            }
        }
        let Some(mut choices) = choices else {
            continue;
        };
        match info {
            ConstantInfo::Opaque(value) if !value.is_unsafe => {}
            // Ordinary numeric definitions stay folded under `only`. If
            // selected, their equations are among the required hypotheses.
            ConstantInfo::Defn(value)
                if only
                    && value.safety == DefinitionSafety::Safe
                    && matches!(value.hints, ReducibilityHints::Regular(_))
                    && matches!(
                        choices.first(),
                        Some(Value::Number(_) | Value::ConstantZero)
                    ) =>
            {
                if let Some(n) = omega::small_numeral(&value.value) {
                    let literal = Value::Number(i128::from(n));
                    if !choices.contains(&literal) {
                        choices.push(literal);
                    }
                }
                if normalize(context, &term)? != term {
                    continue;
                }
            }
            _ => continue,
        }
        variables.push((term, choices));
    }
    for local in context.txn.lctx.decls().to_vec() {
        context.tick()?;
        // Use exactly the visibility of grind_proof_goal. In particular the
        // private recursive self marker must not assume the goal itself.
        if context.is_matrix_hypothesis(&local) {
            continue;
        }
        if local.is_let() {
            return Ok(false);
        }
        let ty = context.instantiate(&local.type_)?;
        if let Some(choices) = model.choices(&ty) {
            let var = Expr::fvar(local.id);
            model.assignments.insert(var.clone(), choices[0]);
            variables.push((var, choices));
        } else if is_prop(context, &ty)? {
            hypotheses.push(ty);
        } else {
            return Ok(false);
        }
    }
    model.prepare_operations(context, target, &hypotheses)?;
    for index in 0..MAX_ASSIGNMENTS {
        let mut digits = index;
        for (id, choices) in &variables {
            context.tick()?;
            model
                .assignments
                .insert(id.clone(), choices[digits % choices.len()]);
            digits /= choices.len();
        }
        if digits != 0 || model.steps >= MAX_STEPS {
            break;
        }
        let start = model.steps;
        let witness = model.proposition(target, 0) == Some(false)
            && hypotheses
                .iter()
                .all(|h| model.proposition(h, 0) == Some(true));
        for _ in start..model.steps {
            context.tick()?;
        }
        if witness {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::NatLit;

    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(value)))
    }

    #[test]
    fn both_classes_are_needed_for_a_universal_predicate() {
        let p = FVarId(name("p"));
        let predicate = Expr::fvar(p.clone());
        let all = arrow(constant("Nat"), Expr::app(predicate.clone(), bound()));
        let some = apply(
            Expr::const_(name("Exists"), vec![Level::one()]),
            [constant("Nat"), predicate],
        );
        let mut model = Model::default();
        for bits in 0..4 {
            model
                .assignments
                .insert(Expr::fvar(p.clone()), Value::Predicate { arity: 1, bits });
            assert_eq!(model.proposition(&all, 0), Some(bits == 3));
            assert_eq!(model.proposition(&some, 0), Some(bits != 0));
            assert!(model.bound.is_empty());
        }
    }

    #[test]
    fn quantified_order_and_equality_cannot_use_representatives() {
        // Both 0 and 1 satisfy x < 2. This does not cover Nat.
        let lt = apply(constant("Nat.lt"), [bound(), nat(2)]);
        let eq = equality::equation(Level::one(), constant("Nat"), bound(), nat(0));
        let mut model = Model::default();
        for body in [lt, eq] {
            assert_eq!(model.proposition(&arrow(constant("Nat"), body), 0), None);
            assert!(model.bound.is_empty());
        }
    }

    #[test]
    fn equal_parity_does_not_identify_two_binders() {
        let first = Expr::bvar(1).unwrap();
        let body = equality::equation(Level::one(), constant("Nat"), first, bound());
        let all = arrow(constant("Nat"), arrow(constant("Nat"), body));
        assert_eq!(Model::default().proposition(&all, 0), None);
    }

    #[test]
    fn a_counterexample_must_satisfy_every_selected_hypothesis() {
        let mut context = Context::new(
            &Environment::new(),
            Budget::for_stack_bytes(2 * 1024 * 1024),
        );
        let goal = constant("False");
        let check = |context: &mut Context, hypotheses| {
            found(
                context,
                &goal,
                hypotheses,
                Default::default(),
                false,
                &HashSet::new(),
            )
            .unwrap()
        };
        assert!(check(&mut context, vec![constant("True")]));
        assert!(!check(&mut context, vec![constant("True"), goal.clone()]));
        assert!(!check(&mut context, vec![constant("unknown")]));
    }

    #[test]
    fn unsupported_numbers_and_budget_exhaustion_cannot_be_witnesses() {
        let mut model = Model::default();
        let huge = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![1, 1])));
        let mul = apply(constant("Nat.mul"), [nat(u64::MAX), nat(u64::MAX)]);
        assert!(model.eval(&huge, 0).is_none());
        assert!(model.eval(&mul, 0).is_none());
        model.steps = MAX_STEPS;
        assert_eq!(model.proposition(&constant("False"), 0), None);
    }
}
