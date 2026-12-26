//! Matching a rule's pattern to a term of the same shape, without the unifier.
//!
//! Most of the matches that `simp` and `rw` make need no conversion: outside the rule's holes the
//! pattern and the term are the same expression, and each hole stands for one closed subterm.
//! Unification gives a hole the other side as it stands (`isDefEqQuickOther`, vendored
//! `src/Lean/Meta/ExprDefEq.lean`), so reading the subterms off the term gives the same answer.
//! Numerals added to natural numbers are the exception (`isDefEqOffset`, vendored
//! `src/Lean/Meta/Offset.lean`): both sides are split into what is left and the sum of all that is
//! added. The hole of `?n + 1` stands for `n` where the term is `n + 0 + 1`, not for `n + 0`.
//!
//! The types of applications agree without a comparison. Both sides are well typed. Under equal
//! heads with equal universes, the argument that a hole stands for has the type that the head gives
//! the hole once the arguments before it are equal. The type of a local is at hand and compared.
//! The proof that uses the match is checked like any other.
//!
//! Wherever more has to be decided, nothing is assigned and the unifier decides.

use super::*;
use fln_core::level::LevelView;

/// Nodes of a pattern that are compared before the unifier takes over.
const MAX_STEPS: u32 = 512;

/// What a pattern's holes stand for, in the order they were met.
#[derive(Default)]
struct Found {
    terms: Vec<(MVarId, Expr)>,
    levels: Vec<(LMVarId, Level)>,
    steps: u32,
}

impl Context {
    /// Assign the holes of `pattern`, of type `alpha`, where `occurrence` has its shape. False,
    /// with nothing assigned, says only that the unifier has to be asked.
    pub(super) fn match_same_shape(
        &mut self,
        pattern: &Expr,
        alpha: &Expr,
        occurrence: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        // Equations that wait, and goals solved under a binder, are settled by the unifier. It
        // also reads through the lets that ascriptions and pattern variables leave.
        if occurrence.has_expr_mvar()
            || occurrence.has_level_mvar()
            || occurrence.has_loose_bvars()
            || !self.equations.is_empty()
            || !self.bound_metavars.is_empty()
            || self.simp_reductions.is_some_and(|config| !config.zeta)
            || self.has_matrix_aliases()
        {
            return Ok(false);
        }
        let has_the_stated_type = match pattern.node() {
            ExprNode::App { .. } => true,
            ExprNode::FVar { id } => {
                let local = self.txn.lctx.find(id);
                local.is_some_and(|local| local.type_.is_alpha_equiv(alpha))
            }
            _ => false,
        };
        if !has_the_stated_type {
            return Ok(false);
        }
        let mut found = Found::default();
        let same = found.compare(&self.txn, pattern, occurrence) && found.settles(&self.txn, alpha);
        for _ in 0..found.steps {
            self.tick()?;
        }
        if !same {
            return Ok(false);
        }
        for (id, level) in found.levels {
            let earlier = self
                .txn
                .universes
                .assign_scoped(id, level)
                .expect("an assignable universe hole");
            debug_assert!(earlier.is_none());
        }
        for (id, value) in found.terms {
            let awakened = self
                .txn
                .assign_mvar(id, value, AssignmentJustification::DirectDefEq)
                .expect("an open hole takes a term without holes");
            assert!(awakened.is_empty(), "private source queue");
        }
        Ok(true)
    }
}

impl Found {
    /// Whether `pattern` is `term` with holes, arguments compared from left to right.
    fn compare(&mut self, txn: &ElabTxn, pattern: &Expr, term: &Expr) -> bool {
        let mut pending = vec![(pattern, term)];
        while let Some((pattern, term)) = pending.pop() {
            self.steps += 1;
            if self.steps > MAX_STEPS {
                return false;
            }
            if !pattern.has_expr_mvar() && !pattern.has_level_mvar() {
                if !pattern.is_alpha_equiv(term) {
                    return false;
                }
                continue;
            }
            match (pattern.node(), term.node()) {
                (ExprNode::MVar { id }, _) => {
                    if let Some(value) = txn.mvars.get_assigned_expr(id) {
                        pending.push((value, term));
                    } else if !self.fill(txn, id, term) {
                        return false;
                    }
                }
                (ExprNode::App { f, a }, ExprNode::App { f: g, a: b }) => {
                    if !keeps_its_arguments(txn, f) || self.may_be_split(txn, pattern, term) {
                        return false;
                    }
                    let (mut f, mut g) = (f, g);
                    pending.push((a, b));
                    while let (ExprNode::App { f: next, a }, ExprNode::App { f: other, a: b }) =
                        (f.node(), g.node())
                    {
                        pending.push((a, b));
                        (f, g) = (next, other);
                    }
                    pending.push((f, g));
                }
                (
                    ExprNode::Lam {
                        binder_type, body, ..
                    },
                    ExprNode::Lam {
                        binder_type: domain,
                        body: inner,
                        ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        binder_type, body, ..
                    },
                    ExprNode::ForallE {
                        binder_type: domain,
                        body: inner,
                        ..
                    },
                ) => pending.extend([(body, inner), (binder_type, domain)]),
                (
                    ExprNode::Const { name, levels },
                    ExprNode::Const {
                        name: other,
                        levels: actual,
                    },
                ) => {
                    if name != other
                        || levels.len() != actual.len()
                        || !levels
                            .iter()
                            .zip(actual)
                            .all(|(level, actual)| self.compare_levels(txn, level, actual))
                    {
                        return false;
                    }
                }
                (ExprNode::Sort { level }, ExprNode::Sort { level: actual }) => {
                    if !self.compare_levels(txn, level, actual) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Whether both sides may be sums with a numeral of which `term` has more to split off than
    /// `pattern` shows. Whether it is a numeral, and one of `Nat`, is for the unifier to say.
    fn may_be_split(&self, txn: &ElabTxn, pattern: &Expr, term: &Expr) -> bool {
        let Some((_, added)) = sum(pattern) else {
            return false;
        };
        if !sum(term).is_some_and(|(rest, _)| sum(rest).is_some()) {
            return false;
        }
        // What has a hole that is still open is not known to be a numeral.
        let is_open = |id: &MVarId| !txn.mvars.is_assigned(id) && !self.stands_for(id);
        !added.is_some_and(|added| txn.mvars.collect_mvars(added).iter().any(is_open))
    }

    /// Let the open hole `id` stand for `term`, or compare `term` with what it stands for.
    fn fill(&mut self, txn: &ElabTxn, id: &MVarId, term: &Expr) -> bool {
        if term.has_loose_bvars() {
            return false;
        }
        if let Some((_, value)) = self.terms.iter().find(|(hole, _)| hole == id) {
            return value == term;
        }
        let open = txn.mvars.get_decl(id).is_some_and(|hole| {
            hole.kind != MetavarKind::SyntheticOpaque
                && !hole.instance_typed
                && (!term.has_fvar() || hole.lctx == txn.lctx)
        });
        if !open || !txn.mvars.assignment_permitted(id) {
            return false;
        }
        self.terms.push((id.clone(), term.clone()));
        true
    }

    fn compare_levels(&mut self, txn: &ElabTxn, level: &Level, actual: &Level) -> bool {
        let (mut level, mut actual) = (level, actual);
        loop {
            if !level.has_mvar() {
                return level == actual;
            }
            match (level.view(), actual.view()) {
                (LevelView::Succ(inner), LevelView::Succ(other)) => {
                    (level, actual) = (inner, other);
                }
                (LevelView::MVar(id), _) => {
                    if let Some(assigned) = txn.universes.get_assignment(id) {
                        level = assigned;
                        continue;
                    }
                    if let Some((_, value)) = self.levels.iter().find(|(hole, _)| hole == id) {
                        return value == actual;
                    }
                    // The unifier would assign a maximum in its normal form.
                    if !txn.universes.assignment_permitted(id) || !is_plain(actual) {
                        return false;
                    }
                    self.levels.push((id.clone(), actual.clone()));
                    return true;
                }
                _ => return false,
            }
        }
    }

    /// Whether the match leaves no hole open in the type of the pattern or of a hole it filled:
    /// the unifier could still learn such a hole from the types.
    fn settles(&self, txn: &ElabTxn, alpha: &Expr) -> bool {
        self.determines(txn, alpha)
            && self.terms.iter().all(|(id, _)| {
                txn.mvars
                    .get_decl(id)
                    .is_some_and(|hole| self.determines(txn, &hole.type_))
            })
    }

    fn determines(&self, txn: &ElabTxn, type_: &Expr) -> bool {
        let terms = !type_.has_expr_mvar()
            || match type_.node() {
                ExprNode::MVar { id } if !txn.mvars.is_assigned(id) => self.stands_for(id),
                _ => txn
                    .mvars
                    .collect_mvars(type_)
                    .iter()
                    .all(|id| txn.mvars.is_assigned(id) || self.stands_for(id)),
            };
        terms
            && (!type_.has_level_mvar()
                || super::super::level_mvars(type_).iter().all(|id| {
                    txn.universes.is_assigned(id) || self.levels.iter().any(|(hole, _)| hole == id)
                }))
    }

    fn stands_for(&self, id: &MVarId) -> bool {
        self.terms.iter().any(|(hole, _)| hole == id)
    }
}

/// The two sides of a sum as `isOffset?` reads them. A successor has no second one.
fn sum(term: &Expr) -> Option<(&Expr, Option<&Expr>)> {
    let mut term = term;
    while let ExprNode::MData { expr, .. } = term.node() {
        term = expr;
    }
    let ExprNode::App { f, a } = term.node() else {
        return None;
    };
    let (mut head, mut arity) = (f, 1);
    while let ExprNode::App { f: next, .. } = head.node() {
        (head, arity) = (next, arity + 1);
    }
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    let parts: &[&str] = match arity {
        1 => &["Nat", "succ"],
        2 => &["Nat", "add"],
        4 => &["Add", "add"],
        6 => &["HAdd", "hAdd"],
        _ => return None,
    };
    if !crate::is_spelled(name, parts) {
        return None;
    }
    match f.node() {
        ExprNode::App { a: first, .. } => Some((first, Some(a))),
        _ => Some((a, None)),
    }
}

/// Whether an application of `function` has no step of its own to take before its arguments are
/// compared: neither a redex, nor a recursor, a matcher or a quotient's eliminator, nor a hole
/// or a variable with a value.
fn keeps_its_arguments(txn: &ElabTxn, function: &Expr) -> bool {
    let mut head = function;
    while let ExprNode::App { f, .. } = head.node() {
        head = f;
    }
    match head.node() {
        ExprNode::Const { name, .. } => {
            !crate::source::matcher::journal::matcher_shaped(name)
                && !matches!(
                    txn.env.find(name),
                    None | Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                )
        }
        ExprNode::FVar { id } => txn.lctx.find(id).is_some_and(|local| local.value.is_none()),
        _ => false,
    }
}

/// A numeral or a parameter with an offset, which is its own normal form.
fn is_plain(mut level: &Level) -> bool {
    loop {
        match level.view() {
            LevelView::Zero | LevelView::Param(_) => return true,
            LevelView::Succ(inner) => level = inner,
            _ => return false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn constant(name: &str) -> Expr {
        Expr::const_(Name::from_components(name.split('.')), Vec::new())
    }

    fn apply(function: &Expr, arguments: &[&Expr]) -> Expr {
        arguments
            .iter()
            .fold(function.clone(), |f, a| Expr::app(f, Expr::clone(a)))
    }

    fn equality(level: Level) -> Expr {
        Expr::const_(Name::from_components(["Eq"]), vec![level])
    }

    /// `?a = ?b` over `?α : Sort ?u`: the pattern and its holes.
    fn equation(ctx: &mut Context) -> (Expr, [Expr; 3]) {
        let level = ctx.level().unwrap();
        let carrier = ctx.hole(Expr::sort(level.clone())).unwrap();
        let left = ctx.hole(carrier.clone()).unwrap();
        let right = ctx.hole(carrier.clone()).unwrap();
        let pattern = apply(&equality(level), &[&carrier, &left, &right]);
        (pattern, [carrier, left, right])
    }

    /// The direct match and the unifier's answer agree on what every hole stands for.
    #[test]
    fn a_match_by_shape_is_the_match_the_unifier_finds() {
        let mut ctx = outcome_tests::context();
        let nat = constant("Nat");
        let zero = constant("Nat.zero");
        let one = apply(&constant("Nat.succ"), &[&zero]);
        let term = apply(&equality(Level::one()), &[&nat, &one, &zero]);
        let proposition = Expr::sort(Level::zero());
        let (pattern, holes) = equation(&mut ctx);
        let mut unified = ctx.clone();
        assert!(ctx.match_same_shape(&pattern, &proposition, &term).unwrap());
        unified.constrain(&term, &pattern).unwrap();
        unified.flush(true).unwrap();
        for (hole, expected) in holes.iter().zip([&nat, &one, &zero]) {
            assert_eq!(&ctx.instantiate(hole).unwrap(), expected);
            assert_eq!(&unified.instantiate(hole).unwrap(), expected);
        }
        let matched = ctx.instantiate(&pattern).unwrap();
        assert_eq!(matched, term);
        assert_eq!(matched, unified.instantiate(&pattern).unwrap());
    }

    #[test]
    fn a_repeated_hole_stands_for_one_term() {
        let mut ctx = outcome_tests::context();
        let nat = constant("Nat");
        let zero = constant("Nat.zero");
        let one = apply(&constant("Nat.succ"), &[&zero]);
        let proposition = Expr::sort(Level::zero());
        let hole = ctx.hole(nat.clone()).unwrap();
        let pattern = apply(&equality(Level::one()), &[&nat, &hole, &hole]);
        let before = ctx.txn.mvars.clone();
        let unlike = apply(&equality(Level::one()), &[&nat, &one, &zero]);
        assert!(
            !ctx.match_same_shape(&pattern, &proposition, &unlike)
                .unwrap()
        );
        assert_eq!(ctx.txn.mvars, before);
        let alike = apply(&equality(Level::one()), &[&nat, &one, &one]);
        assert!(
            ctx.match_same_shape(&pattern, &proposition, &alike)
                .unwrap()
        );
        assert_eq!(ctx.instantiate(&hole).unwrap(), one);
    }

    /// Sums, products and a function over the natural numbers, one of which is `k`.
    fn arithmetic() -> Context {
        let mut ctx = outcome_tests::context();
        let nat = constant("Nat");
        let arrow = |to: Expr| {
            let name = Name::from_components(["n"]);
            Expr::forall_e(name, constant("Nat"), to, BinderInfo::Default)
        };
        let axiom = |name: &str, type_: Expr| {
            ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: fln_env::constants::ConstantVal {
                    name: Name::from_components(name.split('.')),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            })
        };
        for (name, type_) in [
            ("Nat.add", arrow(arrow(nat.clone()))),
            ("Nat.mul", arrow(arrow(nat.clone()))),
            ("f", arrow(nat.clone())),
            ("k", nat.clone()),
        ] {
            ctx.txn.env = ctx.txn.env.add_decl(axiom(name, type_)).unwrap();
        }
        ctx
    }

    fn successor(term: &Expr) -> Expr {
        apply(&constant("Nat.succ"), &[term])
    }

    fn add(left: &Expr, right: &Expr) -> Expr {
        apply(&constant("Nat.add"), &[left, right])
    }

    fn multiply(left: &Expr, right: &Expr) -> Expr {
        apply(&constant("Nat.mul"), &[left, right])
    }

    /// All that a numeral adds is split off at once, so what is left under one of several sums is
    /// not what the hole stands for.
    #[test]
    fn a_sum_with_more_to_split_off_is_left_to_the_unifier() {
        let mut ctx = arithmetic();
        let nat = constant("Nat");
        let (zero, k) = (constant("Nat.zero"), constant("k"));
        let hole = ctx.hole(nat.clone()).unwrap();
        let other = ctx.hole(nat.clone()).unwrap();
        let stands_for = |pattern: &Expr, term: &Expr| {
            let mut ctx = ctx.clone();
            let matched = ctx.match_same_shape(pattern, &nat, term).unwrap();
            matched.then(|| ctx.instantiate(&hole).unwrap())
        };
        let one = successor(&zero);
        // `k + 0 + 1`, `k + 1 + 1` and `0 + 1 + 1`, each against `?n + 1`, and `k + 1 + 0`.
        for rest in [add(&k, &zero), successor(&k), one.clone()] {
            assert_eq!(stands_for(&successor(&hole), &successor(&rest)), None);
            assert_eq!(stands_for(&add(&hole, &zero), &add(&rest, &zero)), None);
        }
        // With nothing more to split off the hole takes what is there.
        for rest in [&k, &zero] {
            let found = stands_for(&successor(&hole), &successor(rest));
            assert_eq!(found.as_ref(), Some(rest));
            let found = stands_for(&add(&hole, &zero), &add(rest, &zero));
            assert_eq!(found.as_ref(), Some(rest));
        }
        // Nor is there anything to split off as long as the second side can be anything …
        let sum = add(&successor(&k), &one);
        assert_eq!(stands_for(&add(&hole, &other), &sum), Some(successor(&k)));
        let sum = add(&successor(&k), &multiply(&k, &one));
        let open = add(&hole, &multiply(&k, &other));
        assert_eq!(stands_for(&open, &sum), Some(successor(&k)));
        // … which it cannot any more once its hole was met.
        let twice = |left: &Expr, right: &Expr| multiply(left, &add(right, left));
        assert_eq!(
            stands_for(&twice(&other, &hole), &twice(&one, &successor(&k))),
            None
        );
        assert_eq!(stands_for(&twice(&other, &hole), &twice(&one, &k)), Some(k));
    }

    /// What the holes stand for where the shapes agree is what the unifier finds. The terms are
    /// patterns with something in the place of their holes, and now and then anything.
    #[test]
    fn a_match_by_shape_over_random_sums_is_the_unifiers() {
        struct Sums<R> {
            random: R,
            holes: [Expr; 2],
        }
        impl<R: FnMut(usize) -> usize> Sums<R> {
            fn term(&mut self, depth: usize, holes: bool) -> Expr {
                let kinds = if depth == 0 { 4 } else { 11 };
                match (self.random)(kinds) {
                    0 => constant("Nat.zero"),
                    1 => constant("k"),
                    at @ (2 | 3) if holes => self.holes[at - 2].clone(),
                    2 => successor(&constant("Nat.zero")),
                    3 => constant("k"),
                    4..7 => successor(&self.term(depth - 1, holes)),
                    7 => apply(&constant("f"), &[&self.term(depth - 1, holes)]),
                    8 => multiply(&self.term(depth - 1, holes), &self.term(depth - 1, holes)),
                    _ => add(&self.term(depth - 1, holes), &self.term(depth - 1, holes)),
                }
            }
        }
        let mut ctx = arithmetic();
        let nat = constant("Nat");
        let mut sums = Sums {
            random: crate::journal_memo::testing::random(),
            holes: std::array::from_fn(|_| ctx.hole(nat.clone()).unwrap()),
        };
        let [mut by_shape, mut only_unified, mut read_otherwise] = [0; 3];
        for _ in 0..16_000 {
            let pattern = loop {
                let pattern = sums.term(3, true);
                if pattern.has_expr_mvar() && matches!(pattern.node(), ExprNode::App { .. }) {
                    break pattern;
                }
            };
            let values = [sums.term(2, false), sums.term(2, false)];
            let term = if (sums.random)(8) == 0 {
                sums.term(3, false)
            } else {
                let mut filled = ctx.clone();
                for (hole, value) in sums.holes.iter().zip(&values) {
                    let ExprNode::MVar { id } = hole.node() else {
                        unreachable!("a hole")
                    };
                    let why = AssignmentJustification::DirectDefEq;
                    filled
                        .txn
                        .assign_mvar(id.clone(), value.clone(), why)
                        .unwrap();
                }
                filled.instantiate(&pattern).unwrap()
            };
            let mut shaped = ctx.clone();
            let same_shape = shaped.match_same_shape(&pattern, &nat, &term).unwrap();
            let mut unified = ctx.clone();
            let is_unified = unified.match_by_unification(&pattern, &nat, &term, false);
            let is_unified = is_unified.unwrap_or(false);
            let stand_for = |ctx: &mut Context| {
                let holes = sums.holes.iter();
                let values = holes.map(|hole| ctx.instantiate(hole).unwrap());
                values.collect::<Vec<_>>()
            };
            let found = stand_for(&mut unified);
            if same_shape {
                assert!(is_unified, "{pattern:?} is not {term:?}");
                assert_eq!(stand_for(&mut shaped), found, "{pattern:?} in {term:?}");
                by_shape += 1;
            } else if is_unified {
                only_unified += 1;
                read_otherwise += usize::from(
                    (found.iter().zip(&values))
                        .any(|(found, value)| !found.has_expr_mvar() && found != value),
                );
            }
        }
        assert!(by_shape > 1000, "{by_shape} matches with holes");
        assert!(only_unified > 200, "{only_unified} left to the unifier");
        assert!(read_otherwise > 50, "{read_otherwise} with another reading");
    }

    /// Whatever needs a conversion, a type or a scope to be looked at is left to the unifier.
    #[test]
    fn what_needs_a_decision_is_left_to_the_unifier() {
        let mut ctx = outcome_tests::context();
        let nat = constant("Nat");
        let zero = constant("Nat.zero");
        let succ = constant("Nat.succ");
        let one = apply(&succ, &[&zero]);
        let hole = ctx.hole(nat.clone()).unwrap();
        let before = (ctx.txn.mvars.clone(), ctx.txn.universes.clone());
        let successor = apply(&succ, &[&hole]);

        // A numeral has the pattern's value, not its shape.
        let numeral = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(1)));
        assert!(!ctx.match_same_shape(&successor, &nat, &numeral).unwrap());
        // A hole by itself needs its type compared, and so does an open type of the pattern.
        assert!(!ctx.match_same_shape(&hole, &nat, &one).unwrap());
        let carrier = ctx.hole(Expr::sort(Level::one())).unwrap();
        assert!(!ctx.match_same_shape(&successor, &carrier, &one).unwrap());
        // A hole at the head of an application is a function to be found.
        let arrow = Expr::forall_e(
            Name::from_components(["n"]),
            nat.clone(),
            nat.clone(),
            BinderInfo::Default,
        );
        let function = ctx.hole(arrow.clone()).unwrap();
        let applied = apply(&function, &[&zero]);
        assert!(!ctx.match_same_shape(&applied, &nat, &one).unwrap());
        // A recursor may take a step before its arguments matter.
        let recursor = |major: &Expr| {
            let motive = Expr::lam(
                Name::from_components(["n"]),
                nat.clone(),
                nat.clone(),
                BinderInfo::Default,
            );
            let step = Expr::lam(
                Name::from_components(["n"]),
                nat.clone(),
                succ.clone(),
                BinderInfo::Default,
            );
            let rec = Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]);
            apply(&rec, &[&motive, &zero, &step, major])
        };
        assert!(
            !ctx.match_same_shape(&recursor(&hole), &nat, &recursor(&one))
                .unwrap()
        );
        // A function by itself has a type to be compared.
        let function = |body: &Expr| {
            Expr::lam(
                Name::from_components(["n"]),
                nat.clone(),
                apply(&succ, &[body]),
                BinderInfo::Default,
            )
        };
        assert!(
            !ctx.match_same_shape(&function(&hole), &arrow, &function(&one))
                .unwrap()
        );
        // A term under a binder of the occurrence cannot leave it.
        let equal = Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]);
        let equation = |body: &Expr| apply(&equal, &[&arrow, &function(body), &succ]);
        let proposition = Expr::sort(Level::zero());
        let bound = equation(&Expr::bvar(0).unwrap());
        assert!(
            !ctx.match_same_shape(&equation(&hole), &proposition, &bound)
                .unwrap()
        );
        for id in ctx.txn.mvars.collect_mvars(&successor) {
            assert!(!ctx.txn.mvars.is_assigned(&id));
        }
        assert_eq!(ctx.txn.universes, before.1);
        assert_eq!(ctx.txn.mvars.assignments(), before.0.assignments());
        // The same hole does take a closed term under a binder.
        assert!(
            ctx.match_same_shape(&equation(&hole), &proposition, &equation(&zero))
                .unwrap()
        );
        assert_eq!(ctx.instantiate(&hole).unwrap(), zero);
    }

    #[test]
    fn a_universe_hole_takes_only_a_plain_universe() {
        let mut ctx = outcome_tests::context();
        let u = Level::param(Name::from_components(["u"]));
        let v = Level::param(Name::from_components(["v"]));
        let hole = ctx.level().unwrap();
        let proposition = Expr::sort(Level::zero());
        let carrier = |level: &Level| Expr::sort(level.clone());
        let over = |level: &Level| {
            let above = Level::succ(level.clone()).unwrap();
            apply(
                &equality(Level::succ(above.clone()).unwrap()),
                &[&Expr::sort(above), &carrier(level), &carrier(level)],
            )
        };
        let maximum = Level::max(u.clone(), v).unwrap();
        assert!(
            !ctx.match_same_shape(&over(&hole), &proposition, &over(&maximum))
                .unwrap()
        );
        assert!(ctx.txn.universes.is_empty());
        assert!(
            ctx.match_same_shape(&over(&hole), &proposition, &over(&u))
                .unwrap()
        );
        assert_eq!(ctx.instantiate(&over(&hole)).unwrap(), over(&u));
    }
}
