//! Inference may retry conversion, never suppress a cycle or broaden selection.
use super::*;
use fln_env::constants::ConstantInfo;

fn context() -> Context {
    let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
    let type_ = Expr::sort(Level::one());
    let identity = DefinitionVal {
        base: ConstantVal {
            name: Name::from_components(["Identity"]),
            level_params: Vec::new(),
            type_: Expr::forall_e(
                Name::anonymous(),
                type_.clone(),
                type_.clone(),
                BinderInfo::Default,
            ),
        },
        value: Expr::lam(
            Name::anonymous(),
            type_,
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: Vec::new(),
    };
    let environment = environment.add_decl(ConstantInfo::Defn(identity)).unwrap();
    Context::new(&environment, Budget::DEFAULT)
}
fn unknown(context: &mut Context) -> Expr {
    context.hole(Expr::sort(Level::one())).unwrap()
}
fn identity(value: Expr) -> Expr {
    Expr::app(
        Expr::const_(Name::from_components(["Identity"]), Vec::new()),
        value,
    )
}

/// `max 1 ?u = ?v + 1`, the sort of `{a // p a}` where `Option` wants a `Type`, and its universes.
fn stuck_sorts(context: &mut Context) -> (Expr, Expr, Level, Level) {
    let (u, v) = (context.level().unwrap(), context.level().unwrap());
    let left = Expr::sort(Level::max(Level::one(), u.clone()).unwrap());
    let right = Expr::sort(v.clone().succ().unwrap());
    (left, right, u, v)
}

#[test]
fn one_term_on_both_sides_is_no_equation_and_lets_the_others_be_solved() {
    let mut context = context();
    let first = unknown(&mut context);
    let second = unknown(&mut context);
    context.constrain(&first, &first).unwrap();
    assert!(context.equations.is_empty());
    let known = SourceEquation::inference(second.clone(), nat_const());
    context.equations.push(known);
    context.constrain(&first, &first).unwrap();
    assert!(context.equations.is_empty());
    assert_eq!(context.instantiate(&first).unwrap(), first);
    assert_eq!(context.instantiate(&second).unwrap(), nat_const());
}

#[test]
fn an_equation_of_sorts_waits_for_one_of_its_universes() {
    let mut context = context();
    let (left, right, u, v) = stuck_sorts(&mut context);
    context.constrain(&left, &right).unwrap();
    assert_eq!(context.equations.len(), 1);
    assert!(context.equations[0].waits);
    // Others are solved beside it, and nobody looks at it again.
    let hole = unknown(&mut context);
    context.constrain(&hole, &nat_const()).unwrap();
    assert_eq!(context.instantiate(&hole).unwrap(), nat_const());
    assert_eq!(context.equations.len(), 1);
    assert!(context.equations[0].waits);
    assert_eq!(context.waiting_equations(false).unwrap(), 1);
    // One of its universes decides it.
    let two = Level::one().succ().unwrap();
    context.constrain(&Expr::sort(u), &Expr::sort(two)).unwrap();
    assert!(context.equations.is_empty());
    let v = context.instantiate(&Expr::sort(v)).unwrap();
    assert_eq!(v, Expr::sort(Level::one()));
}

#[test]
fn nothing_waits_where_it_could_be_decided_otherwise() {
    let waiting = || {
        let mut context = context();
        let (left, right, ..) = stuck_sorts(&mut context);
        context.constrain(&left, &right).unwrap();
        assert!(context.equations[0].waits);
        context
    };
    // The last attempt may approximate.
    let mut last = waiting();
    assert_eq!(last.waiting_equations(true).unwrap(), 0);
    assert!(!last.equations[0].waits);
    // Its universes can be assigned again once the scope is left that closed them.
    let mut closed = waiting();
    closed.txn.universes.restrict_assignments_to_new();
    assert_eq!(closed.waiting_equations(false).unwrap(), 0);
    // The equations of a selection are one question.
    let mut selecting = waiting();
    let hole = unknown(&mut selecting);
    let selection = SourceEquation::selection(hole, nat_const());
    selecting.equations.push(selection);
    assert_eq!(selecting.waiting_equations(false).unwrap(), 0);
}

#[test]
fn proof_conversion_can_borrow_only_the_exact_postponed_tactic_goal() {
    let mut context = context();
    let mut local = |label: &str, ty: Expr| {
        let id = FVarId(Name::from_components([label]));
        context
            .txn
            .lctx
            .add_param(id.clone(), id.0.clone(), ty, BinderInfo::Default);
        Expr::fvar(id)
    };
    let p = local("P", Expr::sort(Level::zero()));
    let h = local("h", p.clone());
    let f = local(
        "f",
        Expr::forall_e(Name::anonymous(), p.clone(), p.clone(), BinderInfo::Default),
    );
    context.postponed_tactic_base_lctx = Some(context.txn.lctx.len());
    // Compare the same equation with the goal queued and after its owner
    // leaves. A second tactic for the same proposition remains throughout.
    context
        .defer_postponed_tactic(&Syntax::Missing, p.clone())
        .unwrap();
    let proof = context.defer_postponed_tactic(&Syntax::Missing, p).unwrap();
    let equation = (Expr::app(f, proof.value), h);
    let budget = UnificationBudget::new(context.kernel);
    for pair in [equation.clone(), (equation.1, equation.0)] {
        let mut trial = context.clone();
        let pairs = std::slice::from_ref(&pair);
        let report = trial.unify_pending(pairs, budget).unwrap().unwrap();
        assert!(report.kernel_checks > 0);
        assert!(trial.proof_types_match_default(&pair.0, &pair.1).unwrap());
        assert_eq!(trial.postponed_tactics.len(), 2);
        assert!(trial.txn.mvars.assignments().is_empty());
        trial.postponed_tactics.pop().unwrap();
        assert!(trial.unify_pending(pairs, budget).unwrap().is_err());
        assert!(!trial.proof_types_match_default(&pair.0, &pair.1).unwrap());
        assert!(trial.txn.mvars.assignments().is_empty());
    }
}

#[test]
fn reducible_self_occurrences_are_conversion_not_recursive_assignments() {
    let mut context = context();
    let hole = unknown(&mut context);
    let before = context.txn.budget.heartbeats_consumed;
    context
        .unify_source_batch(&[(hole.clone(), identity(hole.clone()))], true)
        .unwrap();
    assert!(context.txn.mvars.assignments().is_empty());
    assert_eq!(context.instantiate(&hole).unwrap(), hole);
    assert!(context.txn.budget.heartbeats_consumed > before);
}

#[test]
fn failed_first_attempt_rolls_back_before_replaying_the_entire_batch() {
    let mut context = context();
    let first = unknown(&mut context);
    let second = unknown(&mut context);
    let pairs = [
        (first.clone(), nat_const()),
        (second.clone(), identity(second.clone())),
    ];
    assert!(matches!(
        context.unify_source_batch(&pairs, false),
        Err(UnificationError::Metavariable(
            MetavarError::OccursCheckFailed { .. }
        ))
    ));
    assert!(context.txn.mvars.assignments().is_empty());
    let spent = context.txn.budget.heartbeats_consumed;
    context.unify_source_batch(&pairs, true).unwrap();
    assert_eq!(context.instantiate(&first).unwrap(), nat_const());
    assert_eq!(context.instantiate(&second).unwrap(), second);
    assert_eq!(context.txn.mvars.assignments().len(), 1);
    assert!(context.txn.budget.heartbeats_consumed > spent);
}

#[test]
fn genuine_infinite_types_still_fail_atomically_and_fresh_equations_recover() {
    let mut context = context();
    let first = unknown(&mut context);
    let second = unknown(&mut context);
    let cycle = identity(Expr::forall_e(
        Name::anonymous(),
        nat_const(),
        second.clone(),
        BinderInfo::Default,
    ));
    assert!(matches!(
        context.unify_source_batch(
            &[(first.clone(), nat_const()), (second.clone(), cycle)],
            true
        ),
        Err(UnificationError::Metavariable(
            MetavarError::OccursCheckFailed { .. }
        ))
    ));
    assert!(context.txn.mvars.assignments().is_empty());
    context
        .unify_source_batch(
            &[(first.clone(), nat_const()), (second.clone(), nat_const())],
            true,
        )
        .unwrap();
    assert_eq!(context.instantiate(&first).unwrap(), nat_const());
    assert_eq!(context.instantiate(&second).unwrap(), nat_const());
}

#[test]
fn successful_narrow_assignments_keep_alias_syntax_for_later_instance_selection() {
    let mut context = context();
    let hole = unknown(&mut context);
    let named = identity(nat_const());
    context
        .unify_source_batch(&[(hole.clone(), named.clone())], true)
        .unwrap();
    assert_eq!(context.instantiate(&hole).unwrap(), named);
}

#[test]
fn resource_exhaustion_does_not_become_a_conversion_retry_or_assignment() {
    let mut context = context();
    let hole = unknown(&mut context);
    context.txn.budget.max_heartbeats = context.txn.budget.heartbeats_consumed + 1;
    assert!(matches!(
        context.unify_source_batch(&[(hole.clone(), identity(hole))], true),
        Err(UnificationError::HeartbeatLimit)
    ));
    assert!(context.txn.mvars.assignments().is_empty());
}
