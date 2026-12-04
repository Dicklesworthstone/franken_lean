//! Reducer invariants independent of parser elision and source pretty-printing.
use super::*;

fn context() -> Context {
    let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
    let env = crate::seed::bootstrap_nat_environment(budget).unwrap();
    Context::new(&env, budget)
}
fn context_with_nat_recursor() -> Context {
    use fln_core::outcome::Outcome;
    use fln_env::environment::{DeclarationBudget, Environment};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
    let env = Environment::new();
    let Outcome::Complete(admitted) =
        admit(&env, crate::seed::nat_inductive_seed_declaration(), budget)
    else {
        panic!("Nat recursor fixture admission did not complete");
    };
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("Nat recursor fixture was rejected");
    };
    let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
        DeclarationBudget::default(),
        CollisionBudget::default(),
        None,
    ) else {
        panic!("Nat recursor fixture publication did not complete");
    };
    Context::new(&publication.environment, budget)
}
fn local(context: &mut Context, text: &str, type_: Expr) -> Expr {
    let name = Name::from_components([text]);
    let id = FVarId(name.clone());
    context
        .txn
        .lctx
        .add_param(id.clone(), name, type_, BinderInfo::Default);
    Expr::fvar(id)
}
fn lambda(type_: Expr, body: Expr) -> Expr {
    Expr::lam(
        Name::from_components(["x"]),
        type_,
        body,
        BinderInfo::Default,
    )
}

#[test]
fn beta_configuration_preserves_redexes_and_restores_the_callers_policy() {
    let mut ctx = context();
    let x = local(&mut ctx, "n", nat_const());
    let redex = Expr::app(lambda(nat_const(), Expr::bvar(0).unwrap()), x.clone());
    let mut disabled = DsimpSet::default();
    disabled.reductions.beta = false;
    assert_eq!(ctx.dsimp_expression(&redex, &disabled).unwrap(), redex);
    assert_eq!(ctx.simp_reductions, None);
    assert_eq!(
        ctx.dsimp_expression(&redex, &DsimpSet::default()).unwrap(),
        x
    );
}

#[test]
fn zeta_disabled_still_simplifies_a_retained_lets_value_and_scoped_body() {
    let mut ctx = context();
    let x = local(&mut ctx, "n", nat_const());
    let identity = lambda(nat_const(), Expr::bvar(0).unwrap());
    let name = Name::from_components(["retained"]);
    let expression = Expr::let_e(
        name.clone(),
        nat_const(),
        Expr::app(identity.clone(), x.clone()),
        Expr::app(identity, Expr::bvar(0).unwrap()),
        false,
    );
    let expected = Expr::let_e(name, nat_const(), x.clone(), Expr::bvar(0).unwrap(), false);
    let saved = ctx.txn.lctx.clone();
    let mut disabled = DsimpSet::default();
    disabled.reductions.zeta = false;
    let result = ctx.dsimp_expression(&expression, &disabled).unwrap();
    assert_eq!(result, expected);
    assert!(!result.has_loose_bvars());
    assert_eq!(ctx.txn.lctx, saved);
    assert_eq!(
        ctx.dsimp_expression(&expression, &DsimpSet::default())
            .unwrap(),
        x
    );
}

#[test]
fn zeta_unused_is_independent_of_used_let_substitution() {
    let mut ctx = context();
    let x = local(&mut ctx, "n", nat_const());
    let expression = Expr::let_e(
        Name::from_components(["unused"]),
        nat_const(),
        x.clone(),
        x.clone(),
        true,
    );
    let mut disabled = DsimpSet::default();
    disabled.reductions.zeta = false;
    disabled.reductions.zeta_unused = false;
    assert_eq!(
        ctx.dsimp_expression(&expression, &disabled).unwrap(),
        expression
    );
    disabled.reductions.zeta_unused = true;
    assert_eq!(ctx.dsimp_expression(&expression, &disabled).unwrap(), x);
}

#[test]
fn iota_configuration_keeps_a_constructor_recursor_application() {
    let mut ctx = context_with_nat_recursor();
    let x = local(&mut ctx, "n", nat_const());
    let recursor = app(
        Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]),
        [
            lambda(nat_const(), nat_const()),
            x.clone(),
            lambda(nat_const(), lambda(nat_const(), Expr::bvar(0).unwrap())),
            Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new()),
        ],
    );
    let mut disabled = DsimpSet::default();
    disabled.reductions.iota = false;
    assert_eq!(
        ctx.dsimp_expression(&recursor, &disabled).unwrap(),
        recursor
    );
    assert_eq!(
        ctx.dsimp_expression(&recursor, &DsimpSet::default())
            .unwrap(),
        x
    );
}

#[test]
fn simp_matching_honors_reduction_flags_without_restricting_ordinary_inference() {
    let mut ctx = context();
    let x = local(&mut ctx, "n", nat_const());
    let redex = Expr::app(lambda(nat_const(), Expr::bvar(0).unwrap()), x.clone());
    let mut config = crate::source::reduce::SimpReductionConfig {
        beta: false,
        ..Default::default()
    };
    ctx.simp_reductions = Some(config);
    assert_eq!(ctx.simp_beta_zeta(&redex).unwrap(), redex);
    assert!(!ctx.proof_types_match(&redex, &x).unwrap());
    // Type inference and elaboration remain outside withSimpMetaConfig.
    assert_eq!(ctx.whnf(&redex).unwrap(), x);
    ctx.simp_reductions = None;
    assert!(ctx.proof_types_match(&redex, &x).unwrap());

    config.beta = true;
    config.zeta = false;
    ctx.simp_reductions = Some(config);
    let user_let = Expr::let_e(
        Name::from_components(["retained"]),
        nat_const(),
        x.clone(),
        Expr::bvar(0).unwrap(),
        false,
    );
    assert!(!ctx.proof_types_match(&user_let, &x).unwrap());
    let ascription = Expr::let_e(
        Name::anonymous(),
        nat_const(),
        x.clone(),
        Expr::bvar(0).unwrap(),
        false,
    );
    assert!(ctx.proof_types_match(&ascription, &x).unwrap());
}

#[test]
fn iota_does_not_enable_beta_for_a_new_application_in_the_selected_minor() {
    let mut ctx = context_with_nat_recursor();
    let x = local(&mut ctx, "n", nat_const());
    let application = Expr::app(lambda(nat_const(), Expr::bvar(0).unwrap()), x.clone());
    let motive = lambda(nat_const(), nat_const());
    let successor = lambda(nat_const(), lambda(nat_const(), Expr::bvar(0).unwrap()));
    let recursor = app(
        Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]),
        [
            motive.clone(),
            application.clone(),
            successor.clone(),
            Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new()),
        ],
    );
    let config = crate::source::reduce::SimpReductionConfig {
        beta: false,
        ..Default::default()
    };
    ctx.simp_reductions = Some(config);
    // The pin's reduceRec applies the admitted rule with mkAppRange. With
    // beta disabled, both the rule lambda and its minor's redex remain intact.
    let reduced = ctx.simp_beta_zeta(&recursor).unwrap();
    let mut head = &reduced;
    let mut reversed_arguments = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        reversed_arguments.push(a.clone());
        head = f;
    }
    assert_eq!(reversed_arguments, vec![successor, application, motive]);
    for _ in 0..3 {
        let ExprNode::Lam { body, .. } = head.node() else {
            panic!("iota must retain the rule lambda when beta is disabled");
        };
        head = body;
    }
    // Nat.rec's zero rule is `fun motive zero succ => zero`.
    assert_eq!(head, &Expr::bvar(1).unwrap());
    ctx.simp_reductions = None;
    assert_eq!(ctx.simp_beta_zeta(&recursor).unwrap(), x);
}

#[test]
fn unused_let_reduction_waits_for_the_outer_binder_scope() {
    let mut ctx = context();
    let raw = Expr::let_e(
        Name::from_components(["unused"]),
        nat_const(),
        Expr::bvar(0).unwrap(),
        Expr::bvar(1).unwrap(),
        true,
    );
    let config = crate::source::reduce::SimpReductionConfig {
        zeta: false,
        ..Default::default()
    };
    ctx.simp_reductions = Some(config);
    // The pin's raw reduceStep only drops a let whose body has no loose variables.
    assert_eq!(ctx.simp_beta_zeta(&raw).unwrap(), raw);
    let expression = lambda(nat_const(), raw);
    let expected = lambda(nat_const(), Expr::bvar(0).unwrap());
    assert_eq!(ctx.simp_normalize(&expression).unwrap(), Some(expected));
}

#[test]
fn beta_zeta_revisits_exposed_redexes() {
    let mut ctx = context();
    let x = local(&mut ctx, "n", nat_const());
    let identity = lambda(nat_const(), Expr::bvar(0).unwrap());
    let body = Expr::app(identity.clone(), Expr::bvar(0).unwrap());
    let redex = Expr::let_e(Name::anonymous(), nat_const(), x.clone(), body, false);
    assert_ne!(redex, x);
    assert_eq!(
        ctx.dsimp_expression(&redex, &DsimpSet::default()).unwrap(),
        x
    );
}

#[test]
fn dependent_binders_keep_original_names_and_no_fresh_locals_escape() {
    let mut ctx = context();
    let type_ = Expr::sort(Level::one());
    let body = Expr::app(
        lambda(type_.clone(), Expr::bvar(0).unwrap()),
        Expr::bvar(0).unwrap(),
    );
    let expression = lambda(type_.clone(), body);
    let expected = lambda(type_, Expr::bvar(0).unwrap());
    let lctx = ctx.txn.lctx.clone();
    let result = ctx
        .dsimp_expression(&expression, &DsimpSet::default())
        .unwrap();
    assert_eq!(result, expected);
    assert!(!result.has_fvar());
    assert!(!result.has_loose_bvars());
    assert_eq!(ctx.txn.lctx, lctx);
}

#[test]
fn proofs_are_not_beta_reduced_even_inside_data_expressions() {
    let mut ctx = context();
    let p = local(&mut ctx, "P", Expr::sort(Level::zero()));
    let h = local(&mut ctx, "h", p.clone());
    let redex = Expr::app(lambda(p.clone(), Expr::bvar(0).unwrap()), h);
    let f = local(
        &mut ctx,
        "f",
        Expr::forall_e(Name::anonymous(), p, nat_const(), BinderInfo::Default),
    );
    let expression = Expr::app(f, redex);
    assert_eq!(
        ctx.dsimp_expression(&expression, &DsimpSet::default())
            .unwrap(),
        expression
    );
}

#[test]
fn local_unfolding_is_selected_by_identity_not_name() {
    let mut ctx = context();
    let old = FVarId(Name::from_components(["old"]));
    let new = FVarId(Name::from_components(["new"]));
    let name = Name::from_components(["value"]);
    let value = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(3)));
    ctx.txn
        .lctx
        .add_let(old.clone(), name.clone(), nat_const(), value.clone());
    ctx.txn
        .lctx
        .add_let(new.clone(), name, nat_const(), Expr::fvar(old.clone()));
    let mut rules = DsimpSet::default();
    rules
        .definitions
        .push(Selection::Local(old.clone(), value.clone()));
    assert_eq!(
        ctx.dsimp_expression(&Expr::fvar(old), &rules).unwrap(),
        value
    );
    assert_eq!(
        ctx.dsimp_expression(&Expr::fvar(new.clone()), &rules)
            .unwrap(),
        Expr::fvar(new)
    );
}

#[test]
fn shared_data_dags_retain_shared_results() {
    let mut ctx = context();
    let nat = nat_const();
    let f_type = Expr::forall_e(
        Name::anonymous(),
        nat.clone(),
        Expr::forall_e(
            Name::anonymous(),
            nat.clone(),
            nat.clone(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let f = local(&mut ctx, "f", f_type);
    let n = local(&mut ctx, "n", nat.clone());
    let mut expr = Expr::app(lambda(nat, Expr::bvar(0).unwrap()), n);
    for _ in 0..16 {
        expr = app(f.clone(), [expr.clone(), expr]);
    }
    let mut result = ctx.dsimp_expression(&expr, &DsimpSet::default()).unwrap();
    for _ in 0..16 {
        let ExprNode::App { f, a: right } = result.node() else {
            panic!("binary data application");
        };
        let ExprNode::App { a: left, .. } = f.node() else {
            panic!("left argument");
        };
        assert_eq!(left.allocation_identity(), right.allocation_identity());
        result = left.clone();
    }
}

#[test]
fn every_binder_interruption_restores_state_but_charges_work() {
    let mut original = context();
    let type_ = Expr::sort(Level::one());
    let inner = Expr::app(
        lambda(type_.clone(), Expr::bvar(0).unwrap()),
        Expr::bvar(0).unwrap(),
    );
    let expression = lambda(type_, inner);
    original.hole(nat_const()).unwrap();
    let start = original.txn.budget.heartbeats_consumed;
    let mut complete = original.clone();
    complete
        .dsimp_expression(&expression, &DsimpSet::default())
        .unwrap();
    let used = complete.txn.budget.heartbeats_consumed - start;
    assert!(used > 0);
    for allowance in 0..used {
        let mut limited = original.clone();
        limited.txn.budget.max_heartbeats = start + allowance;
        let problem = limited
            .dsimp_expression(&expression, &DsimpSet::default())
            .unwrap_err();
        assert!(
            !backtrack::recoverable(&problem),
            "{allowance}: {problem:?}"
        );
        assert!(limited.txn.budget.heartbeats_consumed >= start + allowance);
        limited.txn.budget = original.txn.budget.clone();
        assert_eq!(limited.txn, original.txn, "{allowance}");
        assert_eq!(limited.next, original.next, "{allowance}");
    }
}

#[path = "invariant_tests.rs"]
mod invariants;
