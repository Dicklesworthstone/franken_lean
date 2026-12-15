//! Interruption must leave no fresh locals or speculative rewrite assignments.
use super::*;

fn context() -> Context {
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};
    let mut env = Environment::new();
    let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
    for declaration in crate::seed::source_seed_declarations() {
        let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
            panic!("seed nonanswer")
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("seed rejected")
        };
        env = match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) => {
                result.environment
            }
            Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
            other => panic!("seed publication {other:?}"),
        };
    }
    Context::new(&env, budget)
}
fn local(context: &mut Context, name: &str, type_: Expr) -> Expr {
    let name = Name::from_components([name]);
    let id = FVarId(name.clone());
    context
        .txn
        .lctx
        .add_param(id.clone(), name, type_, BinderInfo::Default);
    Expr::fvar(id)
}
fn arrow(domain: Expr, body: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), domain, body, BinderInfo::Default)
}

fn have_fixture() -> (Context, Expr, Expr, Expr, Expr) {
    let mut ctx = context();
    ctx.simp_reductions = Some(crate::source::reduce::SimpReductionConfig {
        zeta: false,
        ..Default::default()
    });
    let a = local(&mut ctx, "A", Expr::sort(Level::one()));
    let value = local(&mut ctx, "value", a.clone());
    let f = local(&mut ctx, "f", arrow(a.clone(), a.clone()));
    let g = local(&mut ctx, "g", arrow(a.clone(), a.clone()));
    let variable = Expr::bvar(0).unwrap();
    local(
        &mut ctx,
        "h",
        arrow(
            a.clone(),
            equality::equation(
                Level::one(),
                a.clone(),
                Expr::app(f.clone(), variable.clone()),
                Expr::app(g.clone(), variable),
            ),
        ),
    );
    (ctx, a, value, f, g)
}

#[test]
fn retained_haves_rewrite_their_bodies_with_kernel_checked_evidence() {
    let (initial, a, value, f, g) = have_fixture();
    let rule = SimpRule::Local(FVarId(Name::from_components(["h"])));
    let have =
        |value, body| Expr::let_e(Name::from_components(["h"]), a.clone(), value, body, true);
    let left = Expr::app(f, Expr::bvar(0).unwrap());
    let right = Expr::app(g, Expr::bvar(0).unwrap());
    for (target, expected) in [
        (
            have(value.clone(), left.clone()),
            have(value.clone(), right.clone()),
        ),
        (
            have(value.clone(), have(Expr::bvar(0).unwrap(), left.clone())),
            have(value, have(Expr::bvar(0).unwrap(), right.clone())),
        ),
        (
            Expr::lam(
                Name::anonymous(),
                a.clone(),
                have(Expr::bvar(0).unwrap(), left),
                BinderInfo::Default,
            ),
            Expr::lam(
                Name::anonymous(),
                a.clone(),
                have(Expr::bvar(0).unwrap(), right),
                BinderInfo::Default,
            ),
        ),
    ] {
        let mut ctx = initial.clone();
        let evidence = ctx.simp_binder_rule(&target, &rule, &[]).unwrap().unwrap();
        let (_, _, actual_left, actual_right) = equality_target(&evidence.type_).unwrap();
        assert_eq!(actual_left, target);
        assert_eq!(actual_right, expected);
        assert_eq!(ctx.txn.lctx, initial.txn.lctx);
        assert_eq!(ctx.simp_reductions, initial.simp_reductions);
        assert!(!evidence.value.has_expr_mvar());
        assert!(!evidence.value.has_loose_bvars());
        // This crosses the ordinary assignment/K1 barrier: the proof's actual
        // type, not just the advertised Typed.type_, must establish the endpoints.
        let hole = ctx.hole(evidence.type_.clone()).unwrap();
        let report = ctx
            .txn
            .unify(&hole, &evidence.value, UnificationBudget::new(ctx.kernel))
            .unwrap();
        assert!(report.kernel_checks >= 2);
    }
}

#[test]
fn retained_have_interruption_restores_context_and_matching_policy() {
    let (mut initial, a, value, f, _) = have_fixture();
    initial.hole(a.clone()).unwrap();
    let target = Expr::let_e(
        Name::from_components(["h"]),
        a,
        value,
        Expr::app(f, Expr::bvar(0).unwrap()),
        true,
    );
    let rule = SimpRule::Local(FVarId(Name::from_components(["h"])));
    let start = initial.txn.budget.heartbeats_consumed;
    let mut control = initial.clone();
    assert!(
        control
            .simp_binder_rule(&target, &rule, &[])
            .unwrap()
            .is_some()
    );
    let used = control.txn.budget.heartbeats_consumed - start;
    assert!(used > 1);
    for allowance in [0, used / 2, used - 1] {
        let mut limited = initial.clone();
        limited.txn.budget.max_heartbeats = start + allowance;
        let problem = limited
            .simp_binder_rule(&target, &rule, &[])
            .err()
            .expect("interrupted have rewrite must fail");
        assert!(
            !backtrack::recoverable(&problem),
            "{allowance}: {problem:?}"
        );
        limited.txn.budget = initial.txn.budget.clone();
        assert_eq!(limited.txn, initial.txn);
        assert_eq!(limited.simp_reductions, initial.simp_reductions);
        assert_eq!(
            limited.simp_active_reductions,
            initial.simp_active_reductions
        );
        assert_eq!(limited.next, initial.next);
        assert_eq!(limited.instance_goals, initial.instance_goals);
    }
}

#[test]
fn dependent_let_bodies_do_not_gain_theorem_rewriting() {
    let (mut ctx, a, _, f, _) = have_fixture();
    // The result type `(x : Carrier) → A` depends on the let-bound carrier.
    // The pin's simpLet leaves such a body to dsimp.
    let target = Expr::let_e(
        Name::from_components(["Carrier"]),
        Expr::sort(Level::one()),
        a.clone(),
        Expr::lam(
            Name::from_components(["x"]),
            Expr::bvar(0).unwrap(),
            Expr::app(f, Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        ),
        false,
    );
    let hole = ctx.hole(arrow(a.clone(), a)).unwrap();
    ctx.txn
        .unify(&hole, &target, UnificationBudget::new(ctx.kernel))
        .unwrap();
    let before = ctx.clone();
    let rule = SimpRule::Local(FVarId(Name::from_components(["h"])));
    assert!(ctx.simp_binder_rule(&target, &rule, &[]).unwrap().is_none());
    ctx.txn.budget = before.txn.budget.clone();
    assert_eq!(ctx.txn, before.txn);
    assert_eq!(ctx.simp_reductions, before.simp_reductions);
}

#[test]
fn every_lambda_rewrite_cutoff_restores_the_entire_transaction() {
    let mut original = context();
    let a = local(&mut original, "A", Expr::sort(Level::one()));
    let f = local(&mut original, "f", arrow(a.clone(), a.clone()));
    let g = local(&mut original, "g", arrow(a.clone(), a.clone()));
    let x = Expr::bvar(0).unwrap();
    let left = Expr::app(f, x.clone());
    let right = Expr::app(g, x);
    let statement = arrow(
        a.clone(),
        equality::equation(Level::one(), a.clone(), left.clone(), right),
    );
    local(&mut original, "h", statement);
    // An unrelated pending hole must survive every failed speculative visit.
    original.hole(a.clone()).unwrap();
    let target = Expr::lam(Name::from_components(["x"]), a, left, BinderInfo::Default);
    let rule = SimpRule::Local(FVarId(Name::from_components(["h"])));
    let start = original.txn.budget.heartbeats_consumed;
    let mut complete = original.clone();
    let proof = complete
        .simp_binder_rule(&target, &rule, &[])
        .unwrap()
        .unwrap();
    assert!(!proof.value.has_expr_mvar());
    assert!(!proof.value.has_loose_bvars());
    let used = complete.txn.budget.heartbeats_consumed - start;
    assert!(used > 0);
    for allowance in 0..used {
        let mut limited = original.clone();
        limited.txn.budget.max_heartbeats = start + allowance;
        let problem = limited
            .simp_binder_rule(&target, &rule, &[])
            .err()
            .expect("interrupted evidence is not a rewrite");
        assert!(
            !backtrack::recoverable(&problem),
            "{allowance}: {problem:?}"
        );
        assert!(
            limited.txn.budget.heartbeats_consumed >= start + allowance,
            "{allowance}: spent {}, {problem:?}",
            limited.txn.budget.heartbeats_consumed - start
        );
        limited.txn.budget = original.txn.budget.clone();
        assert_eq!(limited.txn, original.txn, "{allowance}");
        assert_eq!(limited.next, original.next);
        assert_eq!(limited.instance_goals, original.instance_goals);
        assert_eq!(limited.goal_tags, original.goal_tags);
        assert_eq!(limited.trace_local_names, original.trace_local_names);
        assert!(limited.equations.is_empty());
    }
}

#[test]
fn quantified_rewrites_and_leaf_closure_restore_every_interrupted_context() {
    let mut initial = context();
    let a = local(&mut initial, "A", Expr::sort(Level::one()));
    let f = local(&mut initial, "f", arrow(a.clone(), a.clone()));
    let g = local(&mut initial, "g", arrow(a.clone(), a.clone()));
    let p = local(
        &mut initial,
        "P",
        arrow(a.clone(), Expr::sort(Level::zero())),
    );
    let x = Expr::bvar(0).unwrap();
    let left = Expr::app(f, x.clone());
    local(
        &mut initial,
        "h",
        arrow(
            a.clone(),
            equality::equation(
                Level::one(),
                a.clone(),
                left.clone(),
                Expr::app(g, x.clone()),
            ),
        ),
    );
    let rewrite_target = arrow(a.clone(), Expr::app(p, left));
    let reflexive_target = arrow(
        a.clone(),
        equality::equation(Level::one(), a.clone(), x.clone(), x),
    );
    let true_target = arrow(
        a.clone(),
        Expr::const_(Name::from_components(["True"]), vec![]),
    );
    initial.hole(a).unwrap();
    for (target, rewriting) in [
        (rewrite_target, true),
        (reflexive_target, false),
        (true_target, false),
    ] {
        let mut original = initial.clone();
        let (_, goal) = original.proof_goal(target.clone()).unwrap();
        let run = |ctx: &mut Context| {
            if rewriting {
                ctx.simp_binder_rule(
                    &target,
                    &SimpRule::Local(FVarId(Name::from_components(["h"]))),
                    &[],
                )
                .map(|result| result.map(|term| term.value))
            } else {
                ctx.simp_quantified_reflexivity(&goal, target.clone())
            }
        };
        let start = original.txn.budget.heartbeats_consumed;
        let mut complete = original.clone();
        let proof = run(&mut complete).unwrap().unwrap();
        assert!(!proof.has_expr_mvar());
        assert!(!proof.has_level_mvar());
        assert!(!proof.has_loose_bvars());
        assert_eq!(complete.txn.lctx, original.txn.lctx);
        let used = complete.txn.budget.heartbeats_consumed - start;
        for allowance in 0..used {
            let mut limited = original.clone();
            limited.txn.budget.max_heartbeats = start + allowance;
            let problem = run(&mut limited).expect_err("not completed evidence");
            assert!(
                !backtrack::recoverable(&problem),
                "{allowance}: {problem:?}"
            );
            assert!(limited.txn.budget.heartbeats_consumed >= start + allowance);
            limited.txn.budget = original.txn.budget.clone();
            assert_eq!(limited.txn, original.txn, "{allowance}");
            assert_eq!(limited.next, original.next);
            assert_eq!(limited.instance_goals, original.instance_goals);
            assert_eq!(limited.goal_tags, original.goal_tags);
            assert_eq!(limited.trace_local_names, original.trace_local_names);
            assert!(limited.equations.is_empty());
        }
    }
}

#[test]
fn binder_body_rewrite_keeps_admitted_rule_pattern_intact_under_selected_unfolds() {
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    let mut ctx = context();
    let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
    let def_name = Name::from_components(["wrapId"]);
    let wrap_decl = fln_kernel::Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: def_name.clone(),
            level_params: Vec::new(),
            type_: arrow(nat.clone(), nat.clone()),
        },
        value: Expr::lam(
            Name::from_components(["x"]),
            nat.clone(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![def_name.clone()],
    });
    let Outcome::Complete(admitted) = admit(&ctx.txn.env, wrap_decl, ctx.kernel) else {
        panic!("wrapId admission")
    };
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("wrapId council")
    };
    let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(published))) =
        checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        )
    else {
        panic!("wrapId publish")
    };
    ctx.txn.env = published.environment;
    let wrap = Expr::const_(def_name.clone(), vec![]);
    let g = local(&mut ctx, "g", arrow(nat.clone(), nat.clone()));
    let x = Expr::bvar(0).unwrap();
    // Rule `h : ∀ x : Nat, wrapId x = g x`. Even when `wrapId` is in `premises`
    // as a selected definition to unfold, `simp_binder_body_rewrite` must NOT
    // unfold `wrapId` inside `h`'s statement (which would turn `wrapId x` into
    // `x` and fail to match `fun y => wrapId y`!).
    local(
        &mut ctx,
        "h",
        arrow(
            nat.clone(),
            equality::equation(
                Level::one(),
                nat.clone(),
                Expr::app(wrap.clone(), x.clone()),
                Expr::app(g.clone(), x.clone()),
            ),
        ),
    );
    let target = Expr::lam(
        Name::from_components(["y"]),
        nat.clone(),
        Expr::app(wrap, x.clone()),
        BinderInfo::Default,
    );
    let expected = Expr::lam(
        Name::from_components(["y"]),
        nat,
        Expr::app(g, x),
        BinderInfo::Default,
    );
    let unfold_syntax = Syntax::Ident {
        info: fln_syntax::source::SourceInfo::None,
        raw_val: fln_syntax::source::ByteSpan::default().into(),
        val: def_name.clone(),
        preresolved: Vec::new(),
    };
    let premises = [SimpRule::Explicit(RewriteRule {
        syntax: &unfold_syntax,
        reverse: false,
        post: true,
        global: Some(def_name),
        occs: RewriteOccs::All,
        preelaborated: None,
    })];
    let evidence = ctx
        .simp_binder_rule(
            &target,
            &SimpRule::Local(FVarId(Name::from_components(["h"]))),
            &premises,
        )
        .unwrap()
        .expect("rule h must match wrapId y beneath the lambda without unfolding h's lhs");
    let (_, _, lhs, rhs) = equality_target(&evidence.type_).unwrap();
    assert_eq!(lhs, target);
    assert_eq!(rhs, expected);
    assert!(!evidence.value.has_expr_mvar());
    assert!(!evidence.value.has_loose_bvars());
    assert!(matches!(
        ctx.txn.env.find(&Name::from_components(["wrapId"])),
        Some(ConstantInfo::Defn(_))
    ));
}
