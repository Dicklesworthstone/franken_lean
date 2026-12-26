//! Executable tests of the native solver, not a mock unification model.
#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_elab::constraint::ConstraintKind;
use fln_elab::constraint::unify::{
    UnificationBudget, UnificationDeferred, UnificationError, UnificationTransparency,
};
use fln_elab::mvar::{MetavarError, MetavarKind};
use fln_elab::seed::bootstrap_nat_environment;
use fln_elab::txn::ElabTxn;
use fln_kernel::verdict::{Budget, Verdict};
use std::cell::Cell;

fn name(text: &str) -> Name {
    Name::from_components([text])
}
fn nat() -> Expr {
    Expr::const_(name("Nat"), Vec::new())
}
fn numeral(n: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(n)))
}
fn bvar(n: u32) -> Expr {
    Expr::bvar(n).unwrap()
}
fn pi(domain: Expr, body: Expr) -> Expr {
    Expr::forall_e(name("x"), domain, body, BinderInfo::Default)
}
fn identity() -> Expr {
    Expr::lam(name("x"), nat(), bvar(0), BinderInfo::Default)
}
fn budget() -> UnificationBudget {
    UnificationBudget::new(Budget::for_stack_bytes(1024 * 1024))
}
fn transaction() -> ElabTxn {
    ElabTxn::new(
        bootstrap_nat_environment(budget().kernel).unwrap(),
        KVMap::new(),
        17,
    )
}
fn goal(txn: &mut ElabTxn, text: &str, type_: Expr, kind: MetavarKind, depth: u32) -> MVarId {
    let id = MVarId(name(text));
    txn.mvars.declare(
        id.clone(),
        id.0.clone(),
        type_,
        txn.lctx.clone(),
        kind,
        depth,
        None,
    );
    id
}
fn natural(txn: &mut ElabTxn, text: &str, type_: Expr) -> MVarId {
    goal(txn, text, type_, MetavarKind::Natural, 0)
}
fn local(txn: &mut ElabTxn, text: &str, type_: Expr) -> Expr {
    let id = FVarId(name(text));
    txn.lctx
        .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
    Expr::fvar(id)
}
fn assert_semantics_unchanged(actual: &ElabTxn, before: &ElabTxn) {
    assert_eq!(actual.mvars, before.mvars);
    assert_eq!(actual.universes, before.universes);
    assert_eq!(actual.constraints, before.constraints);
    assert_eq!(actual.lctx, before.lctx);
    assert_eq!(actual.env, before.env);
    assert_eq!(actual.options, before.options);
    assert_eq!(actual.seed, before.seed);
}

#[test]
fn ground_assignment_is_checked_without_publishing_a_declaration() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    let env = txn.env.clone();
    let report = txn
        .unify(&Expr::mvar(id.clone()), &numeral(37), budget())
        .unwrap();
    assert_eq!(report.expression_assignments, vec![id.clone()]);
    assert_eq!(report.kernel_checks, 1);
    assert_eq!(txn.mvars.get_assigned_expr(&id), Some(&numeral(37)));
    assert_eq!(txn.env, env);
}

#[test]
fn wrong_typed_assignment_is_vetoed_by_the_real_kernel() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    let before = txn.clone();
    let error = txn
        .unify(
            &Expr::mvar(id.clone()),
            &Expr::sort(Level::zero()),
            budget(),
        )
        .unwrap_err();
    match error {
        UnificationError::AssignmentCheck { id: found, outcome } => {
            assert_eq!(found, id);
            assert!(matches!(
                *outcome,
                Outcome::Complete(Verdict::Rejected { .. })
            ));
        }
        other => panic!("expected a real K1 rejection, got {other:?}"),
    }
    assert_semantics_unchanged(&txn, &before);
    assert!(txn.budget.heartbeats_consumed > before.budget.heartbeats_consumed);
}

#[test]
fn a_distinct_local_pattern_synthesizes_a_lambda() {
    let mut txn = transaction();
    let f = natural(&mut txn, "f", pi(nat(), nat()));
    let x = local(&mut txn, "argument", nat());
    let report = txn
        .unify(&Expr::app(Expr::mvar(f.clone()), x.clone()), &x, budget())
        .unwrap();
    assert_eq!(report.kernel_checks, 1);
    let assignment = txn.mvars.get_assigned_expr(&f).unwrap();
    let ExprNode::Lam {
        body, binder_type, ..
    } = assignment.node()
    else {
        panic!("expected lambda");
    };
    assert_eq!(body, &bvar(0));
    assert_eq!(binder_type, &nat());
    assert!(!assignment.has_fvar());
}

#[test]
fn dependent_pattern_rebinds_later_domains_capture_avoidantly() {
    let mut txn = transaction();
    let f = natural(
        &mut txn,
        "dependent",
        pi(Expr::sort(Level::one()), pi(bvar(0), bvar(1))),
    );
    let a = local(&mut txn, "A", Expr::sort(Level::one()));
    let x = local(&mut txn, "x", a.clone());
    let lhs = Expr::app(Expr::app(Expr::mvar(f.clone()), a), x.clone());
    let report = txn.unify(&lhs, &x, budget()).unwrap();
    assert_eq!(report.kernel_checks, 1);
    let assignment = txn.mvars.get_assigned_expr(&f).unwrap();
    let ExprNode::Lam { body, .. } = assignment.node() else {
        panic!("expected outer lambda");
    };
    let ExprNode::Lam {
        binder_type, body, ..
    } = body.node()
    else {
        panic!("expected inner lambda");
    };
    assert_eq!(binder_type, &bvar(0));
    assert_eq!(body, &bvar(0));
    assert!(!assignment.has_fvar());
}

#[test]
fn lambda_comparison_opens_both_bodies_with_the_same_fresh_local() {
    let mut txn = transaction();
    let f = natural(&mut txn, "f", pi(nat(), nat()));
    let lhs = Expr::lam(
        name("left"),
        nat(),
        Expr::app(Expr::mvar(f.clone()), bvar(0)),
        BinderInfo::Default,
    );
    let rhs = Expr::lam(name("right"), nat(), bvar(0), BinderInfo::Default);
    txn.unify(&lhs, &rhs, budget()).unwrap();
    assert!(matches!(
        txn.mvars.get_assigned_expr(&f).unwrap().node(),
        ExprNode::Lam { .. }
    ));
}

#[test]
fn beta_zeta_and_metadata_are_reduced_natively() {
    let mut txn = transaction();
    let applied = Expr::app(identity(), numeral(9));
    let let_term = Expr::let_e(name("n"), nat(), applied, bvar(0), false);
    let term = Expr::mdata(KVMap::new(), let_term);
    let report = txn.unify(&term, &numeral(9), budget()).unwrap();
    assert!(report.expression_assignments.is_empty());
    assert_eq!(report.kernel_checks, 0);
}

#[test]
fn beta_policy_controls_both_whnf_and_conversion() {
    // Lean/Meta/WHNF.lean:668-680: a direct lambda application stays closed
    // when beta is disabled, including when a theorem matcher compares it.
    let mut txn = transaction();
    let expression = Expr::app(identity(), numeral(9));
    let mut restricted = budget();
    restricted.beta = false;
    let before = txn.clone();
    assert_eq!(
        txn.whnf_with(&expression, &before.lctx, restricted)
            .unwrap(),
        expression
    );
    assert!(matches!(
        txn.unify(&expression, &numeral(9), restricted),
        Err(UnificationError::Deferred(_))
    ));
    assert_semantics_unchanged(&txn, &before);
    txn.unify(&expression, &numeral(9), budget()).unwrap();
}

#[test]
fn zeta_policy_distinguishes_used_unused_lets_and_haves() {
    // The pin's whnfCore independently controls ordinary let substitution,
    // nondependent have substitution and removal of unused declarations.
    for nondependent in [false, true] {
        for zeta in [false, true] {
            for zeta_have in [false, true] {
                for zeta_unused in [false, true] {
                    for used in [false, true] {
                        let mut txn = transaction();
                        let expression = Expr::let_e(
                            name("selected"),
                            nat(),
                            numeral(9),
                            if used { bvar(0) } else { numeral(11) },
                            nondependent,
                        );
                        let mut policy = budget();
                        policy.zeta = zeta;
                        policy.zeta_have = zeta_have;
                        policy.zeta_unused = zeta_unused;
                        let reduces = zeta && (!nondependent || zeta_have) || !used && zeta_unused;
                        let value = numeral(if used { 9 } else { 11 });
                        let expected = if reduces { &value } else { &expression };
                        let before = txn.clone();
                        assert_eq!(
                            &txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
                            expected,
                            "nondep={nondependent} used={used} zeta={zeta} \
                             zetaHave={zeta_have} zetaUnused={zeta_unused}"
                        );
                        let comparison = txn.unify(&expression, &value, policy);
                        if reduces {
                            comparison.unwrap();
                        } else {
                            assert!(matches!(comparison, Err(UnificationError::Deferred(_))));
                        }
                        assert_semantics_unchanged(&txn, &before);
                    }
                }
            }
        }
    }
}

#[test]
fn local_let_unfolding_remains_independent_of_expression_zeta() {
    let mut txn = transaction();
    let id = FVarId(name("localLet"));
    txn.lctx
        .add_let(id.clone(), id.0.clone(), nat(), numeral(9));
    let expression = Expr::fvar(id);
    let locals = txn.lctx.clone();
    let mut policy = budget();
    policy.zeta = false;
    policy.zeta_have = false;
    policy.zeta_unused = false;
    assert_eq!(
        txn.whnf_with(&expression, &locals, policy).unwrap(),
        numeral(9)
    );
    policy.zeta = true;
    policy.zeta_delta = false;
    assert_eq!(
        txn.whnf_with(&expression, &locals, policy).unwrap(),
        expression
    );
}

#[test]
fn disabling_beta_keeps_function_application_during_delta_and_zeta() {
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
    let mut txn = transaction();
    publish_in(
        &mut txn,
        fln_kernel::Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("namedIdentity"),
                level_params: Vec::new(),
                type_: pi(nat(), nat()),
            },
            value: identity(),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name("namedIdentity")],
        }),
    );
    let local_function = Expr::let_e(
        name("function"),
        pi(nat(), nat()),
        identity(),
        bvar(0),
        false,
    );
    // WHNF deliberately beta-applies a lambda exposed by another reduction,
    // even though an original lambda application is blocked by the same flag.
    let mut policy = budget();
    policy.beta = false;
    let before = txn.clone();
    for function in [
        Expr::const_(name("namedIdentity"), Vec::new()),
        local_function,
    ] {
        let expression = Expr::app(function, numeral(9));
        assert_eq!(
            txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
            numeral(9)
        );
        txn.unify(&expression, &numeral(9), policy).unwrap();
    }
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn projection_policy_is_independent_of_beta_and_iota() {
    use fln_elab::lctx::LocalDecl;
    use fln_elab::records::{RecordBudget, RecordSpec, record_declarations};
    let mut txn = transaction();
    let record = RecordSpec {
        name: name("FunctionBox"),
        level_params: Vec::new(),
        parameters: Vec::new(),
        fields: vec![LocalDecl {
            id: FVarId(name("function")),
            user_name: name("function"),
            type_: pi(nat(), nat()),
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        }],
        result_level: Level::one(),
        is_class: false,
    };
    let block = record_declarations(&record, RecordBudget::default())
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    publish_in(&mut txn, block);
    let receiver = Expr::app(
        Expr::const_(Name::from_components(["FunctionBox", "mk"]), Vec::new()),
        identity(),
    );
    let expression = Expr::app(Expr::proj(name("FunctionBox"), 0, receiver), numeral(9));
    let before = txn.clone();
    let mut policy = budget();
    policy.beta = false;
    policy.iota = false;
    assert_eq!(
        txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
        numeral(9)
    );
    txn.unify(&expression, &numeral(9), policy).unwrap();
    policy.beta = true;
    policy.iota = true;
    policy.proj = false;
    assert_eq!(
        txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
        expression
    );
    assert!(matches!(
        txn.unify(&expression, &numeral(9), policy),
        Err(UnificationError::Deferred(_))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn quotient_policy_preserves_a_disabled_iota_or_beta_step() {
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
    let mut txn = inductive_nat_transaction();
    publish_in(&mut txn, fln_elab::seed::eq_seed_declaration());
    publish_in(&mut txn, fln_elab::seed::quotient_seed_declaration());
    let eq = |left: Expr, right: Expr| {
        [nat(), left, right]
            .into_iter()
            .fold(Expr::const_(name("Eq"), vec![Level::one()]), Expr::app)
    };
    let lambda = |domain, body| Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
    let relation = lambda(nat(), lambda(nat(), eq(bvar(1), bvar(0))));
    let respects = lambda(nat(), lambda(nat(), lambda(eq(bvar(1), bvar(0)), bvar(0))));
    let representative = [nat(), relation.clone(), numeral(9)].into_iter().fold(
        Expr::const_(Name::from_components(["Quot", "mk"]), vec![Level::one()]),
        Expr::app,
    );
    let expression = [nat(), relation, nat(), identity(), respects, representative]
        .into_iter()
        .fold(
            Expr::const_(
                Name::from_components(["Quot", "lift"]),
                vec![Level::one(), Level::one()],
            ),
            Expr::app,
        );
    // The original quotient application, including its relation proof, must
    // type-check independently of any erasure performed by the reducer.
    let computation = fln_kernel::Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: name("quotientPolicyComputation"),
            level_params: Vec::new(),
            type_: eq(expression.clone(), numeral(9)),
        },
        value: [nat(), numeral(9)].into_iter().fold(
            Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
            Expr::app,
        ),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![name("quotientPolicyComputation")],
    });
    assert!(matches!(
        fln_kernel::check(&txn.env, &computation, budget().kernel),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    let before = txn.clone();
    let mut policy = budget();
    policy.iota = false;
    assert_eq!(
        txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
        expression
    );
    assert!(matches!(
        txn.unify(&expression, &numeral(9), policy),
        Err(UnificationError::Deferred(_))
    ));
    policy.iota = true;
    policy.beta = false;
    // WHNF.reduceQuotRec builds `f a`; contracting it is a separate beta step.
    assert_eq!(
        txn.whnf_with(&expression, &before.lctx, policy).unwrap(),
        Expr::app(identity(), numeral(9))
    );
    assert!(matches!(
        txn.unify(&expression, &numeral(9), policy),
        Err(UnificationError::Deferred(_))
    ));
    assert_semantics_unchanged(&txn, &before);
    txn.unify(&expression, &numeral(9), budget()).unwrap();
}

#[test]
fn instance_argument_comparison_restores_full_reduction_only_inside_its_scope() {
    use fln_env::constants::{AxiomVal, ConstantVal};
    let mut txn = inductive_nat_transaction();
    for (text, binder_info) in [
        ("instanceParameter", BinderInfo::InstImplicit),
        ("explicitParameter", BinderInfo::Default),
    ] {
        publish_in(
            &mut txn,
            fln_kernel::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: name(text),
                    level_params: Vec::new(),
                    type_: Expr::forall_e(Name::anonymous(), nat(), nat(), binder_info),
                },
                is_unsafe: false,
            }),
        );
    }
    let id = FVarId(name("instanceLocal"));
    txn.lctx
        .add_let(id.clone(), id.0.clone(), nat(), numeral(9));
    let recursor = [
        Expr::lam(Name::anonymous(), nat(), nat(), BinderInfo::Default),
        numeral(9),
        Expr::lam(Name::anonymous(), nat(), identity(), BinderInfo::Default),
        numeral(0),
    ]
    .into_iter()
    .fold(
        Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]),
        Expr::app,
    );
    let mut policy = budget();
    policy.beta = false;
    policy.iota = false;
    policy.zeta = false;
    policy.zeta_have = false;
    policy.zeta_unused = false;
    policy.zeta_delta = false;
    policy.proj = false;
    for argument in [
        Expr::app(identity(), numeral(9)),
        Expr::let_e(name("usedLet"), nat(), numeral(9), bvar(0), false),
        Expr::let_e(name("usedHave"), nat(), numeral(9), bvar(0), true),
        Expr::fvar(id),
        recursor,
    ] {
        let implicit =
            |value| Expr::app(Expr::const_(name("instanceParameter"), Vec::new()), value);
        let explicit =
            |value| Expr::app(Expr::const_(name("explicitParameter"), Vec::new()), value);
        let before = txn.clone();
        // The pin's withImplicitConfig forces the reduction rules back on
        // for instance arguments, while explicit arguments retain the caller's policy.
        txn.unify(&implicit(argument.clone()), &implicit(numeral(9)), policy)
            .unwrap();
        assert!(matches!(
            txn.unify_many_with(
                &[
                    (implicit(argument.clone()), implicit(numeral(9))),
                    (explicit(argument), explicit(numeral(9))),
                ],
                policy,
                &|| false,
            ),
            Err(UnificationError::Deferred(_))
        ));
        assert_semantics_unchanged(&txn, &before);
    }
}

#[test]
fn a_later_assignment_unblocks_an_earlier_nonpattern_equation() {
    let mut txn = transaction();
    let f = natural(&mut txn, "f", pi(nat(), nat()));
    let equations = [
        (Expr::app(Expr::mvar(f.clone()), numeral(5)), numeral(5)),
        (Expr::mvar(f.clone()), identity()),
    ];
    txn.unify_many_with(&equations, budget(), &|| false)
        .unwrap();
    assert!(txn.mvars.is_assigned(&f));
}

#[test]
fn later_equations_resolve_earlier_assignment_typing_dependencies() {
    let mut txn = transaction();
    let type_hole = natural(&mut txn, "type", Expr::sort(Level::one()));
    let value_hole = natural(&mut txn, "value", Expr::mvar(type_hole.clone()));
    let report = txn
        .unify_many_with(
            &[
                (Expr::mvar(value_hole.clone()), numeral(12)),
                (Expr::mvar(type_hole.clone()), nat()),
            ],
            budget(),
            &|| false,
        )
        .unwrap();
    assert_eq!(report.kernel_checks, 2);
    assert!(txn.mvars.is_assigned(&type_hole));
    assert!(txn.mvars.is_assigned(&value_hole));
}

#[test]
fn assignment_values_determine_missing_types_without_an_extra_caller_equation() {
    let mut txn = transaction();
    let type_hole = natural(&mut txn, "type", Expr::sort(Level::one()));
    let value_hole = natural(&mut txn, "value", Expr::mvar(type_hole.clone()));
    let report = txn
        .unify(&Expr::mvar(value_hole.clone()), &numeral(1), budget())
        .unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&type_hole), Some(&nat()));
    assert_eq!(txn.mvars.get_assigned_expr(&value_hole), Some(&numeral(1)));
    assert_eq!(report.kernel_checks, 2);
    assert!(report.residual_metavariables.is_empty());
}

#[test]
fn assignment_checks_close_over_the_metavariables_own_local_context() {
    let mut txn = transaction();
    let x = local(&mut txn, "x", nat());
    let id = natural(&mut txn, "n", nat());
    txn.unify(&Expr::mvar(id.clone()), &x, budget()).unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&id), Some(&x));
}

#[test]
fn a_newer_local_cannot_escape_into_an_older_goal() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    let x = local(&mut txn, "later", nat());
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&Expr::mvar(id), &x, budget()),
        Err(UnificationError::Deferred(
            UnificationDeferred::EscapingLocal(_)
        ))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn separately_allocated_reflexive_flexible_applications_do_not_fail_occurs_check() {
    let mut txn = transaction();
    let f = natural(&mut txn, "f", pi(nat(), nat()));
    let x = local(&mut txn, "x", nat());
    let lhs = Expr::app(Expr::mvar(f.clone()), x.clone());
    let rhs = Expr::app(Expr::mvar(f.clone()), x);
    let report = txn.unify(&lhs, &rhs, budget()).unwrap();
    assert!(report.expression_assignments.is_empty());
    assert!(!txn.mvars.is_assigned(&f));
}

#[test]
fn a_genuine_occurs_cycle_is_refused_without_mutation() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    let rhs = Expr::app(
        Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
        Expr::mvar(id.clone()),
    );
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&Expr::mvar(id), &rhs, budget()),
        Err(UnificationError::Metavariable(
            MetavarError::OccursCheckFailed { .. }
        ))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn opaque_and_deeper_metavariables_are_not_assigned() {
    for (kind, depth) in [(MetavarKind::SyntheticOpaque, 0), (MetavarKind::Natural, 1)] {
        let mut txn = transaction();
        let id = goal(&mut txn, "n", nat(), kind, depth);
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(id), &numeral(1), budget()),
            Err(UnificationError::Deferred(_))
        ));
        assert_semantics_unchanged(&txn, &before);
    }
}

#[test]
fn repeated_pattern_arguments_are_deferred() {
    let mut txn = transaction();
    let f = natural(&mut txn, "f", pi(nat(), pi(nat(), nat())));
    let x = local(&mut txn, "x", nat());
    let lhs = Expr::app(Expr::app(Expr::mvar(f.clone()), x.clone()), x.clone());
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&lhs, &x, budget()),
        Err(UnificationError::Deferred(UnificationDeferred::NotAPattern))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn universe_assignment_solves_a_sort_equation() {
    let mut txn = transaction();
    let u = LMVarId(name("u"));
    let report = txn
        .unify(
            &Expr::sort(Level::mvar(u.clone())),
            &Expr::sort(Level::one()),
            budget(),
        )
        .unwrap();
    assert_eq!(report.universe_assignments, vec![u.clone()]);
    assert_eq!(txn.universes.get_assignment(&u), Some(&Level::one()));
}

#[test]
fn cyclic_universe_equations_defer_instead_of_constructing_a_cycle() {
    let mut txn = transaction();
    let u = LMVarId(name("u"));
    let before = txn.clone();
    assert!(matches!(
        txn.unify(
            &Expr::sort(Level::mvar(u.clone())),
            &Expr::sort(Level::mvar(u).succ().unwrap()),
            budget()
        ),
        Err(UnificationError::Deferred(
            UnificationDeferred::CyclicUniverse(_)
        ))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn rigid_failure_rolls_back_prior_assignments_and_constraint_extraction() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    txn.postpone(
        ConstraintKind::HasType {
            expr: Expr::mvar(id.clone()),
            expected_type: nat(),
        },
        0,
    );
    let before = txn.clone();
    assert!(
        txn.unify_many_with(
            &[(Expr::mvar(id), numeral(7)), (numeral(1), numeral(2))],
            budget(),
            &|| false
        )
        .is_err()
    );
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn successful_assignments_return_wakeups_in_stable_identity_order() {
    let mut txn = transaction();
    let a = natural(&mut txn, "a", nat());
    let b = natural(&mut txn, "b", nat());
    let first = txn.postpone(
        ConstraintKind::HasType {
            expr: Expr::mvar(b.clone()),
            expected_type: nat(),
        },
        0,
    );
    let second = txn.postpone(
        ConstraintKind::HasType {
            expr: Expr::mvar(a.clone()),
            expected_type: nat(),
        },
        0,
    );
    let report = txn
        .unify_many_with(
            &[(Expr::mvar(a), numeral(1)), (Expr::mvar(b), numeral(2))],
            budget(),
            &|| false,
        )
        .unwrap();
    assert_eq!(
        report.awakened.iter().map(|row| row.id).collect::<Vec<_>>(),
        vec![first, second]
    );
    assert!(txn.constraints.is_empty());
}

#[test]
fn cancellation_at_the_final_publication_boundary_is_atomic() {
    let mut original = transaction();
    let id = natural(&mut original, "n", nat());
    let equations = [(Expr::mvar(id), numeral(8))];
    let mut control = original.clone();
    let count = Cell::new(0_usize);
    control
        .unify_many_with(&equations, budget(), &|| {
            count.set(count.get() + 1);
            false
        })
        .unwrap();
    let limit = count.get();
    let count = Cell::new(0_usize);
    let before = original.clone();
    let result = original.unify_many_with(&equations, budget(), &|| {
        count.set(count.get() + 1);
        count.get() == limit
    });
    assert!(matches!(result, Err(UnificationError::Cancelled)));
    assert_semantics_unchanged(&original, &before);
}

#[test]
fn zero_resource_budgets_do_not_publish_assignments() {
    for dimension in 0..3 {
        let mut txn = transaction();
        let id = natural(&mut txn, "n", nat());
        let before = txn.clone();
        let mut limits = budget();
        match dimension {
            0 => limits.max_steps = 0,
            1 => limits.max_visited_nodes = 0,
            _ => limits.max_assignments = 0,
        }
        assert!(txn.unify(&Expr::mvar(id), &numeral(1), limits).is_err());
        assert_semantics_unchanged(&txn, &before);
    }
}

#[test]
fn shared_reflexive_dags_are_not_expanded_as_trees() {
    let mut txn = transaction();
    let id = natural(&mut txn, "n", nat());
    let build = || {
        let mut expr = Expr::mvar(id.clone());
        for _ in 0..60 {
            expr = Expr::app(expr.clone(), expr);
        }
        expr
    };
    let mut limits = budget();
    limits.max_steps = 2000;
    let report = txn.unify(&build(), &build(), limits).unwrap();
    assert!(report.unifier_steps < 1000);
    assert!(!txn.mvars.is_assigned(&id));
}

#[test]
fn alpha_names_are_not_semantic_equation_content() {
    let mut txn = transaction();
    let lhs = Expr::lam(name("first"), nat(), bvar(0), BinderInfo::Default);
    let rhs = Expr::lam(name("second"), nat(), bvar(0), BinderInfo::Implicit);
    assert!(txn.unify(&lhs, &rhs, budget()).is_ok());
}

#[test]
fn loose_bound_variables_are_not_interpreted_as_locals() {
    let mut txn = transaction();
    assert!(matches!(
        txn.unify(&bvar(0), &bvar(0), budget()),
        Err(UnificationError::LooseBoundVariable)
    ));
}

#[test]
fn elementary_universe_identities_are_solved_without_assigning_parameters() {
    let a = Level::param(name("a"));
    let b = Level::param(name("b")).succ().unwrap();
    let pairs = [
        (Level::max(Level::zero(), a.clone()).unwrap(), a.clone()),
        (Level::max(a.clone(), Level::zero()).unwrap(), a.clone()),
        (Level::max(a.clone(), a.clone()).unwrap(), a.clone()),
        (
            Level::imax(a.clone(), Level::zero()).unwrap(),
            Level::zero(),
        ),
        (Level::imax(Level::zero(), a.clone()).unwrap(), a.clone()),
        (Level::imax(a.clone(), a.clone()).unwrap(), a.clone()),
        (
            Level::imax(a.clone(), b.clone()).unwrap(),
            Level::max(a, b).unwrap(),
        ),
    ];
    for (left, right) in pairs {
        let mut txn = transaction();
        let report = txn
            .unify(&Expr::sort(left), &Expr::sort(right), budget())
            .unwrap();
        assert!(report.universe_assignments.is_empty());
        assert!(txn.universes.is_empty());
    }
}

#[test]
fn function_universes_propagate_into_a_later_type_assignment() {
    let mut txn = transaction();
    let u = LMVarId(name("function_universe"));
    let function = pi(nat(), nat());
    let function_universe = Level::imax(Level::one(), Level::one()).unwrap();
    let ty = natural(
        &mut txn,
        "function_type",
        Expr::sort(Level::mvar(u.clone())),
    );
    let report = txn
        .unify_many_with(
            &[
                (
                    Expr::sort(Level::mvar(u.clone())),
                    Expr::sort(function_universe.clone()),
                ),
                (Expr::mvar(ty.clone()), function.clone()),
            ],
            budget(),
            &|| false,
        )
        .unwrap();
    assert_eq!(report.kernel_checks, 1);
    let instantiated_universe = txn.universes.instantiate(&Level::mvar(u)).unwrap();
    // The pin normalizes both sides before it assigns one to the other
    // (`isLevelDefEqAuxImpl`, `Lean/Meta/LevelDefEq.lean`), so what is stored
    // for `imax 1 1` is `1`.
    assert_ne!(function_universe, Level::one());
    assert_eq!(instantiated_universe, Level::one());
    assert_eq!(txn.instantiate_expr(&Expr::mvar(ty)).unwrap(), function);
}

#[test]
fn symbolic_imax_is_not_replaced_by_max_without_a_positive_right_side() {
    let mut txn = transaction();
    let a = Level::param(name("a"));
    let b = Level::param(name("b"));
    let before = txn.clone();
    assert!(matches!(
        txn.unify(
            &Expr::sort(Level::imax(a.clone(), b.clone()).unwrap()),
            &Expr::sort(Level::max(a, b).unwrap()),
            budget()
        ),
        Err(UnificationError::Deferred(_))
    ));
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn universe_simplification_stays_inside_the_unifier_work_budget() {
    let mut txn = transaction();
    let before = txn.clone();
    let mut limits = budget();
    limits.max_steps = 1;
    assert!(matches!(
        txn.unify(
            &Expr::sort(Level::imax(Level::one(), Level::one()).unwrap()),
            &Expr::sort(Level::one()),
            limits
        ),
        Err(UnificationError::StepLimit { .. })
    ));
    assert_semantics_unchanged(&txn, &before);
}

fn inductive_nat_transaction() -> ElabTxn {
    use fln_env::environment::DeclarationBudget;
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};
    let env = fln_env::environment::Environment::new();
    let candidate = fln_elab::seed::nat_inductive_seed_declaration();
    let admitted = admit(&env, candidate, budget().kernel)
        .into_complete()
        .unwrap();
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("canonical Nat must check");
    };
    let Published::BlockCommitted(publication) = checked
        .publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        )
        .into_complete()
        .unwrap()
    else {
        panic!("expected an inductive block");
    };
    ElabTxn::new(publication.environment, KVMap::new(), 17)
}
fn successor(value: Expr) -> Expr {
    Expr::app(
        Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
        value,
    )
}

#[test]
fn nat_index_literals_and_constructors_unify_in_both_orientations() {
    let base = inductive_nat_transaction();
    let zero = Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new());
    for (literal, ctor) in [
        (numeral(0), zero.clone()),
        (numeral(2), successor(successor(zero))),
    ] {
        for (left, right) in [(&literal, &ctor), (&ctor, &literal)] {
            let mut txn = base.clone();
            let mut limits = budget();
            limits.transparency = fln_elab::constraint::unify::UnificationTransparency::None;
            assert!(
                txn.unify(left, right, limits)
                    .unwrap()
                    .expression_assignments
                    .is_empty()
            );
        }
    }
}

#[test]
fn enormous_nat_index_infers_one_compact_predecessor() {
    let mut txn = inductive_nat_transaction();
    let id = natural(&mut txn, "predecessor", nat());
    let huge = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![0, 0, 1])));
    let report = txn
        .unify(&successor(Expr::mvar(id.clone())), &huge, budget())
        .unwrap();
    assert_eq!(report.kernel_checks, 1);
    assert!(report.unifier_steps < 1000);
    assert_eq!(
        txn.mvars.get_assigned_expr(&id),
        Some(&Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![
            u64::MAX,
            u64::MAX
        ]),)))
    );
}

#[test]
fn nat_literal_refinement_does_not_accept_impostors_or_publish_failed_batches() {
    let mut opaque = transaction();
    assert!(
        opaque
            .unify(&numeral(1), &successor(numeral(0)), budget())
            .is_err()
    );
    let mut txn = inductive_nat_transaction();
    let id = natural(&mut txn, "n", nat());
    let before = txn.clone();
    assert!(
        txn.unify_many_with(
            &[
                (successor(Expr::mvar(id)), numeral(2)),
                (successor(numeral(0)), numeral(0)),
            ],
            budget(),
            &|| false
        )
        .is_err()
    );
    assert_semantics_unchanged(&txn, &before);
}

#[test]
fn nat_literal_refinement_budget_stops_are_not_mismatches() {
    let mut txn = inductive_nat_transaction();
    let id = natural(&mut txn, "n", nat());
    let before = txn.clone();
    let mut limits = budget();
    limits.max_steps = 1;
    assert!(matches!(
        txn.unify(&successor(Expr::mvar(id)), &numeral(2), limits),
        Err(UnificationError::StepLimit { .. })
    ));
    assert_semantics_unchanged(&txn, &before);
}

fn publish_in(txn: &mut ElabTxn, declaration: fln_kernel::Declaration) {
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};
    let admitted = admit(&txn.env, declaration, budget().kernel)
        .into_complete()
        .unwrap();
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("fixture must be admitted");
    };
    txn.env = match checked.publish(
        DeclarationBudget::default(),
        CollisionBudget::default(),
        None,
    ) {
        Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) => {
            result.environment
        }
        Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
        other => panic!("fixture publication failed: {other:?}"),
    };
}

fn arithmetic_transaction() -> ElabTxn {
    // All constants cross ordinary kernel admission. Cache only that immutable
    // environment; each test still owns a fresh transaction and budget.
    static ENV: std::sync::OnceLock<fln_env::environment::Environment> = std::sync::OnceLock::new();
    let environment = ENV.get_or_init(|| {
        let mut txn = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
        for declaration in fln_elab::seed::source_seed_declarations() {
            publish_in(&mut txn, declaration);
        }
        txn.env
    });
    ElabTxn::new(environment.clone(), KVMap::new(), 17)
}

fn default_budget() -> UnificationBudget {
    let mut result = budget();
    result.transparency = UnificationTransparency::Default;
    result
}

fn nat_operation(operation: &str, arguments: &[Expr]) -> Expr {
    arguments.iter().cloned().fold(
        Expr::const_(Name::from_components(["Nat", operation]), Vec::new()),
        Expr::app,
    )
}

fn publish_nat_add_axiom(txn: &mut ElabTxn) {
    publish_in(
        txn,
        fln_kernel::Declaration::Axiom(fln_env::constants::AxiomVal {
            base: fln_env::constants::ConstantVal {
                name: Name::from_components(["Nat", "add"]),
                level_params: Vec::new(),
                type_: pi(nat(), pi(nat(), nat())),
            },
            is_unsafe: false,
        }),
    );
}

fn publish_number_definition(txn: &mut ElabTxn, text: &str, value: Expr, height: u32) -> Expr {
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
    publish_in(
        txn,
        fln_kernel::Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name(text),
                level_params: Vec::new(),
                type_: nat(),
            },
            value,
            hints: ReducibilityHints::Regular(height),
            safety: DefinitionSafety::Safe,
            all: vec![name(text)],
        }),
    );
    Expr::const_(name(text), Vec::new())
}

#[test]
fn default_conversion_computes_the_pinned_nat_literal_operation_set() {
    for (operation, left, right, expected) in [
        ("add", 2, 2, 4),
        ("sub", 2, 7, 0),
        ("mul", 6, 7, 42),
        ("div", 13, 5, 2),
        ("div", 13, 0, 0),
        ("mod", 13, 5, 3),
        ("mod", 13, 0, 13),
        ("pow", 3, 5, 243),
        ("gcd", 18, 24, 6),
        ("land", 12, 10, 8),
        ("lor", 12, 10, 14),
        ("xor", 12, 10, 6),
        ("shiftLeft", 3, 5, 96),
        ("shiftRight", 96, 5, 3),
    ] {
        let expression = nat_operation(operation, &[numeral(left), numeral(right)]);
        for (left, right) in [
            (&expression, &numeral(expected)),
            (&numeral(expected), &expression),
        ] {
            let mut txn = arithmetic_transaction();
            let report = txn
                .unify(left, right, default_budget())
                .unwrap_or_else(|error| panic!("{operation}: {error:?}"));
            assert!(report.expression_assignments.is_empty());
            assert_eq!(report.kernel_checks, 0);
        }
    }
    for (operation, left, right, expected) in [
        ("beq", 4, 4, "true"),
        ("beq", 4, 5, "false"),
        ("ble", 4, 5, "true"),
        ("ble", 5, 4, "false"),
    ] {
        let expression = nat_operation(operation, &[numeral(left), numeral(right)]);
        let expected = Expr::const_(Name::from_components(["Bool", expected]), Vec::new());
        arithmetic_transaction()
            .unify(&expression, &expected, default_budget())
            .unwrap();
    }
    let expression = nat_operation(
        "mul",
        &[
            nat_operation("add", &[numeral(2), numeral(3)]),
            nat_operation("sub", &[numeral(9), numeral(2)]),
        ],
    );
    arithmetic_transaction()
        .unify(&expression, &numeral(35), default_budget())
        .unwrap();
    arithmetic_transaction()
        .unify(&successor(numeral(4)), &numeral(5), default_budget())
        .unwrap();
}

#[test]
fn default_delta_computation_preserves_named_assignments_and_other_transparencies() {
    let mut base = arithmetic_transaction();
    let inner = publish_number_definition(
        &mut base,
        "computed",
        nat_operation("add", &[numeral(2), numeral(2)]),
        1,
    );
    let outer = publish_number_definition(&mut base, "wrapped", inner.clone(), 2);
    for expression in [&inner, &outer] {
        base.clone()
            .unify(expression, &numeral(4), default_budget())
            .unwrap();
        for transparency in [
            UnificationTransparency::None,
            UnificationTransparency::Abbreviations,
            UnificationTransparency::Instances,
        ] {
            let mut limits = default_budget();
            limits.transparency = transparency;
            assert!(matches!(
                base.clone().unify(expression, &numeral(4), limits),
                Err(UnificationError::Deferred(_))
            ));
        }
    }
    let mut txn = base.clone();
    let id = natural(&mut txn, "named", nat());
    txn.unify(&Expr::mvar(id.clone()), &outer, default_budget())
        .unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&id), Some(&outer));

    base.env = fln_elab::reducibility::register(
        &base.env,
        &name("computed"),
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .unwrap();
    for expression in [inner, outer] {
        assert!(matches!(
            base.clone()
                .unify(&expression, &numeral(4), default_budget()),
            Err(UnificationError::Deferred(_))
        ));
        let mut limits = default_budget();
        limits.transparency = UnificationTransparency::SafeDefinitions;
        base.clone()
            .unify(&expression, &numeral(4), limits)
            .unwrap();
    }
}

#[test]
fn default_lazy_delta_aligns_heads_before_computing_named_values() {
    let mut initial = arithmetic_transaction();
    let inner = publish_number_definition(
        &mut initial,
        "largeValue",
        nat_operation("shiftLeft", &[numeral(1), numeral(100_000)]),
        1,
    );
    let outer = publish_number_definition(&mut initial, "wrappedLargeValue", inner.clone(), 2);
    let mut limits = default_budget();
    limits.max_steps = 512;
    for (left, right) in [(&outer, &inner), (&inner, &outer)] {
        let mut txn = initial.clone();
        let report = txn.unify(left, right, limits).unwrap();
        assert!(report.expression_assignments.is_empty());
        assert_eq!(report.kernel_checks, 0);
        assert_semantics_unchanged(&txn, &initial);
    }
    // The value is intentionally too large for this work budget. Removing the
    // lazy head-alignment rule would spend it before noticing the common name.
    limits.transparency = UnificationTransparency::SafeDefinitions;
    let mut eager = initial.clone();
    assert!(matches!(
        eager.unify(&outer, &inner, limits),
        Err(UnificationError::StepLimit { limit: 512 })
    ));
    assert_semantics_unchanged(&eager, &initial);
}

#[test]
fn nat_computation_keeps_false_equations_scope_and_transactional_rollback() {
    let mut txn = arithmetic_transaction();
    let id = natural(&mut txn, "first", nat());
    let expression = nat_operation("add", &[numeral(2), numeral(2)]);
    let before = txn.clone();
    assert!(matches!(
        txn.unify_many_with(
            &[
                (Expr::mvar(id), numeral(8)),
                (expression.clone(), numeral(5)),
            ],
            default_budget(),
            &|| false
        ),
        Err(UnificationError::Deferred(_))
    ));
    assert_semantics_unchanged(&txn, &before);

    let value = local(&mut txn, "argument", nat());
    let unknown = nat_operation("add", &[value, numeral(2)]);
    assert!(matches!(
        txn.unify(&unknown, &numeral(4), default_budget()),
        Err(UnificationError::Deferred(_))
    ));
    let alias = FVarId(name("localCalculation"));
    txn.lctx
        .add_let(alias.clone(), alias.0.clone(), nat(), expression);
    let mut limits = default_budget();
    limits.zeta_delta = false;
    assert!(matches!(
        txn.unify(&Expr::fvar(alias.clone()), &numeral(4), limits),
        Err(UnificationError::Deferred(_))
    ));
    txn.unify(&Expr::fvar(alias), &numeral(4), default_budget())
        .unwrap();

    let mut impostor = transaction();
    publish_nat_add_axiom(&mut impostor);
    assert!(matches!(
        impostor.unify(
            &nat_operation("add", &[numeral(2), numeral(2)]),
            &numeral(4),
            default_budget()
        ),
        Err(UnificationError::Deferred(_))
    ));
}

#[test]
fn nat_computation_resource_stops_are_nonanswers_and_preserve_state() {
    let mut initial = arithmetic_transaction();
    let id = natural(&mut initial, "first", nat());
    let equations = [
        (Expr::mvar(id), numeral(8)),
        (
            nat_operation(
                "mul",
                &[nat_operation("add", &[numeral(2), numeral(3)]), numeral(7)],
            ),
            numeral(35),
        ),
    ];
    let mut control = initial.clone();
    let count = Cell::new(0_u64);
    let report = control
        .unify_many_with(&equations, default_budget(), &|| {
            count.set(count.get() + 1);
            false
        })
        .unwrap();
    let mut step_limit = default_budget();
    step_limit.max_steps = report.unifier_steps - 1;
    let mut node_limit = default_budget();
    node_limit.max_visited_nodes = report.visited_nodes - 1;
    for limits in [step_limit, node_limit] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify_many_with(&equations, limits, &|| false),
            Err(UnificationError::StepLimit { .. } | UnificationError::NodeLimit { .. })
        ));
        assert_semantics_unchanged(&txn, &initial);
        assert!(txn.budget.heartbeats_consumed > initial.budget.heartbeats_consumed);
    }
    let stop_at = count.get() / 2;
    let count = Cell::new(0_u64);
    let mut txn = initial.clone();
    assert!(matches!(
        txn.unify_many_with(&equations, default_budget(), &|| {
            count.set(count.get() + 1);
            count.get() == stop_at
        }),
        Err(UnificationError::Cancelled)
    ));
    assert_semantics_unchanged(&txn, &initial);
    initial
        .unify_many_with(&equations, default_budget(), &|| false)
        .unwrap();
}

#[test]
fn nat_computation_bounds_growth_and_uses_heap_operand_continuations() {
    let mut txn = arithmetic_transaction();
    let mut limits = default_budget();
    limits.max_visited_nodes = 256;
    let huge = nat_operation("shiftLeft", &[numeral(1), numeral(u64::MAX)]);
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&huge, &numeral(0), limits),
        Err(UnificationError::NodeLimit { .. })
    ));
    assert_semantics_unchanged(&txn, &before);
    let zero = nat_operation("shiftLeft", &[numeral(0), numeral(u64::MAX)]);
    txn.unify(&zero, &numeral(0), default_budget()).unwrap();
    let oversized_exponent = nat_operation("pow", &[numeral(2), numeral(257)]);
    assert!(matches!(
        txn.unify(&oversized_exponent, &numeral(0), default_budget()),
        Err(UnificationError::Deferred(_))
    ));

    let mut nested = numeral(0);
    for _ in 0..2_000 {
        nested = nat_operation("add", &[nested, numeral(1)]);
    }
    let report = arithmetic_transaction()
        .unify(&nested, &numeral(2_000), default_budget())
        .unwrap();
    assert!(report.unifier_steps < 100_000, "{report:?}");
}

#[test]
fn symbolic_nat_offsets_compute_without_opening_opaque_bases() {
    let mut base = arithmetic_transaction();
    let variable = local(&mut base, "offsetBase", nat());
    let opaque = publish_number_definition(&mut base, "opaqueOffsetBase", numeral(4), 1);
    base.env = fln_elab::reducibility::register(
        &base.env,
        &name("opaqueOffsetBase"),
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .unwrap();
    for term in [variable, opaque.clone()] {
        for (left, right) in [
            (
                nat_operation("add", &[term.clone(), numeral(0)]),
                term.clone(),
            ),
            (
                nat_operation(
                    "add",
                    &[
                        nat_operation("add", &[term.clone(), numeral(2)]),
                        numeral(3),
                    ],
                ),
                nat_operation("add", &[term.clone(), numeral(5)]),
            ),
            (
                nat_operation("add", &[term.clone(), numeral(2)]),
                successor(successor(term.clone())),
            ),
        ] {
            for (left, right) in [(&left, &right), (&right, &left)] {
                let mut txn = base.clone();
                let report = txn.unify(left, right, default_budget()).unwrap();
                assert!(report.expression_assignments.is_empty());
                assert_semantics_unchanged(&txn, &base);
            }
        }
    }
    assert!(matches!(
        base.clone().unify(
            &nat_operation("add", &[opaque, numeral(2)]),
            &numeral(6),
            default_budget()
        ),
        Err(UnificationError::Deferred(_)),
    ));
}

#[test]
fn symbolic_nat_constraints_cancel_offsets_before_assigning() {
    for reverse in [false, true] {
        for (left_offset, right_offset) in [(2, 3), (2, 2)] {
            let mut txn = arithmetic_transaction();
            let base = local(&mut txn, "offsetBase", nat());
            let id = natural(&mut txn, "offsetUnknown", nat());
            let left = nat_operation("add", &[Expr::mvar(id.clone()), numeral(left_offset)]);
            let right = nat_operation("add", &[base.clone(), numeral(right_offset)]);
            let (left, right) = if reverse {
                (right, left)
            } else {
                (left, right)
            };
            let report = txn.unify(&left, &right, default_budget()).unwrap();
            assert_eq!(report.expression_assignments, std::slice::from_ref(&id));
            assert_eq!(report.kernel_checks, 1);
            let expected = if left_offset == right_offset {
                base
            } else {
                nat_operation("add", &[base, numeral(right_offset - left_offset)])
            };
            assert_eq!(txn.mvars.get_assigned_expr(&id), Some(&expected));
        }
        let mut txn = arithmetic_transaction();
        let id = natural(&mut txn, "literalOffsetUnknown", nat());
        let left = nat_operation("add", &[Expr::mvar(id.clone()), numeral(2)]);
        let right = numeral(5);
        let (left, right) = if reverse {
            (right, left)
        } else {
            (left, right)
        };
        txn.unify(&left, &right, default_budget()).unwrap();
        assert_eq!(txn.mvars.get_assigned_expr(&id), Some(&numeral(3)));
    }
}

#[test]
fn symbolic_nat_offsets_do_not_identify_different_bases_or_invalid_heads() {
    let mut base = arithmetic_transaction();
    let left = local(&mut base, "leftOffsetBase", nat());
    let right = local(&mut base, "rightOffsetBase", nat());
    for (left, right) in [
        (
            nat_operation("add", &[left.clone(), numeral(2)]),
            nat_operation("add", &[right, numeral(2)]),
        ),
        (
            nat_operation("add", &[left.clone(), numeral(2)]),
            nat_operation("add", &[left.clone(), numeral(3)]),
        ),
        (
            nat_operation("add", &[left.clone(), numeral(2)]),
            numeral(1),
        ),
        (successor(left.clone()), numeral(0)),
        (
            Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["Nat", "add"]), vec![Level::one()]),
                    left.clone(),
                ),
                numeral(0),
            ),
            left.clone(),
        ),
        (
            Expr::app(
                Expr::app(Expr::const_(name("Nat.add"), Vec::new()), left.clone()),
                numeral(0),
            ),
            left,
        ),
    ] {
        for (left, right) in [(&left, &right), (&right, &left)] {
            let mut txn = base.clone();
            assert!(matches!(
                txn.unify(left, right, default_budget()),
                Err(UnificationError::Deferred(_))
            ));
            assert_semantics_unchanged(&txn, &base);
        }
    }
    let mut impostor = transaction();
    publish_nat_add_axiom(&mut impostor);
    let base = local(&mut impostor, "opaqueNatBase", nat());
    let before = impostor.clone();
    assert!(
        impostor
            .unify(
                &nat_operation("add", &[base.clone(), numeral(0)]),
                &base,
                default_budget()
            )
            .is_err()
    );
    assert_semantics_unchanged(&impostor, &before);
}

/// `x + k` with `k > 0` is never `x`. Where delta would open `Nat.add` with a literal
/// second argument, the pin's smart-unfolding step stands for it
/// (`n + (k + 1) = (n + k).succ`), not the compiled course-of-values body the seed
/// models, as the pinned library does. Through that body each refutation cost 5,647 to
/// 10,739 heartbeats; with the step, at most 176.
#[test]
fn literal_nat_offsets_refute_their_own_base_without_the_compiled_body() {
    let mut base = arithmetic_transaction();
    let x = local(&mut base, "literalStepBase", nat());
    for k in [1, 3] {
        let offset = nat_operation("add", &[x.clone(), numeral(k)]);
        for (left, right) in [(&offset, &x), (&x, &offset)] {
            let mut txn = base.clone();
            let before = txn.budget.heartbeats_consumed;
            assert!(matches!(
                txn.unify(left, right, default_budget()),
                Err(UnificationError::Deferred(_))
            ));
            let spent = txn.budget.heartbeats_consumed - before;
            assert!(spent < 1_000, "k={k}: {spent} heartbeats");
            assert_semantics_unchanged(&txn, &base);
        }
    }
}

#[test]
fn symbolic_nat_smart_unfolding_respects_reductions_but_closed_arithmetic_is_independent() {
    let mut txn = arithmetic_transaction();
    let x = local(&mut txn, "configuredNatBase", nat());
    let symbolic = nat_operation("add", &[x.clone(), numeral(0)]);
    let closed = nat_operation("add", &[numeral(7), numeral(5)]);
    let before = txn.clone();
    for (beta, iota) in [(false, true), (true, false), (false, false)] {
        let mut policy = default_budget();
        policy.beta = beta;
        policy.iota = iota;
        assert_ne!(
            txn.whnf_with(&symbolic, &before.lctx, policy).unwrap(),
            x,
            "smart unfolding must retain a disabled step: beta={beta}, iota={iota}"
        );
        assert_eq!(
            txn.whnf_with(&closed, &before.lctx, policy).unwrap(),
            numeral(12),
            "the pin's closed native arithmetic is independent of beta/iota"
        );
        assert_semantics_unchanged(&txn, &before);
    }
    assert_eq!(
        txn.whnf_with(&symbolic, &before.lctx, default_budget())
            .unwrap(),
        x
    );
    assert_semantics_unchanged(&txn, &before);
}

/// `term` rebuilt node by node: equal, but sharing no node with it. Nodes it shares within
/// itself stay shared.
fn reallocated(term: &Expr, copies: &mut std::collections::HashMap<*const ExprNode, Expr>) -> Expr {
    let key = std::ptr::from_ref(term.node());
    if let Some(copy) = copies.get(&key) {
        return copy.clone();
    }
    let mut again = |term: &Expr| reallocated(term, copies);
    let copy = match term.node() {
        ExprNode::BVar { idx } => bvar(*idx),
        ExprNode::FVar { id } => Expr::fvar(id.clone()),
        ExprNode::MVar { id } => Expr::mvar(id.clone()),
        ExprNode::Sort { level } => Expr::sort(level.clone()),
        ExprNode::Const { name, levels } => Expr::const_(name.clone(), levels.clone()),
        ExprNode::App { f, a } => Expr::app(again(f), again(a)),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            again(binder_type),
            again(body),
            *binder_info,
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            again(binder_type),
            again(body),
            *binder_info,
        ),
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => Expr::let_e(
            decl_name.clone(),
            again(type_),
            again(value),
            again(body),
            *non_dep,
        ),
        ExprNode::Lit { literal } => Expr::lit(literal.clone()),
        ExprNode::MData { data, expr } => Expr::mdata(data.clone(), again(expr)),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => Expr::proj(struct_name.clone(), *idx, again(expr)),
    };
    copies.insert(key, copy.clone());
    copy
}

/// `Nat.sub`'s pinned closure as an import supplies it: equal to the model the unifier compares
/// against, allocated apart from it. The seed hands every caller the same process-wide
/// allocation, which the comparison recognizes by address without walking a term: the first
/// `x - 0 =?= x` then costs 130 steps where this one costs 1,087.
fn imported_subtraction_model() -> Vec<fln_kernel::Declaration> {
    use fln_kernel::Declaration;
    let seed = fln_elab::seed::imported_nat_intrinsic_model_declarations(&Name::from_components([
        "Nat", "sub",
    ]))
    .expect("the pinned subtraction model exists");
    let mut copies = std::collections::HashMap::new();
    let mut again = |term: &mut Expr| *term = reallocated(term, &mut copies);
    // `seed` outlives the copies, so no address in `copies` is ever reused.
    let mut declarations = seed.clone();
    for declaration in &mut declarations {
        match declaration {
            Declaration::Defn(definition) => {
                again(&mut definition.base.type_);
                again(&mut definition.value);
            }
            Declaration::Inductive(block) => {
                for type_ in &mut block.types {
                    again(&mut type_.base.type_);
                }
                for constructor in &mut block.ctors {
                    again(&mut constructor.base.type_);
                }
                for recursor in &mut block.recursors {
                    again(&mut recursor.base.type_);
                    for rule in &mut recursor.rules {
                        again(&mut rule.rhs);
                    }
                }
            }
            other => panic!("the subtraction model gained a declaration kind: {other:?}"),
        }
    }
    assert_eq!(declarations, seed);
    declarations
}

#[test]
fn symbolic_nat_subtraction_uses_smart_delta_and_keeps_neutral_conversions() {
    // The small arithmetic seed intentionally gives sub/pred axiom headers.
    // Symbolic delta needs their actual logical bodies and helper closure.
    let mut base = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
    for declaration in imported_subtraction_model() {
        publish_in(&mut base, declaration);
    }
    let x = local(&mut base, "symbolicSubtractionBase", nat());
    for expression in [
        nat_operation("sub", &[x.clone(), numeral(0)]),
        nat_operation("sub", &[successor(x.clone()), numeral(1)]),
    ] {
        for (left, right) in [(&expression, &x), (&x, &expression)] {
            let mut txn = base.clone();
            let report = txn
                .unify(left, right, default_budget())
                .unwrap_or_else(|problem| panic!("{expression:?}: {problem:?}"));
            assert!(report.expression_assignments.is_empty());
            assert_semantics_unchanged(&txn, &base);
        }
    }
    // The elaborator supplies a projection. A different OfNat dictionary
    // at the same index may even return zero.
    let project = |dictionary| {
        let head = Expr::const_(
            Name::from_components(["OfNat", "ofNat"]),
            vec![Level::zero()],
        );
        [nat(), numeral(99), dictionary]
            .into_iter()
            .fold(head, Expr::app)
    };
    let instance = Expr::app(Expr::const_(name("instOfNatNat"), vec![]), numeral(99));
    let mk = Expr::const_(Name::from_components(["OfNat", "mk"]), vec![Level::zero()]);
    let zero = [nat(), numeral(99), numeral(0)]
        .into_iter()
        .fold(mk, Expr::app);
    let unchanged = nat_operation("sub", &[x.clone(), project(zero)]);
    let mut txn = base.clone();
    txn.unify(&unchanged, &x, default_budget()).unwrap();
    assert_semantics_unchanged(&txn, &base);

    // A positive amount blocks conversion to the rigid parameter. Avoid
    // expanding the compiled course-of-values body until fuel runs out.
    for amount in [
        numeral(3),
        numeral(99),
        numeral(127),
        project(instance),
        Expr::app(identity(), numeral(99)),
        Expr::mdata(KVMap::new(), numeral(99)),
    ] {
        let subtracted = nat_operation("sub", &[x.clone(), amount]);
        for (left, right) in [(&subtracted, &x), (&x, &subtracted)] {
            let mut txn = base.clone();
            let result = txn.unify(left, right, default_budget());
            assert!(
                matches!(&result, Err(UnificationError::Deferred(_))),
                "{subtracted:?}: {result:?}"
            );
            assert_semantics_unchanged(&txn, &base);
        }
    }
    let y = local(&mut base, "otherSubtractionBase", nat());
    let expression = nat_operation("sub", &[x.clone(), numeral(99)]);
    for (left, right) in [(&expression, &y), (&y, &expression)] {
        let mut txn = base.clone();
        assert!(matches!(
            txn.unify(left, right, default_budget()),
            Err(UnificationError::Deferred(_))
        ));
        assert_semantics_unchanged(&txn, &base);
    }
    // The model check and the predecessor chain both have resource limits.
    let mut limited = default_budget();
    limited.max_steps = 500;
    assert!(matches!(
        base.clone().unify(&expression, &x, limited),
        Err(UnificationError::StepLimit { .. })
    ));
    for k in [128, 1000] {
        let deep = nat_operation("sub", &[x.clone(), numeral(k)]);
        assert!(matches!(
            base.clone().unify(&deep, &x, default_budget()),
            Err(UnificationError::StepLimit { .. })
        ));
    }
    let mut nested = base.clone();
    nested.budget.current_rec_depth = nested.budget.max_rec_depth - 398;
    assert!(matches!(
        nested.unify(&expression, &x, default_budget()),
        Err(UnificationError::StepLimit { .. })
    ));
    assert_semantics_unchanged(&nested, &base);
    // A let-bound zero is not a rigid parameter. Subtraction saturates.
    let zero = FVarId(name("localZero"));
    base.lctx
        .add_let(zero.clone(), zero.0.clone(), nat(), numeral(0));
    let zero = Expr::fvar(zero);
    let saturated = nat_operation("sub", &[zero.clone(), numeral(99)]);
    base.unify(&saturated, &zero, default_budget()).unwrap();
}

#[test]
fn symbolic_nat_subtraction_reuses_only_a_completed_model_check() {
    let mut base = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
    for declaration in imported_subtraction_model() {
        publish_in(&mut base, declaration);
    }
    let x = local(&mut base, "cachedSubtractionBase", nat());
    let subtracted = nat_operation("sub", &[x.clone(), numeral(0)]);
    let before = base.clone();
    let mut small = default_budget();
    small.max_steps = 500;
    let mut incomplete = base.clone();
    assert!(matches!(
        incomplete.unify(&subtracted, &x, small),
        Err(UnificationError::StepLimit { .. })
    ));
    assert!(matches!(
        incomplete.unify(&subtracted, &x, small),
        Err(UnificationError::StepLimit { .. })
    ));
    assert_semantics_unchanged(&incomplete, &before);
    base.unify(&subtracted, &x, default_budget()).unwrap();
    // Each call creates a new unifier, including on a transaction fork. Only
    // a completed check of this immutable environment may avoid the walk.
    for mut txn in [base.clone(), base] {
        for (left, right) in [(&subtracted, &x), (&x, &subtracted)] {
            txn.unify(left, right, small).unwrap();
        }
        let mut exhausted = small;
        exhausted.max_steps = 0;
        assert!(matches!(
            txn.unify(&subtracted, &x, exhausted),
            Err(UnificationError::StepLimit { limit: 0 })
        ));
        assert_semantics_unchanged(&txn, &before);
    }
}

#[test]
fn symbolic_nat_subtraction_preserves_a_custom_definition_body() {
    let sub = Name::from_components(["Nat", "sub"]);
    let declarations = fln_elab::seed::imported_nat_intrinsic_model_declarations(&sub)
        .expect("the pinned subtraction model exists");
    let mut validated = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
    for declaration in declarations.clone() {
        publish_in(&mut validated, declaration);
    }
    let x = local(&mut validated, "customSubtractionBase", nat());
    let subtracted = nat_operation("sub", &[x.clone(), numeral(0)]);
    validated.unify(&subtracted, &x, default_budget()).unwrap();
    for (changed, argument) in [("Nat.sub", 1), ("Nat.sub._f", 0)] {
        let mut base = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
        for mut declaration in declarations.clone() {
            if let fln_kernel::Declaration::Defn(definition) = &mut declaration
                && definition.base.name == Name::from_components(changed.split('.'))
            {
                let mut binders = Vec::new();
                let mut tail = &definition.value;
                while let ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = tail.node()
                {
                    binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                    tail = body;
                }
                assert_eq!(binders.len(), if argument == 1 { 2 } else { 3 });
                definition.value = binders
                    .into_iter()
                    .rev()
                    .fold(successor(bvar(argument)), |body, (name, type_, info)| {
                        Expr::lam(name, type_, body, info)
                    });
            }
            publish_in(&mut base, declaration);
        }
        // A valid prelude can supply this body under the same name and type.
        // The pin checks Eq.refl (Nat.succ n) at Nat.sub n Nat.zero for the
        // changed root. A changed functional must not inherit root validation.
        // Keep a warm validation while replacing the complete environment by
        // an equally large, valid one with a changed root or helper body.
        // Name/count/signature-based memo keys would reuse the wrong result.
        let mut warmed = validated.clone();
        warmed.env = base.env;
        let base = warmed;
        for (left, right) in [
            (&subtracted, &successor(x.clone())),
            (&successor(x.clone()), &subtracted),
        ] {
            let mut txn = base.clone();
            txn.unify(left, right, default_budget())
                .unwrap_or_else(|error| panic!("{changed}: {error:?}"));
            assert_semantics_unchanged(&txn, &base);
        }
        let mut txn = base.clone();
        assert!(matches!(
            txn.unify(&subtracted, &x, default_budget()),
            Err(UnificationError::Deferred(_))
        ));
        assert_semantics_unchanged(&txn, &base);
    }

    // Even a positive literal can reduce to the parameter itself with
    // a different, kernel-accepted declaration of the same name and type.
    let mut custom = ElabTxn::new(fln_env::environment::Environment::new(), KVMap::new(), 17);
    for mut declaration in declarations {
        if let fln_kernel::Declaration::Defn(definition) = &mut declaration
            && definition.base.name == sub
        {
            definition.value = Expr::lam(
                name("x"),
                nat(),
                Expr::lam(name("y"), nat(), bvar(1), BinderInfo::Default),
                BinderInfo::Default,
            );
        }
        publish_in(&mut custom, declaration);
    }
    validated.env = custom.env;
    let projection = nat_operation("sub", &[x.clone(), numeral(99)]);
    validated.unify(&projection, &x, default_budget()).unwrap();
}

/// Two applications headed by different inductive types are never definitionally equal: the
/// pin's `isDefEqApp` compares arguments only under one function. Decomposed here, the
/// argument equations of `HEq Nat (x + y) Nat ?c =?= Eq Nat ?a.succ x` assigned `?c` and
/// unfolded `x + y` against `Nat` before the heads were found to differ: 4,593 and 10,073
/// heartbeats, where the refusal costs under 500.
#[test]
fn applications_with_different_inductive_heads_are_refused_without_their_arguments() {
    let mut base = arithmetic_transaction();
    let x = local(&mut base, "rigidHeadX", nat());
    let y = local(&mut base, "rigidHeadY", nat());
    let c = Expr::mvar(natural(&mut base, "rigidHeadC", nat()));
    let a = Expr::mvar(natural(&mut base, "rigidHeadA", nat()));
    let family = |head: &str, arguments: Vec<Expr>| {
        arguments
            .into_iter()
            .fold(Expr::const_(name(head), vec![Level::one()]), Expr::app)
    };
    let heterogeneous = family(
        "HEq",
        vec![nat(), nat_operation("add", &[x.clone(), y]), nat(), c],
    );
    let homogeneous = family(
        "Eq",
        vec![
            nat(),
            Expr::app(
                Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
                a,
            ),
            x,
        ],
    );
    for (left, right) in [
        (&heterogeneous, &homogeneous),
        (&homogeneous, &heterogeneous),
    ] {
        let mut txn = base.clone();
        let before = txn.budget.heartbeats_consumed;
        assert!(matches!(
            txn.unify(left, right, default_budget()),
            Err(UnificationError::Deferred(_))
        ));
        let spent = txn.budget.heartbeats_consumed - before;
        assert!(spent < 1_000, "{spent} heartbeats");
        assert_semantics_unchanged(&txn, &base);
    }
}

#[test]
fn symbolic_nat_offsets_stay_compact_and_use_bounded_iteration() {
    let mut txn = arithmetic_transaction();
    let base = local(&mut txn, "largeOffsetBase", nat());
    let huge = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![0, 0, 1])));
    let combined = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![3, 0, 1])));
    let report = txn
        .unify(
            &nat_operation(
                "add",
                &[nat_operation("add", &[base.clone(), huge]), numeral(3)],
            ),
            &nat_operation("add", &[base.clone(), combined]),
            default_budget(),
        )
        .unwrap();
    assert!(report.unifier_steps < 1_000, "{report:?}");
    let mut nested = base.clone();
    for _ in 0..2_000 {
        nested = successor(nested);
    }
    let report = txn
        .unify(
            &nested,
            &nat_operation("add", &[base, numeral(2_000)]),
            default_budget(),
        )
        .unwrap();
    assert!(report.unifier_steps < 100_000, "{report:?}");
}

#[test]
fn symbolic_nat_offset_resource_stops_roll_back_prior_assignments() {
    let mut initial = arithmetic_transaction();
    let base = local(&mut initial, "resourceOffsetBase", nat());
    let id = natural(&mut initial, "beforeOffset", nat());
    let huge = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![0, 0, 1])));
    let combined = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![3, 0, 1])));
    let equations = [
        (Expr::mvar(id), numeral(8)),
        (
            nat_operation(
                "add",
                &[nat_operation("add", &[base.clone(), huge]), numeral(3)],
            ),
            nat_operation("add", &[base, combined]),
        ),
    ];
    let calls = Cell::new(0_u64);
    let report = initial
        .clone()
        .unify_many_with(&equations, default_budget(), &|| {
            calls.set(calls.get() + 1);
            false
        })
        .unwrap();
    let mut step_limit = default_budget();
    step_limit.max_steps = report.unifier_steps - 1;
    let mut node_limit = default_budget();
    node_limit.max_visited_nodes = report.visited_nodes - 1;
    for limits in [step_limit, node_limit] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify_many_with(&equations, limits, &|| false),
            Err(UnificationError::StepLimit { .. } | UnificationError::NodeLimit { .. })
        ));
        assert_semantics_unchanged(&txn, &initial);
    }
    let stop_at = calls.get() - 2;
    calls.set(0);
    let mut txn = initial.clone();
    assert!(matches!(
        txn.unify_many_with(&equations, default_budget(), &|| {
            calls.set(calls.get() + 1);
            calls.get() == stop_at
        }),
        Err(UnificationError::Cancelled)
    ));
    assert_semantics_unchanged(&txn, &initial);
    initial
        .unify_many_with(&equations, default_budget(), &|| false)
        .unwrap();
}

fn class_offset_transaction() -> ElabTxn {
    static ENV: std::sync::OnceLock<fln_env::environment::Environment> = std::sync::OnceLock::new();
    let environment = ENV.get_or_init(|| {
        let mut txn = arithmetic_transaction();
        // The numeric seed's prefix through Nat addition contains the ordinary
        // OfNat, Add and HAdd records, projections and instance definitions.
        for declaration in fln_elab::instances::numeric::declarations()
            .unwrap()
            .declarations
        {
            let last = matches!(
                &declaration,
                fln_kernel::Declaration::Defn(value) if value.base.name == name("instAddNat")
            );
            publish_in(&mut txn, declaration);
            if last {
                break;
            }
        }
        for declaration in ["Nat.add", "instAddNat", "instHAdd"] {
            txn.env = fln_elab::reducibility::register(
                &txn.env,
                &Name::from_components(declaration.split('.')),
                fln_elab::reducibility::Reducibility::InstanceReducible,
            )
            .unwrap();
        }
        txn.env
    });
    ElabTxn::new(environment.clone(), KVMap::new(), 17)
}

fn class_offset_budget() -> UnificationBudget {
    let mut result = budget();
    result.offset_constraints = true;
    result
}

fn add_dictionary_type() -> Expr {
    Expr::app(Expr::const_(name("Add"), vec![Level::zero()]), nat())
}

fn publish_add_dictionary(
    txn: &mut ElabTxn,
    text: &str,
    value: Expr,
    status: fln_elab::reducibility::Reducibility,
) -> Expr {
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
    publish_in(
        txn,
        fln_kernel::Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name(text),
                level_params: vec![],
                type_: add_dictionary_type(),
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name(text)],
        }),
    );
    txn.env = fln_elab::reducibility::register(&txn.env, &name(text), status).unwrap();
    Expr::const_(name(text), vec![])
}

fn hadd_dictionary(dictionary: Expr, level: Level) -> Expr {
    Expr::app(
        Expr::app(Expr::const_(name("instHAdd"), vec![level]), nat()),
        dictionary,
    )
}

fn class_add(dictionary: Expr, base: Expr, heterogeneous: bool) -> Expr {
    let (path, levels, mut arguments) = if heterogeneous {
        (["HAdd", "hAdd"], vec![Level::zero(); 3], vec![nat(); 3])
    } else {
        (["Add", "add"], vec![Level::zero()], vec![nat()])
    };
    arguments.extend([dictionary, base, numeral(1)]);
    arguments
        .into_iter()
        .fold(Expr::const_(Name::from_components(path), levels), Expr::app)
}

#[test]
fn implicit_argument_comparisons_raise_transparency_only_inside_the_binder() {
    use fln_elab::reducibility::Reducibility;
    use fln_env::constants::{AxiomVal, ConstantVal};
    let mut initial = class_offset_transaction();
    let canonical = Expr::const_(name("instAddNat"), vec![]);
    let alias = publish_add_dictionary(
        &mut initial,
        "alternateAdd",
        canonical.clone(),
        Reducibility::ImplicitReducible,
    );
    for binder in [
        BinderInfo::Default,
        BinderInfo::Implicit,
        BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit,
    ] {
        let mut base = initial.clone();
        publish_in(
            &mut base,
            fln_kernel::Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name: name("consume"),
                    level_params: vec![],
                    type_: Expr::forall_e(name("a"), add_dictionary_type(), nat(), binder),
                },
                is_unsafe: false,
            }),
        );
        let head = Expr::const_(name("consume"), vec![]);
        let left = Expr::app(head.clone(), alias.clone());
        let right = Expr::app(head, canonical.clone());
        for transparency in [
            UnificationTransparency::Abbreviations,
            UnificationTransparency::Instances,
            UnificationTransparency::Implicit,
        ] {
            let mut txn = base.clone();
            let mut limits = budget();
            limits.transparency = transparency;
            let result = txn.unify(&left, &right, limits);
            if binder == BinderInfo::Default && transparency != UnificationTransparency::Implicit {
                assert!(matches!(result, Err(UnificationError::Deferred(_))));
            } else {
                result.unwrap();
            }
            // The next equation in this batch compares the same two arguments
            // directly. It must see the original mode even after a successful bump.
            let batch = [
                (left.clone(), right.clone()),
                (alias.clone(), canonical.clone()),
            ];
            let result = txn.unify_many_with(&batch, limits, &|| false);
            if transparency == UnificationTransparency::Implicit {
                result.unwrap();
            } else {
                assert!(matches!(result, Err(UnificationError::Deferred(_))));
            }
            assert_semantics_unchanged(&txn, &base);
        }
    }
}

#[test]
fn class_offsets_refute_impossible_equations_without_postponing_the_batch() {
    let mut initial = class_offset_transaction();
    let x = local(&mut initial, "offsetBase", nat());
    let assigned = natural(&mut initial, "beforeRefutation", nat());
    let canonical = Expr::const_(name("instAddNat"), vec![]);
    for impossible in [
        numeral(1),
        successor(x.clone()),
        class_add(canonical.clone(), x.clone(), false),
        class_add(hadd_dictionary(canonical, Level::zero()), x.clone(), true),
    ] {
        let zero = numeral(0);
        for (left, right) in [(&impossible, &zero), (&zero, &impossible)] {
            // A blocked equation must not hide a later decisive answer, and
            // a refutation must not publish an earlier assignment.
            let mut txn = initial.clone();
            let equations = [
                (Expr::mvar(assigned.clone()), numeral(8)),
                (x.clone(), numeral(7)),
                (left.clone(), right.clone()),
            ];
            let result = txn.unify_many_with(&equations, class_offset_budget(), &|| false);
            assert!(
                matches!(result, Err(UnificationError::NatOffsetMismatch)),
                "{left:?} vs {right:?}: {result:?}"
            );
            assert_semantics_unchanged(&txn, &initial);
            assert!(matches!(
                txn.unify_many_with(&equations, class_offset_budget(), &|| true),
                Err(UnificationError::Cancelled)
            ));
            assert_semantics_unchanged(&txn, &initial);
        }
    }
    assert!(matches!(
        initial.unify(&x, &numeral(7), class_offset_budget()),
        Err(UnificationError::Deferred(
            UnificationDeferred::UnsupportedEquation
        ))
    ));
}

#[test]
fn class_offsets_compare_instance_aliases_at_instances_transparency() {
    use fln_elab::reducibility::Reducibility;
    for status in [
        Reducibility::Reducible,
        Reducibility::InstanceReducible,
        Reducibility::ImplicitReducible,
    ] {
        let mut initial = class_offset_transaction();
        let alias = publish_add_dictionary(
            &mut initial,
            "alternateAdd",
            Expr::const_(name("instAddNat"), vec![]),
            status,
        );
        let base = local(&mut initial, "aliasBase", nat());
        for heterogeneous in [false, true] {
            let dictionary = if heterogeneous {
                hadd_dictionary(alias.clone(), Level::zero())
            } else {
                alias.clone()
            };
            let left = class_add(dictionary, base.clone(), heterogeneous);
            let right = successor(base.clone());
            for (left, right) in [(&left, &right), (&right, &left)] {
                let mut txn = initial.clone();
                let result = txn.unify(left, right, class_offset_budget());
                // Offset.matchesInstance compares the bare dictionary at
                // .instances, but instHAdd's [Add Nat] argument at .implicit.
                if status == Reducibility::ImplicitReducible && !heterogeneous {
                    assert!(matches!(result, Err(UnificationError::Deferred(_))));
                    assert_semantics_unchanged(&txn, &initial);
                    continue;
                }
                let report = result.unwrap();
                assert!(report.expression_assignments.is_empty());
                assert!(report.universe_assignments.is_empty());
                assert_semantics_unchanged(&txn, &initial);
            }
        }
    }
}

#[test]
fn class_offsets_refuse_noncanonical_and_opaque_dictionaries() {
    use fln_elab::reducibility::Reducibility;
    let wrong = Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Add", "mk"]), vec![Level::zero()]),
            nat(),
        ),
        Expr::lam(
            name("a"),
            nat(),
            Expr::lam(name("b"), nat(), bvar(1), BinderInfo::Default),
            BinderInfo::Default,
        ),
    );
    for (value, status) in [
        (wrong, Reducibility::ImplicitReducible),
        (
            Expr::const_(name("instAddNat"), vec![]),
            Reducibility::Semireducible,
        ),
        (
            Expr::const_(name("instAddNat"), vec![]),
            Reducibility::Irreducible,
        ),
    ] {
        let mut initial = class_offset_transaction();
        let dictionary = publish_add_dictionary(&mut initial, "closedAdd", value, status);
        let base = local(&mut initial, "closedBase", nat());
        for heterogeneous in [false, true] {
            let dictionary = if heterogeneous {
                hadd_dictionary(dictionary.clone(), Level::zero())
            } else {
                dictionary.clone()
            };
            let mut txn = initial.clone();
            assert!(matches!(
                txn.unify(
                    &class_add(dictionary, base.clone(), heterogeneous),
                    &successor(base.clone()),
                    class_offset_budget(),
                ),
                Err(UnificationError::Deferred(_))
            ));
            assert_semantics_unchanged(&txn, &initial);
        }
    }
}

#[test]
fn class_offset_instance_queries_freeze_existing_expression_and_universe_holes() {
    let mut initial = class_offset_transaction();
    let base = local(&mut initial, "frozenBase", nat());
    let dictionary = natural(&mut initial, "frozenDictionary", add_dictionary_type());
    let universe = LMVarId(name("frozenUniverse"));
    for left in [
        class_add(Expr::mvar(dictionary), base.clone(), false),
        class_add(
            hadd_dictionary(
                Expr::const_(name("instAddNat"), vec![]),
                Level::mvar(universe.clone()),
            ),
            base.clone(),
            true,
        ),
    ] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify(&left, &successor(base.clone()), class_offset_budget()),
            Err(UnificationError::Deferred(_))
        ));
        assert_semantics_unchanged(&txn, &initial);
        assert!(txn.universes.get_assignment(&universe).is_none());
    }
    let alias = publish_add_dictionary(
        &mut initial,
        "ignoresExistingHole",
        Expr::const_(name("instAddNat"), vec![]),
        fln_elab::reducibility::Reducibility::InstanceReducible,
    );
    let ignored = natural(&mut initial, "ignoredArgument", nat());
    let dictionary = Expr::app(
        Expr::lam(name("ignored"), nat(), alias, BinderInfo::Default),
        Expr::mvar(ignored),
    );
    let mut txn = initial.clone();
    let report = txn
        .unify(
            &class_add(dictionary, base.clone(), false),
            &successor(base),
            class_offset_budget(),
        )
        .unwrap();
    assert!(report.expression_assignments.is_empty());
    assert!(report.universe_assignments.is_empty());
    assert_semantics_unchanged(&txn, &initial);
}

#[test]
fn class_offset_instance_queries_propagate_resource_stops_and_roll_back() {
    let mut initial = class_offset_transaction();
    let canonical = Expr::const_(name("instAddNat"), vec![]);
    let mut alias = canonical.clone();
    for index in 0..8 {
        alias = publish_add_dictionary(
            &mut initial,
            &format!("meteredAdd{index}"),
            alias,
            fln_elab::reducibility::Reducibility::InstanceReducible,
        );
    }
    let base = local(&mut initial, "meteredBase", nat());
    let assigned = natural(&mut initial, "beforeDictionaryQuery", nat());
    let equations = |dictionary| {
        [
            (Expr::mvar(assigned.clone()), numeral(8)),
            (
                class_add(dictionary, base.clone(), false),
                successor(base.clone()),
            ),
        ]
    };
    let calls = Cell::new(0_u64);
    let canonical_report = initial
        .clone()
        .unify_many_with(&equations(canonical), class_offset_budget(), &|| {
            calls.set(calls.get() + 1);
            false
        })
        .unwrap();
    let stop_at = calls.get();
    let equations = equations(alias);
    let report = initial
        .clone()
        .unify_many_with(&equations, class_offset_budget(), &|| false)
        .unwrap();
    assert_eq!(report.expression_assignments, vec![assigned]);
    assert!(report.universe_assignments.is_empty());
    assert!(report.unifier_steps > canonical_report.unifier_steps);
    assert!(report.visited_nodes > canonical_report.visited_nodes);
    let mut step_limit = class_offset_budget();
    step_limit.max_steps = canonical_report.unifier_steps;
    let mut node_limit = class_offset_budget();
    node_limit.max_visited_nodes = canonical_report.visited_nodes;
    for limits in [step_limit, node_limit] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify_many_with(&equations, limits, &|| false),
            Err(UnificationError::StepLimit { .. } | UnificationError::NodeLimit { .. })
        ));
        assert_semantics_unchanged(&txn, &initial);
    }
    let mut txn = initial.clone();
    txn.budget.max_heartbeats = canonical_report.unifier_steps;
    assert!(matches!(
        txn.unify_many_with(&equations, class_offset_budget(), &|| false),
        Err(UnificationError::HeartbeatLimit)
    ));
    assert_semantics_unchanged(&txn, &initial);
    calls.set(0);
    let mut txn = initial.clone();
    assert!(matches!(
        txn.unify_many_with(&equations, class_offset_budget(), &|| {
            calls.set(calls.get() + 1);
            calls.get() == stop_at
        }),
        Err(UnificationError::Cancelled)
    ));
    assert_semantics_unchanged(&txn, &initial);
    initial
        .unify_many_with(&equations, class_offset_budget(), &|| false)
        .unwrap();
}

/// A lambda applied to all its arguments is instantiated in one substitution, as the pin's
/// `betaRev` does: one walk of the result, not one of every intermediate term.
#[test]
fn a_saturated_lambda_is_instantiated_in_one_substitution() {
    let mut txn = transaction();
    let function = local(&mut txn, "f", pi(nat(), pi(nat(), pi(nat(), nat()))));
    let succ = Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new());
    let deep = |mut value: Expr| {
        for _ in 0..60 {
            value = Expr::app(succ.clone(), value);
        }
        value
    };
    let call = |x: Expr, y: Expr, z: Expr| {
        Expr::app(
            Expr::app(Expr::app(function.clone(), deep(x)), deep(y)),
            deep(z),
        )
    };
    let lambda = [name("z"), name("y"), name("x")]
        .into_iter()
        .fold(call(bvar(2), bvar(1), bvar(0)), |body, binder| {
            Expr::lam(binder, nat(), body, BinderInfo::Default)
        });
    let applied = Expr::app(
        Expr::app(Expr::app(lambda, numeral(1)), numeral(2)),
        numeral(3),
    );
    let report = txn
        .unify(
            &applied,
            &call(numeral(1), numeral(2), numeral(3)),
            budget(),
        )
        .unwrap();
    // Measured 2026-10-20: 1364 nodes; one substitution per binder visits 2132.
    assert!(report.visited_nodes < 1700, "{}", report.visited_nodes);
}

/// At `Instances` transparency, a stuck class projection call `Add.add α inst a b`
/// aligns directly with the identical kernel projection `inst.1 a b` without peeling
/// arguments across arity levels, while `@[irreducible]` still blocks alignment.
#[test]
fn class_projection_aligns_with_kernel_proj_at_instances_transparency() {
    let mut txn = class_offset_transaction();
    let alpha = local(
        &mut txn,
        "α",
        Expr::sort(Level::succ(Level::zero()).unwrap()),
    );
    let add_alpha = Expr::app(
        Expr::const_(name("Add"), vec![Level::zero()]),
        alpha.clone(),
    );
    let inst = local(&mut txn, "inst", add_alpha.clone());
    let a = local(&mut txn, "a", alpha.clone());
    let b = local(&mut txn, "b", alpha.clone());
    let alias_inst = Expr::app(
        Expr::lam(
            name("x"),
            add_alpha,
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        inst.clone(),
    );
    let proj_call = Expr::app(
        Expr::app(Expr::proj(name("Add"), 0, inst), a.clone()),
        b.clone(),
    );
    let named_call = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["Add", "add"]), vec![Level::zero()]),
                    alpha,
                ),
                alias_inst,
            ),
            a,
        ),
        b,
    );
    let mut inst_budget = budget();
    inst_budget.transparency = UnificationTransparency::Instances;
    // Register `Add` as a class so `align_class_projection_with_proj` recognizes `Add.add`.
    txn.env = fln_elab::instances::register_class(&txn.env, &name("Add")).unwrap();

    // Both orientations succeed cleanly at `Instances` transparency.
    txn.clone()
        .unify(&proj_call, &named_call, inst_budget)
        .expect("Proj =?= Add.add must unify at Instances transparency");
    txn.clone()
        .unify(&named_call, &proj_call, inst_budget)
        .expect("Add.add =?= Proj must unify at Instances transparency");

    // Negative control: `@[irreducible]` on `Add.add` must still refuse alignment.
    let mut irreducible = txn;
    irreducible.env = fln_elab::reducibility::register(
        &irreducible.env,
        &Name::from_components(["Add", "add"]),
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .unwrap();
    assert!(matches!(
        irreducible.unify(&proj_call, &named_call, inst_budget),
        Err(UnificationError::Deferred(_))
    ));
}

/// A non-pattern flexible application `?f ?a` against a definition application
/// `Alias m α` (where `abbrev Alias := Transformer` and `def Transformer m α := m (Wrap α)`)
/// must keep the rigid side folded for fixed-point `first_order_postponed` instead of
/// eagerly unfolding it in `pattern_whnf` or `lazy_delta`, while still unfolding on
/// demand when a sibling constraint requires `m (Wrap α)` or when a definition unfolds
/// to a bare metavariable that `first_order_postponed` cannot match as an application.
#[test]
fn first_order_preserves_folded_definition_application_before_unfolding() {
    let mut base = transaction();
    let type0 = Expr::sort(Level::one());
    let type_arrow_type =
        Expr::forall_e(name("α"), type0.clone(), type0.clone(), BinderInfo::Default);
    publish_in(
        &mut base,
        fln_kernel::Declaration::Axiom(fln_env::constants::AxiomVal {
            base: fln_env::constants::ConstantVal {
                name: name("Wrap"),
                level_params: Vec::new(),
                type_: type_arrow_type.clone(),
            },
            is_unsafe: false,
        }),
    );
    let wrap = Expr::const_(name("Wrap"), Vec::new());
    let transformer_type = Expr::forall_e(
        name("m"),
        type_arrow_type.clone(),
        type_arrow_type.clone(),
        BinderInfo::Default,
    );
    let transformer_value = Expr::lam(
        name("m"),
        type_arrow_type.clone(),
        Expr::lam(
            name("α"),
            type0.clone(),
            Expr::app(bvar(1), Expr::app(wrap.clone(), bvar(0))),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    publish_in(
        &mut base,
        fln_kernel::Declaration::Defn(fln_env::constants::DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: name("Transformer"),
                level_params: Vec::new(),
                type_: transformer_type.clone(),
            },
            value: transformer_value,
            hints: fln_env::constants::ReducibilityHints::Regular(1),
            safety: fln_env::constants::DefinitionSafety::Safe,
            all: vec![name("Transformer")],
        }),
    );
    let transformer = Expr::const_(name("Transformer"), Vec::new());
    publish_in(
        &mut base,
        fln_kernel::Declaration::Defn(fln_env::constants::DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: name("Alias"),
                level_params: Vec::new(),
                type_: transformer_type,
            },
            value: transformer.clone(),
            hints: fln_env::constants::ReducibilityHints::Abbrev,
            safety: fln_env::constants::DefinitionSafety::Safe,
            all: vec![name("Alias")],
        }),
    );
    let alias = Expr::const_(name("Alias"), Vec::new());
    let drop_arg_type = Expr::forall_e(
        name("x"),
        nat(),
        Expr::forall_e(name("y"), nat(), nat(), BinderInfo::Default),
        BinderInfo::Default,
    );
    publish_in(
        &mut base,
        fln_kernel::Declaration::Defn(fln_env::constants::DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: name("DropArg"),
                level_params: Vec::new(),
                type_: drop_arg_type,
            },
            value: Expr::lam(
                name("x"),
                nat(),
                Expr::lam(name("y"), nat(), bvar(1), BinderInfo::Default),
                BinderInfo::Default,
            ),
            hints: fln_env::constants::ReducibilityHints::Regular(1),
            safety: fln_env::constants::DefinitionSafety::Safe,
            all: vec![name("DropArg")],
        }),
    );
    let drop_arg = Expr::const_(name("DropArg"), Vec::new());

    let m = local(&mut base, "m", type_arrow_type.clone());
    let alpha = local(&mut base, "α", type0.clone());

    // 1. Folded carrier wins in both orientations for both `Transformer` and `Alias`.
    for head in [&transformer, &alias] {
        let folded_carrier = Expr::app(head.clone(), m.clone());
        let target = Expr::app(folded_carrier.clone(), alpha.clone());
        for flip in [false, true] {
            let mut txn = base.clone();
            let f_id = natural(&mut txn, "f", type_arrow_type.clone());
            let a_id = natural(&mut txn, "a", type0.clone());
            let applied = Expr::app(Expr::mvar(f_id.clone()), Expr::mvar(a_id.clone()));
            let (lhs, rhs) = if flip {
                (&applied, &target)
            } else {
                (&target, &applied)
            };
            txn.unify(lhs, rhs, default_budget())
                .expect("folded first-order match must succeed");
            assert_eq!(
                txn.mvars.get_assigned_expr(&f_id),
                Some(&folded_carrier),
                "carrier must stay folded (flip={flip})"
            );
            assert_eq!(
                txn.mvars.get_assigned_expr(&a_id),
                Some(&alpha),
                "argument must match outer α (flip={flip})"
            );
        }
    }

    // 2. Sibling constraint fixing `?a := Wrap α` forces `first_order_postponed` to unfold
    //    `Alias m α -> Transformer m α -> m (Wrap α)` and solve `?f := m`.
    {
        let mut txn = base.clone();
        let f_id = natural(&mut txn, "f", type_arrow_type.clone());
        let a_id = natural(&mut txn, "a", type0.clone());
        let applied = Expr::app(Expr::mvar(f_id.clone()), Expr::mvar(a_id.clone()));
        let target = Expr::app(Expr::app(alias.clone(), m.clone()), alpha.clone());
        let wrapped = Expr::app(wrap.clone(), alpha.clone());
        txn.unify_many_with(
            &[
                (target, applied),
                (Expr::mvar(a_id.clone()), wrapped.clone()),
            ],
            default_budget(),
            &|| false,
        )
        .expect("unfolding fallback must solve when sibling fixes Wrap α");
        assert_eq!(txn.mvars.get_assigned_expr(&f_id), Some(&m));
        assert_eq!(txn.mvars.get_assigned_expr(&a_id), Some(&wrapped));
    }

    // 3. When `first_order_postponed` cannot match either folded or unfolded as an App
    //    (`DropArg ?h 3` unfolds to bare `?h`), the fixed-point `lazy_delta` fallback
    //    still unfolds `DropArg` and solves `?h := ?g 1 2`.
    {
        let mut txn = base.clone();
        let g_type = Expr::forall_e(
            name("x"),
            nat(),
            Expr::forall_e(name("y"), nat(), nat(), BinderInfo::Default),
            BinderInfo::Default,
        );
        let g_id = natural(&mut txn, "g", g_type);
        let h_id = natural(&mut txn, "h", nat());
        let flex_app = Expr::app(Expr::app(Expr::mvar(g_id), numeral(1)), numeral(2));
        let dropped = Expr::app(Expr::app(drop_arg, Expr::mvar(h_id.clone())), numeral(3));
        txn.unify(&flex_app, &dropped, default_budget())
            .expect("fixed-point lazy_delta fallback must solve DropArg ?h 3");
        assert_eq!(txn.mvars.get_assigned_expr(&h_id), Some(&flex_app));
    }

    // 4. Negative control: mismatched argument domain refuses cleanly without mutating state.
    {
        let mut txn = base.clone();
        let f_id = natural(&mut txn, "f", type_arrow_type.clone());
        let applied = Expr::app(Expr::mvar(f_id), nat());
        let target = Expr::app(Expr::app(alias, m), alpha);
        let before = txn.clone();
        let result = txn.unify(&target, &applied, default_budget());
        assert!(
            matches!(result, Err(UnificationError::Deferred(_))),
            "mismatched Nat vs α must defer: {result:?}"
        );
        assert_semantics_unchanged(&txn, &before);
    }

    // 5. Definition unfolding to the exact same still-open flexible head
    //    (`Transformer ?m ?α =?= ?m (Wrap ?α)`, mirroring `ExceptT ?ε ?m ?α =?= ?m (Except ?ε ?α)`):
    //    `first_order_postponed` solves both function and argument equations with zero
    //    assignments and removes the discharged equation instead of looping to `StepLimit`.
    for flip in [false, true] {
        let mut txn = base.clone();
        let m_id = natural(&mut txn, "m_open", type_arrow_type.clone());
        let a_id = natural(&mut txn, "a_open", type0.clone());
        let folded = Expr::app(
            Expr::app(transformer.clone(), Expr::mvar(m_id.clone())),
            Expr::mvar(a_id.clone()),
        );
        let unfolded = Expr::app(
            Expr::mvar(m_id.clone()),
            Expr::app(wrap.clone(), Expr::mvar(a_id.clone())),
        );
        let (lhs, rhs) = if flip {
            (&unfolded, &folded)
        } else {
            (&folded, &unfolded)
        };
        txn.unify(lhs, rhs, default_budget())
            .expect("open-head definition unfolding must discharge without looping");
        assert!(!txn.mvars.is_assigned(&m_id));
        assert!(!txn.mvars.is_assigned(&a_id));
    }
}

#[test]
fn infer_alias_levels_solves_closed_target_against_open_universe_alias() {
    let mut base = transaction();
    let u = LMVarId(name("u"));
    let p = Level::param(name("p"));
    let a = natural(&mut base, "a", Expr::sort(p.clone()));
    let b = natural(&mut base, "b", Expr::sort(Level::mvar(u.clone())));

    let mut default_txn = base.clone();
    let before = default_txn.clone();
    assert!(matches!(
        default_txn.unify(&Expr::mvar(a.clone()), &Expr::mvar(b.clone()), budget()),
        Err(UnificationError::Deferred(
            UnificationDeferred::UnresolvedAssignmentType(_)
        ))
    ));
    assert_semantics_unchanged(&default_txn, &before);

    let mut source_budget = budget();
    source_budget.infer_alias_levels = true;
    let report = base
        .unify(
            &Expr::mvar(a.clone()),
            &Expr::mvar(b.clone()),
            source_budget,
        )
        .expect("infer_alias_levels must infer ?u := p for bare alias");
    assert_eq!(report.universe_assignments, vec![u.clone()]);
    assert_eq!(base.universes.instantiate(&Level::mvar(u)).unwrap(), p);
    assert_eq!(base.mvars.get_assigned_expr(&a), Some(&Expr::mvar(b)));
}
