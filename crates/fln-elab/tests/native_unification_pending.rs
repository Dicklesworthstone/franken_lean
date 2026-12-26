//! The `synthPending` rung of native unification (bead `fln-pv1`): a batch at a
//! fixed point blocked on an opaque hole asks the hole's owner, and an answer is
//! an ordinary assignment, validated by K1 with the rest of the batch.
//!
//! The owners here are test doubles standing in for the elaborator's instance
//! search; the elaborator path itself is exercised end to end by
//! `crates/fln/tests/source_pending_instances.rs`.
#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_elab::constraint::unify::{
    PendingAnswer, PendingSynthesis, UnificationBudget, UnificationDeferred, UnificationError,
};
use fln_elab::mvar::MetavarKind;
use fln_elab::seed::bootstrap_nat_environment;
use fln_elab::txn::ElabTxn;
use fln_kernel::verdict::{Budget, Verdict};

fn name(text: &str) -> Name {
    Name::from_components([text])
}
fn nat() -> Expr {
    Expr::const_(name("Nat"), Vec::new())
}
fn numeral(n: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(n)))
}
fn budget() -> UnificationBudget {
    UnificationBudget::new(Budget::for_stack_bytes(1024 * 1024))
}
fn transaction() -> ElabTxn {
    ElabTxn::new(
        bootstrap_nat_environment(budget().kernel).unwrap(),
        KVMap::new(),
        41,
    )
}
fn hole(txn: &mut ElabTxn, text: &str, kind: MetavarKind) -> MVarId {
    let id = MVarId(name(text));
    txn.mvars.declare(
        id.clone(),
        id.0.clone(),
        nat(),
        txn.lctx.clone(),
        kind,
        0,
        None,
    );
    id
}
fn unchanged(actual: &ElabTxn, before: &ElabTxn) {
    let mut expected = before.clone();
    expected.budget.heartbeats_consumed = actual.budget.heartbeats_consumed;
    assert_eq!(actual, &expected);
}

/// Records every request, in order, and answers with `answer`.
struct Owner<F> {
    asked: Vec<MVarId>,
    answer: F,
}

impl<F: FnMut(&ElabTxn, &MVarId) -> PendingAnswer> PendingSynthesis for Owner<F> {
    fn synthesize(&mut self, state: &ElabTxn, goal: &MVarId, _spent: u64) -> PendingAnswer {
        self.asked.push(goal.clone());
        (self.answer)(state, goal)
    }
}

fn owner<F: FnMut(&ElabTxn, &MVarId) -> PendingAnswer>(answer: F) -> Owner<F> {
    Owner {
        asked: Vec::new(),
        answer,
    }
}

fn declined() -> PendingAnswer {
    PendingAnswer {
        result: Ok(None),
        spent: 0,
    }
}

#[test]
fn a_stuck_hole_is_synthesized_from_the_batchs_own_progress_and_the_batch_completes() {
    let mut txn = transaction();
    let input = hole(&mut txn, "input", MetavarKind::Natural);
    let instance = hole(&mut txn, "instance", MetavarKind::SyntheticOpaque);
    let equations = [
        (Expr::mvar(input.clone()), numeral(5)),
        (Expr::mvar(instance.clone()), Expr::mvar(input.clone())),
    ];

    // Control: without an owner the opaque hole blocks the whole batch, and
    // the first-order progress `?input := 5` is not kept.
    let before = txn.clone();
    let mut control = txn.clone();
    assert_eq!(
        control
            .unify_many_with(&equations, budget(), &|| false)
            .unwrap_err(),
        UnificationError::Deferred(UnificationDeferred::OpaqueMetavariable(instance.clone()))
    );
    unchanged(&control, &before);

    // The owner sees the batch's unchecked working assignment of `?input`.
    let watched = input.clone();
    let mut synthesis = owner(move |state: &ElabTxn, _goal: &MVarId| PendingAnswer {
        result: Ok(state
            .mvars
            .get_assigned_expr(&watched)
            .map(|value| (value.clone(), name("Pending")))),
        spent: 0,
    });
    let report = txn
        .unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis)
        .unwrap();
    assert_eq!(synthesis.asked, vec![instance.clone()]);
    assert_eq!(
        report.expression_assignments,
        vec![input.clone(), instance.clone()]
    );
    assert_eq!(txn.mvars.get_assigned_expr(&input), Some(&numeral(5)));
    assert_eq!(txn.mvars.get_assigned_expr(&instance), Some(&numeral(5)));
    // Both assignments crossed K1, the owner's answer included.
    assert_eq!(report.kernel_checks, 2);
}

#[test]
fn an_ill_typed_answer_is_vetoed_by_k1_and_publishes_nothing() {
    let mut txn = transaction();
    let instance = hole(&mut txn, "instance", MetavarKind::SyntheticOpaque);
    let successor = Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new());
    // `?instance : Nat` against `Nat.succ : Nat → Nat`: the equation is
    // syntactically satisfied by the bad answer, so only K1 can refuse it.
    let equations = [(Expr::mvar(instance.clone()), successor.clone())];
    let before = txn.clone();
    let mut synthesis = owner(move |_: &ElabTxn, _: &MVarId| PendingAnswer {
        result: Ok(Some((successor.clone(), name("Pending")))),
        spent: 0,
    });
    let error = txn
        .unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis)
        .unwrap_err();
    assert!(
        matches!(&error, UnificationError::AssignmentCheck { id, outcome }
            if id == &instance && matches!(**outcome, Outcome::Complete(Verdict::Rejected { .. }))),
        "{error:?}"
    );
    unchanged(&txn, &before);
}

#[test]
fn an_answer_escaping_the_holes_context_is_declined_not_published() {
    let mut txn = transaction();
    let instance = hole(&mut txn, "instance", MetavarKind::SyntheticOpaque);
    // A local the hole was declared outside of.
    let outside = FVarId(name("outside"));
    txn.lctx.add_param(
        outside.clone(),
        outside.0.clone(),
        nat(),
        BinderInfo::Default,
    );
    let equations = [(Expr::mvar(instance.clone()), numeral(3))];
    let before = txn.clone();
    let mut synthesis = owner(move |_: &ElabTxn, _: &MVarId| PendingAnswer {
        result: Ok(Some((Expr::fvar(outside.clone()), name("Pending")))),
        spent: 0,
    });
    assert_eq!(
        txn.unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis)
            .unwrap_err(),
        UnificationError::Deferred(UnificationDeferred::OpaqueMetavariable(instance.clone()))
    );
    assert_eq!(synthesis.asked, vec![instance]);
    unchanged(&txn, &before);
}

#[test]
fn an_owners_nonanswer_ends_the_batch_typed_and_its_work_is_charged() {
    let mut txn = transaction();
    let instance = hole(&mut txn, "instance", MetavarKind::SyntheticOpaque);
    let equations = [(Expr::mvar(instance.clone()), numeral(3))];
    let before = txn.clone();

    let stopped = |spent: u64| {
        move |_: &ElabTxn, _: &MVarId| PendingAnswer {
            result: Err(UnificationError::HeartbeatLimit),
            spent,
        }
    };
    // The same deterministic batch, stopped at no cost, fixes the solver's
    // own share of the heartbeats.
    let mut free = txn.clone();
    assert_eq!(
        free.unify_many_with_pending(&equations, budget(), &|| false, &mut owner(stopped(0)))
            .unwrap_err(),
        UnificationError::HeartbeatLimit
    );
    let solver_share = free.budget.heartbeats_consumed - before.budget.heartbeats_consumed;

    assert_eq!(
        txn.unify_many_with_pending(&equations, budget(), &|| false, &mut owner(stopped(1000)))
            .unwrap_err(),
        UnificationError::HeartbeatLimit
    );
    unchanged(&txn, &before);
    assert_eq!(
        txn.budget.heartbeats_consumed - before.budget.heartbeats_consumed,
        solver_share + 1000
    );
}

#[test]
fn declined_holes_are_asked_once_per_assignment_generation_in_occurrence_order() {
    let mut txn = transaction();
    let first = hole(&mut txn, "first", MetavarKind::SyntheticOpaque);
    let second = hole(&mut txn, "second", MetavarKind::SyntheticOpaque);
    let equations = [
        (Expr::mvar(second.clone()), numeral(4)),
        (Expr::mvar(first.clone()), numeral(3)),
    ];
    let before = txn.clone();
    let mut synthesis = owner(|_: &ElabTxn, _: &MVarId| declined());
    assert_eq!(
        txn.unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis)
            .unwrap_err(),
        UnificationError::Deferred(UnificationDeferred::OpaqueMetavariable(second.clone()))
    );
    assert_eq!(synthesis.asked, vec![second, first]);
    unchanged(&txn, &before);
}

#[test]
fn assignable_function_holes_can_synthesize_after_ordinary_patterns_stall() {
    for kind in [MetavarKind::Natural, MetavarKind::Synthetic] {
        let mut txn = transaction();
        let instance = MVarId(name("functionInstance"));
        txn.mvars.declare(
            instance.clone(),
            instance.0.clone(),
            Expr::forall_e(name("x"), nat(), nat(), BinderInfo::Default),
            txn.lctx.clone(),
            kind,
            0,
            None,
        );
        let equations = [(
            Expr::app(Expr::mvar(instance.clone()), numeral(0)),
            numeral(7),
        )];
        let before = txn.clone();
        let mut control = txn.clone();
        assert!(matches!(
            control.unify_many_with(&equations, budget(), &|| false),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&control, &before);

        let answer = Expr::lam(name("x"), nat(), numeral(7), BinderInfo::Default);
        let expected = answer.clone();
        let mut synthesis = owner(move |_: &ElabTxn, _: &MVarId| PendingAnswer {
            result: Ok(Some((answer.clone(), name("Pending")))),
            spent: 0,
        });
        let report = txn
            .unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis)
            .unwrap();
        assert_eq!(synthesis.asked, vec![instance.clone()]);
        assert_eq!(report.expression_assignments, vec![instance.clone()]);
        assert_eq!(txn.mvars.get_assigned_expr(&instance), Some(&expected));
        assert!(report.kernel_checks > 0);
    }
}

#[test]
fn synthesis_of_assignable_holes_cannot_discard_the_original_constraint() {
    let mut txn = transaction();
    let instance = MVarId(name("functionInstance"));
    txn.mvars.declare(
        instance.clone(),
        instance.0.clone(),
        Expr::forall_e(name("x"), nat(), nat(), BinderInfo::Default),
        txn.lctx.clone(),
        MetavarKind::Natural,
        0,
        None,
    );
    let equations = [(
        Expr::app(Expr::mvar(instance.clone()), numeral(0)),
        numeral(7),
    )];
    let before = txn.clone();
    // This is a well-typed function, but it does not solve the equation. Its
    // owner's completed answer is not authority to publish the assignment.
    let mut synthesis = owner(|_: &ElabTxn, _: &MVarId| PendingAnswer {
        result: Ok(Some((
            Expr::lam(name("x"), nat(), numeral(8), BinderInfo::Default),
            name("Pending"),
        ))),
        spent: 17,
    });
    assert!(matches!(
        txn.unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis),
        Err(UnificationError::Deferred(_))
    ));
    assert_eq!(synthesis.asked, vec![instance]);
    assert!(txn.budget.heartbeats_consumed >= before.budget.heartbeats_consumed + 17);
    unchanged(&txn, &before);
}

#[test]
fn an_unknown_argument_of_a_neutral_function_is_not_a_synthesis_blocker() {
    let mut txn = transaction();
    let function = FVarId(name("neutral"));
    txn.lctx.add_param(
        function.clone(),
        function.0.clone(),
        Expr::forall_e(name("x"), nat(), nat(), BinderInfo::Default),
        BinderInfo::Default,
    );
    let argument = hole(&mut txn, "argument", MetavarKind::Natural);
    let equations = [(
        Expr::app(Expr::fvar(function), Expr::mvar(argument)),
        numeral(7),
    )];
    let before = txn.clone();
    let mut synthesis = owner(|_: &ElabTxn, _: &MVarId| PendingAnswer {
        result: Ok(Some((numeral(0), name("Pending")))),
        spent: 0,
    });
    assert!(matches!(
        txn.unify_many_with_pending(&equations, budget(), &|| false, &mut synthesis),
        Err(UnificationError::Deferred(_))
    ));
    // Choosing an argument does not unblock an uninterpreted local function.
    // In particular, scanning every natural hole would change search order.
    assert!(synthesis.asked.is_empty());
    unchanged(&txn, &before);
}

#[test]
fn owned_opaque_hole_defers_before_unfolding_ground_definition_while_unowned_keeps_eta() {
    use fln_core::level::Level;
    use fln_elab::records::{RecordBudget, RecordSpec, record_declarations};
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::Declaration;
    use fln_kernel::capability::admit;
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    let mut txn = transaction();
    let publish = |env: &fln_env::environment::Environment, decl: Declaration| {
        let Outcome::Complete(admitted) = admit(env, decl, budget().kernel) else {
            panic!("fixture admission did not complete");
        };
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(checked) => checked,
            CouncilOutcome::KernelRejected { class, .. } => {
                panic!("fixture admission rejected: {class:?}")
            }
            CouncilOutcome::Halted(_) => panic!("fixture admission halted"),
        };
        match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(fln_kernel::capability::Published::BlockCommitted(p)) => {
                p.environment
            }
            Outcome::Complete(fln_kernel::capability::Published::Committed(
                DeclarationCommitted::Published(p),
            )) => p.environment,
            other => panic!("fixture publication: {other:?}"),
        }
    };

    // Build a deep chain behind a regular `Defn` so unfolding it without first
    // consulting `PendingSynthesis` would exceed a tiny step cap.
    txn.env = publish(
        &txn.env,
        Declaration::Axiom(fln_env::constants::AxiomVal {
            base: ConstantVal {
                name: name("step"),
                level_params: Vec::new(),
                type_: Expr::forall_e(name("n"), nat(), nat(), BinderInfo::Default),
            },
            is_unsafe: false,
        }),
    );
    let mut big = numeral(0);
    let step = Expr::const_(name("step"), Vec::new());
    for _ in 0..80 {
        big = Expr::app(step.clone(), big);
    }
    txn.env = publish(
        &txn.env,
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("expensiveInst"),
                level_params: Vec::new(),
                type_: nat(),
            },
            value: big,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name("expensiveInst")],
        }),
    );

    let inst_hole = hole(&mut txn, "ownedInst", MetavarKind::SyntheticOpaque);
    let inst_const = Expr::const_(name("expensiveInst"), Vec::new());
    let mut tight = budget();
    tight.transparency = fln_elab::constraint::unify::UnificationTransparency::Default;
    tight.max_steps = 200;
    let mut synthesis = owner(|_: &ElabTxn, goal: &MVarId| {
        assert_eq!(goal, &inst_hole);
        PendingAnswer {
            result: Ok(Some((inst_const.clone(), name("Nat")))),
            spent: 1,
        }
    });
    let report = txn
        .unify_many_with_pending(
            &[(inst_const.clone(), Expr::mvar(inst_hole.clone()))],
            tight,
            &|| false,
            &mut synthesis,
        )
        .expect("owned opaque hole must defer before lazy_delta unfolds expensiveInst");
    assert!(
        report.unifier_steps < 80,
        "expected defer before unfolding expensiveInst (80 apps), got {} steps",
        report.unifier_steps
    );
    assert_eq!(synthesis.asked, vec![inst_hole.clone()]);
    assert_eq!(txn.mvars.get_assigned_expr(&inst_hole), Some(&inst_const));

    // Negative control: an unowned `SyntheticOpaque` hole (such as a tactic
    // goal) must NOT be deferred ahead of `lazy_delta` + `unit_like_eta`. A
    // 0-field `Type`-valued structure definition unified against an unowned
    // opaque hole still succeeds via `lazy_delta` -> `unit_like_eta`, without
    // ever asking the pending synthesis owner.
    let mut txn2 = transaction();
    let unit_box = RecordSpec {
        name: name("UnitWrap"),
        level_params: Vec::new(),
        parameters: Vec::new(),
        fields: Vec::new(),
        result_level: Level::one(),
        is_class: false,
    };
    for decl in record_declarations(&unit_box, RecordBudget::default()).unwrap() {
        txn2.env = publish(&txn2.env, decl);
    }
    txn2.env = publish(
        &txn2.env,
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("wrapDef"),
                level_params: Vec::new(),
                type_: Expr::const_(name("UnitWrap"), Vec::new()),
            },
            value: Expr::const_(Name::from_components(["UnitWrap", "mk"]), Vec::new()),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name("wrapDef")],
        }),
    );
    let tactic_hole = MVarId(name("unownedTacticHole"));
    txn2.mvars.declare(
        tactic_hole.clone(),
        tactic_hole.0.clone(),
        Expr::const_(name("UnitWrap"), Vec::new()),
        txn2.lctx.clone(),
        MetavarKind::SyntheticOpaque,
        0,
        None,
    );
    struct UnownedOnly {
        asked: usize,
    }
    impl PendingSynthesis for UnownedOnly {
        fn owns_pending(&self, _goal: &MVarId) -> bool {
            false
        }
        fn synthesize(&mut self, _: &ElabTxn, _: &MVarId, _: u64) -> PendingAnswer {
            self.asked += 1;
            declined()
        }
    }
    let mut unowned = UnownedOnly { asked: 0 };
    let mut default_budget = budget();
    default_budget.transparency = fln_elab::constraint::unify::UnificationTransparency::Default;
    txn2.unify_many_with_pending(
        &[(
            Expr::const_(name("wrapDef"), Vec::new()),
            Expr::mvar(tactic_hole),
        )],
        default_budget,
        &|| false,
        &mut unowned,
    )
    .expect("unowned opaque hole must still take lazy_delta + unit_like_eta");
    assert_eq!(unowned.asked, 0);
}
